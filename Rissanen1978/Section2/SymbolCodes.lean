module

public import Rissanen1978.Section2.Gibbs
public import Rissanen1978.External.Rissanen1976.ArithmeticCode
public import InformationTheory.Ensembles.ErgodicTheorem

/-! # Symbol codes

The first interpretation of (2.1) as a size inequality: an encoder allots `-log₂ qᵢ` bits, or more
generally `lᵢ` bits, to the symbol `i`. The code of a string is the arithmetic code of
`Rissanen1978.External.Rissanen1976`, since the lengths need not be integers. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open External.Rissanen1976

variable {n : ℕ}

/-! ### The number of occurrences of a symbol -/

/-- The number `kᵢ` of times that the symbol `i` occurs in the string `x`. -/
def symbolCount {N : ℕ} (x : Fin N → Fin n) (i : Fin n) : ℕ :=
  #{t | x t = i}

/-- The string `x₁ x₂ … x_N` of the first `N` symbols of a sequence. -/
def firstSymbols (x : ℕ → Fin n) (N : ℕ) : Fin N → Fin n :=
  fun t ↦ x t

theorem sum_symbolCount {N : ℕ} (x : Fin N → Fin n) : ∑ i, symbolCount x i = N := by
  have := card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ) (fun _ _ ↦ mem_univ _)
  simpa [symbolCount] using this.symm

/-- The length allotted to a string is `∑ᵢ kᵢ lᵢ`. -/
theorem stringLength_eq_sum_symbolCount (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) :
    stringLength l x = ∑ i, (symbolCount x i : ℝ) * l i := by
  rw [stringLength, ← sum_fiberwise univ x fun t ↦ l (x t)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ l i) fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const,
    nsmul_eq_mul, symbolCount]

/-! ### The length per symbol -/

/-- If the frequencies `kᵢ / N` of the symbols in the first `N` terms of `x` tend to `pᵢ`, the
length per symbol of the code of `x₁ … x_N` tends to `∑ᵢ pᵢ lᵢ`, for all lengths `lᵢ` that satisfy
Kraft's inequality. -/
theorem perSymbolLength_tendsto {l : Fin n → ℝ} (hl : ∑ i, (2 : ℝ) ^ (-l i) ≤ 1) {x : ℕ → Fin n}
    {p : Fin n → ℝ}
    (hx : ∀ i, Tendsto (fun N ↦ (symbolCount (firstSymbols x N) i : ℝ) / N) atTop (𝓝 (p i))) :
    Tendsto (fun N ↦ ((arithmeticCode l (firstSymbols x N)).length : ℝ) / N) atTop
      (𝓝 (∑ i, p i * l i)) := by
  have h1 : Tendsto (fun N ↦ stringLength l (firstSymbols x N) / N) atTop (𝓝 (∑ i, p i * l i)) := by
    have : ∀ N, stringLength l (firstSymbols x N) / N =
        ∑ i, (symbolCount (firstSymbols x N) i : ℝ) / N * l i := fun N ↦ by
      rw [stringLength_eq_sum_symbolCount, sum_div]
      exact sum_congr rfl fun i _ ↦ by ring
    simp_rw [this]
    exact tendsto_finsetSum _ fun i _ ↦ (hx i).mul_const _
  have h2 : Tendsto (fun N : ℕ ↦ stringLength l (firstSymbols x N) / N + 2 / N) atTop
      (𝓝 (∑ i, p i * l i)) := by
    simpa using h1.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun N ↦ ?_) fun N ↦ ?_
  · have := ((arithmeticCode_spec hl N).2.2 (firstSymbols x N)).1
    simp only
    gcongr
  · have := ((arithmeticCode_spec hl N).2.2 (firstSymbols x N)).2.le
    simp only
    rw [← add_div]
    gcongr

/-- The lengths `-log₂ qᵢ` of a model `q` satisfy Kraft's inequality, with equality. -/
theorem sum_two_rpow_logb {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    ∑ i, (2 : ℝ) ^ (-(-logb 2 (q i))) = 1 := by
  rw [← hq1]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [neg_neg, rpow_logb two_pos (by norm_num) (hq i)]

/-- **The length per symbol with a model** (`rem:per-symbol`). When the frequencies of the symbols
tend to `pᵢ` and the encoder allots `-log₂ qᵢ` bits to the symbol `i`, the length per symbol of the
code approaches (2.3), `-∑ᵢ pᵢ log₂ qᵢ`. This limit is at least the entropy of `p`, and by (2.1) it
equals this minimum only if the model `q` coincides with the source `p`. -/
theorem perSymbolLength_model {p q : Fin n → ℝ} (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) {x : ℕ → Fin n}
    (hx : ∀ i, Tendsto (fun N ↦ (symbolCount (firstSymbols x N) i : ℝ) / N) atTop (𝓝 (p i))) :
    Tendsto (fun N ↦ ((arithmeticCode (fun i ↦ -logb 2 (q i)) (firstSymbols x N)).length : ℝ) / N)
      atTop (𝓝 (-∑ i, p i * logb 2 (q i))) ∧
    entropyBits p ≤ -∑ i, p i * logb 2 (q i) ∧
    (-∑ i, p i * logb 2 (q i) = entropyBits p ↔ q = p) := by
  have hp : ∀ i, 0 ≤ p i := fun i ↦ ge_of_tendsto' (hx i) fun N ↦ by positivity
  obtain ⟨h1, h2⟩ := entropyBits_le hp hq (hp1.trans hq1.symm)
  refine ⟨?_, h1, eq_comm.trans (h2.trans eq_comm)⟩
  have h3 := perSymbolLength_tendsto (sum_two_rpow_logb hq hq1).le hx
  simpa [mul_neg, sum_neg_distrib] using h3

/-! ### Kraft's inequality -/

/-- If lengths `lᵢ` satisfy Kraft's inequality `∑ᵢ 2 ^ (-lᵢ) ≤ 1`, the mean length `∑ᵢ pᵢ lᵢ` is at
least the entropy, and it equals the entropy only for `lᵢ = -log₂ pᵢ`, that is `2 ^ (-lᵢ) = pᵢ`. -/
theorem entropyBits_le_sum_mul_length {p l : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hl : ∑ i, (2 : ℝ) ^ (-l i) ≤ 1) :
    entropyBits p ≤ ∑ i, p i * l i ∧
      (entropyBits p = ∑ i, p i * l i ↔ ∀ i, (2 : ℝ) ^ (-l i) = p i) := by
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  set K := ∑ i, (2 : ℝ) ^ (-l i) with hK
  have hK0 : 0 < K := sum_pos (fun i _ ↦ by positivity) univ_nonempty
  set q : Fin n → ℝ := fun i ↦ 2 ^ (-l i) / K with hq
  have hq0 : ∀ i, 0 < q i := fun i ↦ by positivity
  have hq1 : ∑ i, q i = 1 := by rw [hq, ← sum_div, ← hK, div_self hK0.ne']
  obtain ⟨h1, h2⟩ := entropyBits_le hp hq0 (hp1.trans hq1.symm)
  have h3 : -∑ i, p i * logb 2 (q i) = ∑ i, p i * l i + logb 2 K := by
    have h4 : ∀ i, p i * logb 2 (q i) = -(p i * l i) - p i * logb 2 K := fun i ↦ by
      rw [hq]
      simp only
      rw [logb_div (by positivity) hK0.ne', logb_rpow two_pos (by norm_num)]
      ring
    simp_rw [h4]
    rw [sum_sub_distrib, ← sum_mul, hp1, sum_neg_distrib]
    ring
  have h5 : logb 2 K ≤ 0 := logb_nonpos one_lt_two hK0.le hl
  rw [h3] at h1 h2
  refine ⟨by linarith, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h6 : logb 2 K = 0 := by linarith
    have h7 := h2.1 (by rw [h6, add_zero, h])
    have h8 : K = 1 := by
      rcases (logb_eq_zero.1 h6) with h9 | h9 | h9 | h9 | h9 | h9 <;> linarith
    intro i
    rw [h7, hq]
    simp only
    rw [h8, div_one]
  · have h6 : K = 1 := by rw [hK, ← hp1]; exact sum_congr rfl fun i _ ↦ h i
    have h7 := h2.2 (funext fun i ↦ by rw [hq]; simp only; rw [h6, div_one, h i])
    rwa [h6, logb_one, add_zero] at h7

/-- For the best choice of the lengths, among all real numbers `lᵢ` that satisfy Kraft's inequality,
equality holds in it, so that `2 ^ (-lᵢ)` defines a probability distribution. -/
theorem kraft_eq_of_best {p l : Fin n → ℝ} (hp1 : ∑ i, p i = 1) (hl : ∑ i, (2 : ℝ) ^ (-l i) ≤ 1)
    (hbest : ∀ l' : Fin n → ℝ, ∑ i, (2 : ℝ) ^ (-l' i) ≤ 1 → ∑ i, p i * l i ≤ ∑ i, p i * l' i) :
    ∑ i, (2 : ℝ) ^ (-l i) = 1 := by
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  set K := ∑ i, (2 : ℝ) ^ (-l i) with hK
  have hK0 : 0 < K := sum_pos (fun i _ ↦ by positivity) univ_nonempty
  have h1 := hbest (fun i ↦ l i + logb 2 K) (le_of_eq (by
    have : ∀ i, (2 : ℝ) ^ (-(l i + logb 2 K)) = 2 ^ (-l i) / K := fun i ↦ by
      rw [neg_add, rpow_add two_pos, rpow_neg two_pos.le (logb 2 K),
        rpow_logb two_pos (by norm_num) hK0, div_eq_mul_inv]
    simp_rw [this]
    rw [← sum_div, ← hK, div_self hK0.ne']))
  have h2 : ∑ i, p i * (l i + logb 2 K) = ∑ i, p i * l i + logb 2 K := by
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, hp1, one_mul]
  rw [h2] at h1
  have h3 : 0 ≤ logb 2 K := by linarith
  refine le_antisymm hl ?_
  by_contra h
  exact absurd (logb_neg one_lt_two hK0 (not_le.1 h)) (not_lt.2 h3)

/-- **Lengths of a decodable code** (`rem:kraft`). If the symbol `i` is allotted the codeword `c i`
of `lᵢ` bits and strings can be decoded, then `∑ᵢ 2 ^ (-lᵢ) ≤ 1`, and by (2.1) the mean length per
symbol is at least the entropy, with equality only if `2 ^ (-lᵢ) = pᵢ`. -/
theorem entropyBits_le_of_decodable {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (c : Fin n → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    ∑ i, (2 : ℝ) ^ (-((c i).length : ℝ)) ≤ 1 ∧
      entropyBits p ≤ ∑ i, p i * (c i).length ∧
      (entropyBits p = ∑ i, p i * (c i).length ↔ ∀ i, (2 : ℝ) ^ (-((c i).length : ℝ)) = p i) :=
  ⟨kraft_of_decodable c hc hdec,
    entropyBits_le_sum_mul_length hp hp1 (kraft_of_decodable c hc hdec)⟩

/-! ### Sources -/

theorem symbolCount_firstSymbols (x : ℕ → Fin n) (N : ℕ) (i : Fin n) :
    (symbolCount (firstSymbols x N) i : ℝ) = ∑ t ∈ range N, if x t = i then (1 : ℝ) else 0 := by
  rw [symbolCount, card_filter,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ if x t = i then (1 : ℝ) else 0)]
  push_cast
  rfl

/-- **The frequencies of an independent source.** If the symbols are independent with probabilities
`pᵢ`, then almost surely `kᵢ / N → pᵢ` for all `i`. -/
theorem frequency_tendsto_of_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin n} (hX : ∀ t, Measurable (X t))
    (hindep : iIndepFun X μ) {p : Fin n → ℝ} (hp : ∀ t i, μ.real {ω | X t ω = i} = p i) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun N ↦ (symbolCount (firstSymbols (fun t ↦ X t ω) N) i : ℝ) / N) atTop
      (𝓝 (p i)) := by
  rw [ae_all_iff]
  intro i
  set φ : Fin n → ℝ := fun j ↦ if j = i then 1 else 0 with hφ
  have hφm : Measurable φ := measurable_of_finite φ
  have hlaw : ∀ t, μ.map (X t) = μ.map (X 0) := fun t ↦ by
    refine Measure.ext_of_singleton fun j ↦ ?_
    rw [Measure.map_apply (hX t) (measurableSet_singleton j),
      Measure.map_apply (hX 0) (measurableSet_singleton j)]
    have := (hp t j).trans (hp 0 j).symm
    exact (measureReal_eq_measureReal_iff).1 this
  have h1 := strong_law_ae_real (μ := μ) (fun t ω ↦ φ (X t ω))
    (Integrable.of_bound (hφm.comp (hX 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simp only [hφ]; split_ifs <;> simp))
    (fun s t hst ↦ (hindep.indepFun hst).comp hφm hφm)
    (fun t ↦ IdentDistrib.comp (u := φ) ⟨(hX t).aemeasurable, (hX 0).aemeasurable, hlaw t⟩ hφm)
  have h2 : ∫ ω, φ (X 0 ω) ∂μ = p i := by
    have hm : MeasurableSet {ω | X 0 ω = i} := (hX 0) (measurableSet_singleton i)
    rw [← hp 0 i, ← integral_indicator_one hm]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [hφ, Set.indicator_apply]
  rw [h2] at h1
  filter_upwards [h1] with ω hω
  refine hω.congr fun N ↦ ?_
  rw [symbolCount_firstSymbols]

/-- **The frequencies of an ergodic source.** Let the shift be ergodic for the law `μ` of a sequence
of symbols, with `pᵢ` the probability of the symbol `i`. Then almost surely `kᵢ / N → pᵢ` for all
`i`. -/
theorem frequency_tendsto_of_ergodic {μ : Measure (ℕ → Fin n)} [IsProbabilityMeasure μ]
    (hμ : Ergodic (fun (x : ℕ → Fin n) t ↦ x (t + 1)) μ) :
    ∀ᵐ x ∂μ, ∀ i, Tendsto (fun N ↦ (symbolCount (firstSymbols x N) i : ℝ) / N) atTop
      (𝓝 (μ.real {x | x 0 = i})) := by
  rw [ae_all_iff]
  intro i
  set φ : (ℕ → Fin n) → ℝ := fun x ↦ if x 0 = i then 1 else 0 with hφ
  have hmeas : MeasurableSet {x : ℕ → Fin n | x 0 = i} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hφm : Measurable φ := Measurable.ite hmeas measurable_const measurable_const
  have h1 := InformationTheory.tendsto_birkhoffAverage_of_ergodic hμ (φ := φ)
    (Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simp only [hφ]; split_ifs <;> simp))
  have h2 : ∫ x, φ x ∂μ = μ.real {x | x 0 = i} := by
    rw [← integral_indicator_one hmeas]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [hφ, Set.indicator_apply])
  rw [h2] at h1
  have h3 : ∀ (t : ℕ) (x : ℕ → Fin n), (fun (x : ℕ → Fin n) t ↦ x (t + 1))^[t] x 0 = x t := by
    intro t
    induction t with
    | zero => exact fun x ↦ rfl
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply, ih]
  filter_upwards [h1] with x hx
  refine hx.congr fun N ↦ ?_
  rw [symbolCount_firstSymbols, div_eq_inv_mul]
  simp only [hφ, h3]

end Rissanen1978
