module

public import Rissanen1978.Section3.Length
public import Rissanen1978.Section4.Minimum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The structure parameters of the linear models

The length (4.4) is the length (3.3), (3.4) for the model (4.1) with Gaussian noise. For this model
the claims of the paper on the structure `(n, m)` are the following. A larger structure contains the
smaller ones, so that least squares and maximum likelihood never prefer a smaller one, and they do
not find the structure of white noise. The length of the parameters is what a larger structure
costs. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology ProbabilityTheory MeasureTheory
open scoped NNReal

variable {n m n' m' : ℕ}

/-- **Equation (4.4)** (`eq:4.4`). The length (3.3), (3.4) for the model (4.1) with the Gaussian
density of variance `r = ξ₀` is `totalLength`, when no term of `L(θ)` is dropped. Its terms are
nonnegative under the conditions of `noiseTerm_nonneg_iff` and `paramTerm_nonneg_iff`. -/
theorem equation4_4 (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {δ ξ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) (h : ∀ i, δ i ≤ |ξ i|) :
    dataLength (q := 1) N ε (fun v ↦ gaussianPDFReal 0 (ξ none).toNNReal (v 0))
      (fun t _ ↦ residual (fun i ↦ ξ (some i)) x t) n m δ ξ = totalLength N x ε δ ξ := by
  have hr : (ξ none).toNNReal ≠ 0 := by simpa using h0
  have h1 := equation4_3 N (residual (fun i ↦ ξ (some i)) x) hε hr
  rw [coe_toNNReal _ h0.le] at h1
  rw [dataLength, paramLength_eq n m hδ h, noiseLength, ← sum_neg_distrib]
  simp only [pow_one]
  rw [h1, totalLength]
  ring

/-- The terms of the length of the noise in (4.4) are nonnegative, as lengths are, for all values of
the noise if and only if `ε² ≤ 2πr`: the density of variance `r` is at most `1 / √(2πr)`. -/
theorem noiseTerm_nonneg_iff {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    (∀ e, 0 ≤ -log (ε * gaussianPDFReal 0 r.toNNReal e)) ↔ ε ^ 2 ≤ 2 * π * r := by
  have hs : 0 < √(2 * π * r) := by positivity
  have h1 : ∀ e, ε * gaussianPDFReal 0 r.toNNReal e =
      ε / √(2 * π * r) * exp (-(e - 0) ^ 2 / (2 * r)) := fun e ↦ by
    rw [gaussianPDFReal, coe_toNNReal _ hr.le]
    ring
  have h2 : ε / √(2 * π * r) ≤ 1 ↔ ε ^ 2 ≤ 2 * π * r := by
    rw [div_le_one hs, le_sqrt hε.le (by positivity)]
  rw [← h2]
  refine ⟨fun h ↦ ?_, fun h e ↦ ?_⟩
  · have h3 := h 0
    rw [h1, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one] at h3
    exact (log_nonpos_iff (by positivity)).1 (by linarith)
  · rw [h1, Left.nonneg_neg_iff]
    have h3 : exp (-(e - 0) ^ 2 / (2 * r)) ≤ 1 := exp_le_one_iff.2 <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    exact log_nonpos (by positivity) ((mul_le_mul h h3 (exp_pos _).le zero_le_one).trans_eq
      (one_mul 1))

/-- The term of a nonzero parameter in (4.4) is nonnegative, as a length is, if and only if the
parameter is at least as large as its precision. -/
theorem paramTerm_nonneg_iff {ξ δ : ℝ} (hξ : ξ ≠ 0) (hδ : 0 < δ) :
    0 ≤ log (|ξ| / δ) ↔ δ ≤ |ξ| := by
  rw [log_nonneg_iff (by positivity), one_le_div hδ]

/-! ### Nested structures -/

/-- The coefficients of the structure `(n, m)` as coefficients of a larger structure, the additional
ones being zero. -/
noncomputable def extendCoef (n' m' : ℕ) (c : Fin n ⊕ Fin m → ℝ) : Fin n' ⊕ Fin m' → ℝ :=
  Sum.elim (fun i ↦ if h : (i : ℕ) < n then c (.inl ⟨i, h⟩) else 0)
    fun j ↦ if h : (j : ℕ) < m then c (.inr ⟨j, h⟩) else 0

private theorem sum_extend {k k' : ℕ} (hk : k ≤ k') (a : Fin k → ℝ) (y : ℕ → ℝ) :
    ∑ i : Fin k', (if h : (i : ℕ) < k then a ⟨i, h⟩ else 0) * y i = ∑ i : Fin k, a i * y i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun i ↦ (if h : i < k then a ⟨i, h⟩ else 0) * y i)
  rw [h1 k', ← sum_subset (range_subset_range.2 hk), ← h1 k]
  · exact sum_congr rfl fun i _ ↦ by simp
  · intro i _ hi
    simp [mem_range.not.1 hi]

/-- A larger structure gives the same noise when the additional coefficients are zero. -/
theorem residual_extendCoef (hn : n ≤ n') (hm : m ≤ m') (c : Fin n ⊕ Fin m → ℝ) (x : ℕ → ℝ) :
    residual (extendCoef n' m' c) x = residual c x := by
  refine ((equation4_1 _ x _).1 fun t ↦ ?_).symm
  simp only [extendCoef, Sum.elim_inl, Sum.elim_inr]
  rw [sum_extend hn (fun i ↦ c (.inl i)) (lag x t),
    sum_extend hm (fun j ↦ c (.inr j)) (lag (residual c x) t)]
  exact (equation4_1 c x _).2 rfl t

/-- **The criteria without a cost for the parameters** (`rem:usual-criteria`). The least sum of
squares `∑ e_t²`, and with it the minimized prediction error and the maximized likelihood, never
increases when the structure is enlarged: for every parameter of the smaller structure there is one
of the larger structure with the same noise. -/
theorem iInf_sumSq_le (N : ℕ) (x : ℕ → ℝ) (hn : n ≤ n') (hm : m ≤ m') :
    ⨅ c : Fin n' ⊕ Fin m' → ℝ, sumSq N x c ≤ ⨅ c : Fin n ⊕ Fin m → ℝ, sumSq N x c := by
  refine le_ciInf fun c ↦ ?_
  have h : sumSq N x (extendCoef n' m' c) = sumSq N x c := by
    simp only [sumSq, residual_extendCoef hn hm]
  rw [← h]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sumSq_nonneg _ _ _⟩ _

theorem sumSq_zero (N : ℕ) (x : ℕ → ℝ) (c : Fin 0 ⊕ Fin 0 → ℝ) :
    sumSq N x c = ∑ t ∈ range N, x t ^ 2 := by
  simp [sumSq, residual_eq]

theorem sumSq_one (N : ℕ) (x : ℕ → ℝ) (c : Fin 1 ⊕ Fin 0 → ℝ) :
    sumSq N x c = ∑ t ∈ range N, x t ^ 2 + 2 * c (.inl 0) * ∑ t ∈ range N, x t * lag x t 0 +
      c (.inl 0) ^ 2 * ∑ t ∈ range N, lag x t 0 ^ 2 := by
  simp only [sumSq, residual_eq, univ_unique, Fin.default_eq_zero, sum_singleton, univ_eq_empty,
    sum_empty, sub_zero, mul_sum, ← sum_add_distrib, Fin.val_zero]
  exact sum_congr rfl fun t _ ↦ by ring

/-- If the first order correlation `∑ x_t x_{t-1}` of the data is not zero, then an autoregressive
term decreases the sum of squares. -/
theorem exists_sumSq_lt {N : ℕ} {x : ℕ → ℝ} (h : ∑ t ∈ range N, x t * lag x t 0 ≠ 0)
    (c₀ : Fin 0 ⊕ Fin 0 → ℝ) : ∃ c : Fin 1 ⊕ Fin 0 → ℝ, sumSq N x c < sumSq N x c₀ := by
  set B := ∑ t ∈ range N, x t * lag x t 0 with hB
  set C := ∑ t ∈ range N, lag x t 0 ^ 2 with hC
  have hC0 : 0 < C := by
    refine (sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne fun h1 ↦ h ?_
    have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1.symm
    refine sum_eq_zero fun t ht ↦ ?_
    rw [pow_eq_zero_iff two_ne_zero |>.1 (h2 t ht), mul_zero]
  refine ⟨fun _ ↦ -B / C, ?_⟩
  rw [sumSq_one, sumSq_zero, ← hB, ← hC]
  have h3 : 2 * (-B / C) * B + (-B / C) ^ 2 * C = -(B ^ 2 / C) := by
    field_simp
    ring
  have h4 : 0 < B ^ 2 / C := by positivity
  linarith

/-- The data of length `N ≥ 2` with zero first order correlation form a null set. -/
theorem volume_correlation_eq_zero (N : ℕ) :
    volume {y : Fin (N + 2) → ℝ | ∑ t : Fin (N + 1), y t.succ * y t.castSucc = 0} = 0 := by
  set σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) ↦ ℝ) (Fin.last (N + 1)) with hσ
  have hσm : MeasurePreserving σ := volume_preserving_piFinSuccAbove _ _
  -- the sum is an affine function of the last value, whose slope is the value before it
  set S : (Fin (N + 1) → ℝ) → ℝ := fun z ↦ ∑ t : Fin N, z t.succ * z t.castSucc with hS
  set A : Set (ℝ × (Fin (N + 1) → ℝ)) := {p | S p.2 + p.1 * p.2 (Fin.last N) = 0} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_eq_fun ?_ measurable_const
    simp only [hS]
    fun_prop
  have h1 : {y : Fin (N + 2) → ℝ | ∑ t : Fin (N + 1), y t.succ * y t.castSucc = 0} = σ ⁻¹' A := by
    ext y
    have h2 : ∀ j : Fin (N + 1), (σ y).2 j = y j.castSucc := fun j ↦ by
      rw [← Fin.succAbove_last_apply]; rfl
    have h3 : (σ y).1 = y (Fin.last (N + 1)) := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hA, hS, h2, h3, Fin.sum_univ_castSucc,
      Fin.succ_last, Fin.succ_castSucc]
  rw [h1, hσm.measure_preimage hAm.nullMeasurableSet]
  change (volume.prod volume) A = 0
  rw [Measure.prod_apply_symm hAm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hAm)]
  have h4 : ∀ᵐ z : Fin (N + 1) → ℝ, z (Fin.last N) ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ))
      (Fin.last N)).ae (Measure.ae_ne volume 0)
  filter_upwards [h4] with z hz
  refine measure_mono_null (t := {-(S z) / z (Fin.last N)}) (fun a ha ↦ ?_) (by simp)
  have h5 : S z + a * z (Fin.last N) = 0 := ha
  rw [Set.mem_singleton_iff, eq_div_iff hz]
  linarith

/-- **Maximum likelihood does not find the structure** (`rem:overfit-structure`). Let the data be of
the structure `(0, 0)`, so that `x_t = e_t`, with any noise whose first `N ≥ 2` values have a law
that is absolutely continuous, such as independent Gaussian values. Then almost surely the structure
`(1, 0)` has parameters with a smaller sum of squares: the criteria of least squares and of maximum
likelihood do not select the true structure, for any number of observations.

Departure from the paper: the print gives the reason in general terms, that more parameters bring
the first term of (3.3) as near to the entropy as one likes (`histogram_limit`). This does not
concern a single additional parameter. Here one autoregressive term decreases the sum of squares,
unless the correlation `∑ x_t x_{t-1}` is zero (`exists_sumSq_lt`), which has probability zero. -/
theorem ae_exists_sumSq_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → ℕ → ℝ} {N : ℕ}
    (hm : Measurable fun ω (t : Fin (N + 2)) ↦ x ω t)
    (hx : P.map (fun ω (t : Fin (N + 2)) ↦ x ω t) ≪ volume) (c₀ : Fin 0 ⊕ Fin 0 → ℝ) :
    ∀ᵐ ω ∂P, ∃ c : Fin 1 ⊕ Fin 0 → ℝ, sumSq (N + 2) (x ω) c < sumSq (N + 2) (x ω) c₀ := by
  have h1 : ∀ᵐ y ∂P.map (fun ω (t : Fin (N + 2)) ↦ x ω t),
      ∑ t : Fin (N + 1), y t.succ * y t.castSucc ≠ 0 :=
    hx.ae_le (ae_iff.2 (by simpa only [not_not] using volume_correlation_eq_zero N))
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with ω hω
  refine exists_sumSq_lt ?_ c₀
  rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range fun t ↦ x ω (t + 1) * lag (x ω) (t + 1) 0]
  simpa [lag] using hω

/-! ### Redundant parameters -/

/-- The parameters of the model `x_t + x_{t-1} + x_{t-2} + x_{t-3} = e_t`, of the structure
`(3, 0)`, with the variance `r`. -/
def fullParams (r : ℝ) : ParamIndex 3 0 → ℝ
  | none => r
  | some _ => 1

/-- The parameters of the model `x_t - x_{t-4} = e_t - e_{t-1}`, of the structure `(4, 1)`, with the
variance `r`: the equation of `fullParams` with the factor `1 - B` on both sides, `B` being the
backward shift. -/
def factorParams (r : ℝ) : ParamIndex 4 1 → ℝ
  | none => r
  | some (.inl i) => if i = 3 then -1 else 0
  | some (.inr _) => -1

theorem residual_factorParams (r : ℝ) (x : ℕ → ℝ) :
    residual (fun i ↦ factorParams r (some i)) x = residual (fun i ↦ fullParams r (some i)) x := by
  set e := residual (fun i ↦ fullParams r (some i)) x with he
  have h1 : ∀ t, e t = x t + (lag x t 0 + lag x t 1 + lag x t 2) := fun t ↦ by
    rw [he, residual_eq]
    simp [fullParams, Fin.sum_univ_three]
  refine ((equation4_1 _ x e).1 fun t ↦ ?_).symm
  simp only [factorParams, Fin.sum_univ_four, univ_unique, Fin.default_eq_zero, sum_singleton]
  norm_num [Fin.ext_iff]
  have h2 : lag e t 0 = lag x t 0 + lag x t 1 + lag x t 2 + lag x t 3 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [lag]
    · have h3 : ∀ i, lag x (t - 1) i = lag x t (i + 1) := fun i ↦ by
        unfold lag
        by_cases hi : i < t - 1
        · rw [ite_eq_left hi, ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right hi, ite_eq_right (by omega)]
      have h4 : lag e t 0 = e (t - 1) := by simp [lag, ht]
      have h5 : lag x t 0 = x (t - 1) := by simp [lag, ht]
      rw [h4, h1, h3, h3, h3, h5]
      ring
  rw [h2, h1]
  ring

/-- **A redundant parameterization can be the shorter one** (`rem:redundant-counterexample`). The
models `x_t + x_{t-1} + x_{t-2} + x_{t-3} = e_t` and `x_t - x_{t-4} = e_t - e_{t-1}` assign the same
noise to all data, the second one having the common factor `1 - B`, so that its structure `(4, 1)`
is larger than necessary. With the same precision `δ < 2/5` for all the parameters, the length
(3.3), (3.4) of the data is smaller for the second model, for all data and every density of the
noise. The length of the description thus need not select the parameterization without redundancy.
-/
theorem redundant_shorter (N : ℕ) (ε : ℝ) (p : (Fin 1 → ℝ) → ℝ) (x : ℕ → ℝ) {r δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 / 5) :
    residual (fun i ↦ factorParams r (some i)) x = residual (fun i ↦ fullParams r (some i)) x ∧
      dataLength N ε p (fun t _ ↦ residual (fun i ↦ factorParams r (some i)) x t) 4 1 (fun _ ↦ δ)
          (factorParams r) <
        dataLength N ε p (fun t _ ↦ residual (fun i ↦ fullParams r (some i)) x t) 3 0 (fun _ ↦ δ)
          (fullParams r) := by
  refine ⟨residual_factorParams r x, ?_⟩
  have h1 : log⁺ (1 / δ) = -log δ := by
    rw [posLog_eq_log, one_div, log_inv]
    rw [abs_of_pos (by positivity), le_div_iff₀ hδ]
    linarith
  have h2 : log 10 + log δ < log 4 := by
    rw [← log_mul (by norm_num) hδ.ne']
    exact log_lt_log (by positivity) (by linarith)
  rw [residual_factorParams, dataLength, dataLength, add_lt_add_iff_left, paramLength, paramLength]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, factorParams, fullParams, Fin.sum_univ_four,
    Fin.sum_univ_three, univ_unique, sum_singleton, univ_eq_empty, sum_empty]
  norm_num [Fin.ext_iff] at h1 ⊢
  rw [h1]
  linarith

end Rissanen1978
