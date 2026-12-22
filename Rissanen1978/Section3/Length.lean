module

public import Rissanen1978.External.Rissanen1976.ArithmeticCode
public import Rissanen1978.Section2.Gibbs

/-! # The length of the data (3.3), (3.4)

The data are described by the noise `e` and the parameters `θ`. The length is
`L(x, θ) = L(e/θ) + L(θ)`, where the noise, written with the precision `±ε/2`, costs
`-log ε^q p(e_t)` for each of its values, and the parameters, written with the precisions `±δᵢ/2`,
cost `log (|ξᵢ| / δᵢ)` each and `log (n + 1)(m + 1)` for the structure. -/

@[expose] public section

open Real Finset Filter Topology InformationTheory

namespace Rissanen1978

/-- The length `L(e/θ) = -∑ log ε^q p(e_t)` of (3.4), in natural units, of the noise `e₁, …, e_N`
with values in `ℝ^q`, written with the precision `±ε/2` by means of the density `p`. The print omits
the minus sign, which (4.3) has. -/
noncomputable def noiseLength {q : ℕ} (N : ℕ) (ε : ℝ) (p : (Fin q → ℝ) → ℝ)
    (e : ℕ → Fin q → ℝ) : ℝ :=
  -∑ t ∈ range N, log (ε ^ q * p (e t))

/-- The length `L(θ) = log (n + 1)(m + 1) + ∑ᵢ log (|ξᵢ| / δᵢ)` of (3.4), in natural units, of the
structure `(n, m)` and of the parameters `ξᵢ` written with the precisions `±δᵢ/2`. The terms with
`|ξᵢ| / δᵢ < 1` are dropped, as the paper prescribes, by the use of `log⁺ = max 0 log`. -/
noncomputable def paramLength {κ : Type*} [Fintype κ] (n m : ℕ) (δ ξ : κ → ℝ) : ℝ :=
  log ((n + 1) * (m + 1)) + ∑ i, log⁺ (|ξ i| / δ i)

/-- The length `L(x, θ) = L(e/θ) + L(θ)` of the data, which the noise `e` and the parameters `θ`
determine. -/
noncomputable def dataLength {q : ℕ} {κ : Type*} [Fintype κ] (N : ℕ) (ε : ℝ) (p : (Fin q → ℝ) → ℝ)
    (e : ℕ → Fin q → ℝ) (n m : ℕ) (δ ξ : κ → ℝ) : ℝ :=
  noiseLength N ε p e + paramLength n m δ ξ

/-- The length `L(e/θ) = -∑ log c p(e_t)` of (3.4), with `c = ε^q`, as an extended number: it is
`+∞` when the density `p` of the model vanishes at one of the values of the noise. -/
noncomputable def extNoiseLength {E : Type*} (N : ℕ) (c : ℝ) (p : E → ℝ) (e : ℕ → E) : EReal :=
  ∑ t ∈ range N, -elog (c * p (e t))

section Extended

variable {E E' : Type*} {N : ℕ} {c : ℝ} {p : E → ℝ} {p' : E' → ℝ} {e : ℕ → E} {e' : ℕ → E'}

theorem extNoiseLength_of_pos (hc : 0 < c) (h : ∀ t < N, 0 < p (e t)) :
    extNoiseLength N c p e = ((∑ t ∈ range N, -log (c * p (e t)) : ℝ) : EReal) := by
  rw [extNoiseLength, EReal.coe_finsetSum]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [elog_of_pos (mul_pos hc (h t (mem_range.1 ht))), EReal.coe_neg]

theorem extNoiseLength_eq_top (hc : 0 < c) {t : ℕ} (ht : t < N) (h : p (e t) ≤ 0) :
    extNoiseLength N c p e = ⊤ := by
  have h1 : ∀ x, -elog x ≠ ⊥ := fun x ↦ by
    rw [Ne, EReal.neg_eq_bot_iff, elog, ENNReal.log_eq_top_iff]
    exact ENNReal.ofReal_ne_top
  have h2 : ∀ s : Finset ℕ, ∑ t ∈ s, -elog (c * p (e t)) ≠ ⊥ := fun s ↦
    sum_induction _ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp)
      fun _ _ ↦ h1 _
  rw [extNoiseLength, ← add_sum_erase _ _ (mem_range.2 ht), elog,
    ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le h), ENNReal.log_zero,
    EReal.neg_bot, EReal.top_add_of_ne_bot (h2 _)]

/-- When the density of one model is positive at the values of its noise, a model with at most the
same length has this property too, and the logarithms in both lengths are those of positive numbers.
-/
theorem sum_le_of_extNoiseLength_le (hc : 0 < c) (h : ∀ t < N, 0 < p' (e' t)) {ℓ ℓ' : ℝ}
    (hle : extNoiseLength N c p e + ℓ ≤ extNoiseLength N c p' e' + ℓ') :
    ∑ t ∈ range N, -log (c * p (e t)) + ℓ ≤ ∑ t ∈ range N, -log (c * p' (e' t)) + ℓ' := by
  rw [extNoiseLength_of_pos hc h, ← EReal.coe_add] at hle
  by_cases h1 : ∀ t < N, 0 < p (e t)
  · rw [extNoiseLength_of_pos hc h1, ← EReal.coe_add] at hle
    exact_mod_cast hle
  · push Not at h1
    obtain ⟨t, ht, h1⟩ := h1
    rw [extNoiseLength_eq_top hc ht h1, EReal.top_add_coe, top_le_iff] at hle
    exact absurd hle (EReal.coe_ne_top _)

end Extended

variable {q : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- **Equation (3.3)** (`eq:3.3`): the per symbol length is `(1/N) L(e/θ) + (1/N) L(θ)`. For fixed
parameters and precisions the second term tends to zero as `N → ∞`. -/
theorem equation3_3 (ε : ℝ) (p : (Fin q → ℝ) → ℝ) (e : ℕ → Fin q → ℝ) (n m : ℕ) (δ ξ : κ → ℝ) :
    (∀ N : ℕ, 1 / N * dataLength N ε p e n m δ ξ =
      1 / N * noiseLength N ε p e + 1 / N * paramLength n m δ ξ) ∧
      Tendsto (fun N : ℕ ↦ 1 / N * paramLength n m δ ξ) atTop (𝓝 0) := by
  refine ⟨fun N ↦ mul_add _ _ _, ?_⟩
  refine (tendsto_const_div_atTop_nhds_zero_nat (paramLength n m δ ξ)).congr fun N ↦ ?_
  ring

/-- **The sign in (3.4)** (`eq:3.4`). When the numbers `ε^q p(e_t)` are probabilities, the length
`L(e/θ)` is nonnegative. The sum `∑ log ε^q p(e_t)` that is printed is at most `0`, and it is
negative as soon as one of the probabilities is smaller than one. -/
theorem noiseLength_nonneg {N : ℕ} {ε : ℝ} {p : (Fin q → ℝ) → ℝ} {e : ℕ → Fin q → ℝ}
    (h0 : ∀ t < N, 0 < ε ^ q * p (e t)) (h1 : ∀ t < N, ε ^ q * p (e t) ≤ 1) :
    0 ≤ noiseLength N ε p e ∧
      ((∃ t < N, ε ^ q * p (e t) < 1) → ∑ t ∈ range N, log (ε ^ q * p (e t)) < 0) := by
  have h2 : ∀ t ∈ range N, log (ε ^ q * p (e t)) ≤ 0 := fun t ht ↦
    log_nonpos (h0 t (mem_range.1 ht)).le (h1 t (mem_range.1 ht))
  refine ⟨neg_nonneg.2 (sum_nonpos h2), fun ⟨t, ht, h3⟩ ↦ ?_⟩
  exact sum_neg' h2 ⟨t, mem_range.2 ht, log_neg (h0 t ht) h3⟩

theorem paramLength_nonneg (n m : ℕ) (δ ξ : κ → ℝ) : 0 ≤ paramLength n m δ ξ := by
  refine add_nonneg (log_nonneg ?_) (sum_nonneg fun _ _ ↦ posLog_nonneg)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

/-- When no term is dropped, `L(θ)` is the sum printed in (3.4). -/
theorem paramLength_eq (n m : ℕ) {δ ξ : κ → ℝ} (hδ : ∀ i, 0 < δ i) (h : ∀ i, δ i ≤ |ξ i|) :
    paramLength n m δ ξ = log ((n + 1) * (m + 1)) + ∑ i, log (|ξ i| / δ i) := by
  refine congrArg _ (sum_congr rfl fun i _ ↦ posLog_eq_log ?_)
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (hδ i).le)]
  exact (one_le_div (hδ i)).2 (h i)

/-- **Redundant parameters cost bits** (`rem:redundant`). When the parameters `ζ` are added to `ξ`,
and the structure grows from `(n, m)` to `(n', m')`, without a change of the noise and of its
density, the length of the data grows by `log ((n' + 1)(m' + 1) / ((n + 1)(m + 1))) + ∑ⱼ log⁺ (|ζⱼ|
/ δⱼ')`, which is nonnegative, and positive if the structure is larger. -/
theorem redundant_parameters (N : ℕ) (ε : ℝ) (p : (Fin q → ℝ) → ℝ) (e : ℕ → Fin q → ℝ)
    {n m n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (δ ξ : κ → ℝ) (δ' ζ : κ' → ℝ) :
    dataLength N ε p e n' m' (Sum.elim δ δ') (Sum.elim ξ ζ) - dataLength N ε p e n m δ ξ =
        log (((n' + 1) * (m' + 1)) / ((n + 1) * (m + 1))) + ∑ j, log⁺ (|ζ j| / δ' j) ∧
      dataLength N ε p e n m δ ξ ≤ dataLength N ε p e n' m' (Sum.elim δ δ') (Sum.elim ξ ζ) ∧
      ((n, m) ≠ (n', m') →
        dataLength N ε p e n m δ ξ < dataLength N ε p e n' m' (Sum.elim δ δ') (Sum.elim ξ ζ)) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn' : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have h1 : dataLength N ε p e n' m' (Sum.elim δ δ') (Sum.elim ξ ζ) - dataLength N ε p e n m δ ξ =
      log (((n' + 1) * (m' + 1)) / ((n + 1) * (m + 1))) + ∑ j, log⁺ (|ζ j| / δ' j) := by
    rw [log_div (by positivity) (by positivity)]
    simp only [dataLength, paramLength, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  have h2 : 0 ≤ ∑ j, log⁺ (|ζ j| / δ' j) := sum_nonneg fun _ _ ↦ posLog_nonneg
  have h3 : 1 ≤ ((n' + 1 : ℝ) * (m' + 1)) / ((n + 1) * (m + 1)) := by
    rw [one_le_div (by positivity)]
    gcongr
  refine ⟨h1, by linarith [log_nonneg h3], fun hne ↦ ?_⟩
  have h4 : 1 < ((n' + 1 : ℝ) * (m' + 1)) / ((n + 1) * (m + 1)) := by
    rw [one_lt_div (by positivity)]
    rcases hn.eq_or_lt with rfl | h
    · have h5 : m < m' := lt_of_le_of_ne hm fun h ↦ hne (by rw [h])
      have : (m : ℝ) < m' := by exact_mod_cast h5
      gcongr
    · have : (n : ℝ) < n' := by exact_mod_cast h
      nlinarith
  linarith [log_pos h4]

/-! ### The prior distribution of the integers -/

/-- **The prior probability `1/j`** (`rem:prior`). A length `log j` for the integer `j ≥ 1`
corresponds to the probabilities `1/j`, whose sum diverges. Accordingly, no decodable binary code of
the positive integers has codewords of length at most `log₂ j + C`, for any constant `C`. The length
`L(θ)` in (3.4) thus omits a part that is not bounded. -/
theorem no_prior_one_div :
    ¬ Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) ∧
      ∀ c : ℕ → List Bool, Function.Injective c → IsUniquelyDecodable (Set.range c) →
        ∀ C : ℝ, ∃ j : ℕ, logb 2 (j + 1) + C < (c j).length := by
  have h1 : ¬ Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) := by
    have h := (summable_nat_add_iff (f := fun j : ℕ ↦ 1 / (j : ℝ)) 1).not.2
      Real.not_summable_one_div_natCast
    simpa using h
  refine ⟨h1, fun c hc hdec C ↦ ?_⟩
  by_contra! hle
  apply h1
  have h2 : ∀ n, ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ≤ 2 ^ C := fun n ↦ by
    have h3 := External.Rissanen1976.kraft_of_decodable (fun i : Fin n ↦ c i)
      (fun i j h ↦ Fin.ext (hc h)) (fun L₁ L₂ h1 h2 ↦ hdec L₁ L₂
        (fun w hw ↦ Set.range_comp_subset_range _ c (h1 w hw))
        fun w hw ↦ Set.range_comp_subset_range _ c (h2 w hw))
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (2 : ℝ) ^ (-((c j).length : ℝ))] at h3
    have h4 : ∀ j ∈ range n, 1 / ((j : ℝ) + 1) ≤ 2 ^ C * (2 : ℝ) ^ (-((c j).length : ℝ)) := by
      intro j _
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h5 : 1 / ((j : ℝ) + 1) = (2 : ℝ) ^ (-logb 2 (j + 1)) := by
        rw [rpow_neg two_pos.le, rpow_logb two_pos (by norm_num) hj, one_div]
      rw [h5, ← rpow_add two_pos]
      exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [hle j])
    calc ∑ j ∈ range n, 1 / ((j : ℝ) + 1)
        ≤ ∑ j ∈ range n, 2 ^ C * (2 : ℝ) ^ (-((c j).length : ℝ)) := sum_le_sum h4
      _ ≤ 2 ^ C * 1 := by rw [← mul_sum]; gcongr
      _ = 2 ^ C := mul_one _
  exact summable_of_sum_range_le (fun j ↦ by positivity) h2

/-! ### The precision -/

/-- **The precision `±10⁻³/2`** (`rem:digits`). Every number rounded to three decimal digits has an
error of at most `10⁻³/2`. With two decimal digits, as printed, this precision is not attained. -/
theorem precision_three_digits :
    (∀ x : ℝ, |x - round (x * 10 ^ 3) / 10 ^ 3| ≤ 10⁻¹ ^ 3 / 2) ∧
      ∃ x : ℝ, ∀ k : ℤ, (10⁻¹ : ℝ) ^ 3 / 2 < |x - k / 10 ^ 2| := by
  refine ⟨fun x ↦ ?_, 5 / 10 ^ 3, fun k ↦ ?_⟩
  · have h := abs_sub_round (x * 10 ^ 3)
    have h1 : x - round (x * 10 ^ 3) / 10 ^ 3 = (x * 10 ^ 3 - round (x * 10 ^ 3)) / 10 ^ 3 := by
      field_simp
    rw [h1, abs_div, abs_of_pos (show (0 : ℝ) < 10 ^ 3 by positivity)]
    calc |x * 10 ^ 3 - round (x * 10 ^ 3)| / 10 ^ 3 ≤ (1 / 2) / 10 ^ 3 := by gcongr
      _ = 10⁻¹ ^ 3 / 2 := by norm_num
  · rcases le_or_gt k 0 with hk | hk
    · have h1 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      norm_num
      linarith
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      norm_num
      linarith

end Rissanen1978
