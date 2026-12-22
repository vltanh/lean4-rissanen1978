module

public import Rissanen1978.Section4.Criterion

/-! # The criterion beside those of Akaike and Schwarz

What the paper says about its criterion (4.10): its first term is that of the maximum likelihood and
least squares criteria, its other terms penalize parameters more than Akaike's criterion (1.1) does,
its last term is negligible, and its first and third terms are, up to a vanishing difference, the
criterion of Schwarz. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology ProbabilityTheory
open scoped NNReal

variable {n m : ℕ}

/-! ### Likelihood, least squares and prediction error -/

/-- **Likelihood and least squares** (`rem:least-squares`). For a given variance, a model has a
smaller length (4.3), that is, a larger likelihood, exactly when its sum of squares `∑ e_t²` is
smaller: the maximum likelihood, least squares and prediction error criteria are equivalent
(Sections 1 and 3 of the paper). -/
theorem neg_logLikelihood_le_iff (N : ℕ) (e e' : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0}
    (hr : r ≠ 0) :
    ∑ t ∈ range N, -log (ε * gaussianPDFReal 0 r (e t)) ≤
        ∑ t ∈ range N, -log (ε * gaussianPDFReal 0 r (e' t)) ↔
      ∑ t ∈ range N, e t ^ 2 ≤ ∑ t ∈ range N, e' t ^ 2 := by
  have hr' : (0 : ℝ) < r := by positivity
  rw [equation4_3 N e hε hr, equation4_3 N e' hε hr, ← sum_div, ← sum_div]
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (by norm_num), div_le_div_iff_of_pos_right hr']

/-- **Equation (1.1)** (`eq:1.1`), the first term. With the variance `r = (∑ e_t²) / N` that
maximizes the likelihood of `N` Gaussian numbers, `-2 ln` of the likelihood is `N ln r` plus the
constant `N (1 + ln 2π)`, and every other variance gives a larger value. So `N ln r` is the
minimized log-likelihood function with opposite sign, times two, within a constant; the print does
not mention the factor two. -/
theorem equation1_1 {N : ℕ} (e : ℕ → ℝ) (hS : 0 < ∑ t ∈ range N, e t ^ 2) {r : ℝ≥0}
    (hr : (r : ℝ) = (∑ t ∈ range N, e t ^ 2) / N) :
    2 * ∑ t ∈ range N, -log (gaussianPDFReal 0 r (e t)) = N * log r + N * (1 + log (2 * π)) ∧
      ∀ r' : ℝ≥0, r' ≠ 0 → r' ≠ r → 2 * ∑ t ∈ range N, -log (gaussianPDFReal 0 r (e t)) <
        2 * ∑ t ∈ range N, -log (gaussianPDFReal 0 r' (e t)) := by
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hS
    · exact_mod_cast h
  have hr0 : (0 : ℝ) < r := by rw [hr]; positivity
  have key : ∀ r' : ℝ≥0, r' ≠ 0 → 2 * ∑ t ∈ range N, -log (gaussianPDFReal 0 r' (e t)) =
      N * log r' + N * log (2 * π) + (∑ t ∈ range N, e t ^ 2) / r' := fun r' h ↦ by
    have h1 := equation4_3 N e one_pos h
    have h' : (0 : ℝ) < r' := by positivity
    simp only [one_mul, one_pow, div_one] at h1
    rw [h1, ← sum_div, log_mul (by positivity) h'.ne']
    ring
  have h0 : r ≠ 0 := by exact_mod_cast hr0.ne'
  have hSr : ∑ t ∈ range N, e t ^ 2 = N * r := by rw [hr]; field_simp
  refine ⟨?_, fun r' h hne ↦ ?_⟩
  · rw [key r h0, hSr]
    field_simp
    ring
  · rw [key r h0, key r' h, hSr]
    have h' : (0 : ℝ) < r' := by positivity
    have h2 : (r : ℝ) / r' ≠ 1 := fun h3 ↦ hne (by
      have := (div_eq_one_iff_eq h'.ne').1 h3
      exact_mod_cast this.symm)
    have h3 := log_lt_sub_one_of_pos (div_pos hr0 h') h2
    rw [log_div hr0.ne' h'.ne'] at h3
    have h4 := mul_lt_mul_of_pos_left h3 hN
    have h5 : N * (r : ℝ) / r = N := by field_simp
    have h6 : N * (r : ℝ) / r' = N * (r / r') := by ring
    rw [h5, h6]
    linarith

/-! ### The penalty terms -/

/-- The criterion (4.10) in terms of the ratios `|ξᵢ| / δ̂ᵢ`: each coefficient adds
`ln 24 + 2 ln (|ξᵢ| / δ̂ᵢ)`. -/
theorem criterionU_eq_ratio (N : ℕ) (x : ℕ → ℝ) {c : Fin n ⊕ Fin m → ℝ} (hi : ∀ i, c i ≠ 0)
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) c i i) :
    criterionU N x c = N * log (varHat N x c) +
      ∑ i, (log 24 + 2 * log (|c i| / optPrecision N x c (some i))) + log (N + 2) +
        2 * log ((n + 1) * (m + 1)) := by
  have h : ∀ i, log 24 + 2 * log (|c i| / optPrecision N x c (some i)) =
      log (c i ^ 2 * partial₂ (fun c ↦ log (varHat N x c)) c i i) + log (N + 2) := fun i ↦ by
    have h1 := hc i
    have h2 := hi i
    simp only [optPrecision]
    rw [log_div (by positivity) (by positivity), log_sqrt (by positivity),
      log_div (by norm_num) (by positivity), log_mul (by positivity) h1.ne',
      log_mul (by positivity) h1.ne', log_abs, log_pow]
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, criterionU]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring

/-- `ln 24` is more than `3`. -/
theorem three_lt_log_24 : 3 < log 24 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have h : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
  rw [h]
  have := exp_one_lt_d9
  calc exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < 24 := by norm_num

/-- When every coefficient is at least as large as its precision, which the paper requires of the
coefficients that it keeps, the criterion (4.10), as printed, penalizes them more than Akaike's
criterion (1.1): each adds at least `ln 24 > 3`, against `2`. With the term that the print omits
this changes: `criterionU_corrected_eq_ratio`. -/
theorem akaike_lt_criterionU (N : ℕ) (x : ℕ → ℝ) {c : Fin n ⊕ Fin m → ℝ} (hi : ∀ i, c i ≠ 0)
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) c i i)
    (hratio : ∀ i, 1 ≤ |c i| / optPrecision N x c (some i)) :
    N * log (varHat N x c) + 3 * (n + m) + log (N + 2) ≤ criterionU N x c := by
  rw [criterionU_eq_ratio N x hi hc]
  have h1 : ∑ _i : Fin n ⊕ Fin m, (3 : ℝ) ≤
      ∑ i, (log 24 + 2 * log (|c i| / optPrecision N x c (some i))) :=
    sum_le_sum fun i _ ↦ by linarith [log_nonneg (hratio i), three_lt_log_24]
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h1
  have h2 : 0 ≤ log (((n : ℝ) + 1) * (m + 1)) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (by simp) (by simp))
  linarith

/-- The third term of (4.10), as printed, alone exceeds the term `2 k` of Akaike's criterion (1.1),
with `k = n + m + 1` parameters, as soon as `N ≥ 6`, and exceeds any multiple of it for large
samples. With the term `-k (ln 24 - 1)` that the print omits, it does so from `N = 64` on
(`akaike_penalty_lt_corrected`). For a redundant coefficient the second term of (4.10) offsets this
growth (`penalty_lt_gain`). -/
theorem akaike_penalty_lt (n m : ℕ) :
    (∀ N : ℕ, 6 ≤ N → 2 * ((n : ℝ) + m + 1) < (n + m + 1) * log (N + 2)) ∧
      Tendsto (fun N : ℕ ↦ ((n : ℝ) + m + 1) * log (N + 2) / (2 * (n + m + 1))) atTop atTop := by
  constructor
  · intro N hN
    rw [mul_comm]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [lt_log_iff_exp_lt (by positivity)]
    have h : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
    have h6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
    rw [h]
    have := exp_one_lt_d9
    calc exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
      _ < 6 + 2 := by norm_num
      _ ≤ N + 2 := by linarith
  · have h : ∀ N : ℕ, ((n : ℝ) + m + 1) * log (N + 2) / (2 * (n + m + 1)) = log (N + 2) / 2 :=
      fun N ↦ by field_simp
    simp_rw [h]
    exact (tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)

/-- The last term of (4.10) is unimportant: it is negligible beside the third term as `N → ∞`. -/
theorem last_term_negligible (n m : ℕ) :
    Tendsto (fun N : ℕ ↦ 2 * log (((n : ℝ) + 1) * (m + 1)) / ((n + m + 1) * log (N + 2))) atTop
      (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  exact (tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity)

/-- The first and third terms of (4.10) virtually coincide with the criterion of Schwarz,
`N ln r̂ + k ln N` with `k = n + m + 1` parameters: they differ by `k ln (1 + 2 / N)`, which tends
to `0`. When Schwarz's criterion has the variance `(∑ e_t²) / N` in place of
`r̂ = (∑ e_t²) / (N + 2)`, its first term is larger by `N ln (1 + 2 / N)`, which tends to `2` and
does not depend on the model. -/
theorem schwarz_difference (n m : ℕ) :
    (∀ (N : ℕ) (r : ℝ), 0 < N → (N * log r + ((n : ℝ) + m + 1) * log (N + 2)) -
        (N * log r + (n + m + 1) * log N) = (n + m + 1) * log (1 + 2 / N)) ∧
      Tendsto (fun N : ℕ ↦ ((n : ℝ) + m + 1) * log (1 + 2 / N)) atTop (𝓝 0) ∧
      (∀ (N : ℕ) (S : ℝ), 0 < N → 0 < S →
        N * log (S / N) - N * log (1 / (N + 2) * S) = N * log (1 + 2 / N)) ∧
      Tendsto (fun N : ℕ ↦ N * log (1 + 2 / (N : ℝ))) atTop (𝓝 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N r hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h : (1 : ℝ) + 2 / N = (N + 2) / N := by field_simp
    rw [h, log_div (by positivity) hN'.ne']
    ring
  · have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 2 / N) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
    have h2 := ((continuousAt_log one_ne_zero).tendsto.comp h1).const_mul ((n : ℝ) + m + 1)
    simpa using h2
  · intro N S hN hS
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h : (1 : ℝ) + 2 / N = (S / N) / (1 / (N + 2) * S) := by field_simp
    have h1 : log (1 + 2 / N) = log (S / N) - log (1 / (N + 2) * S) := by
      rw [h]
      exact log_div (by positivity) (by positivity)
    rw [h1]
    ring
  · exact (tendsto_mul_log_one_add_div_atTop 2).comp tendsto_natCast_atTop_atTop

/-- The first term of (4.10) dominates the others (`rem:dominant`): when the products
`ξᵢ² ∂² ln r̂/∂ξᵢ²` at the parameters used for `N` observations grow or decrease more slowly than
exponentially in `N`, the other terms divided by `N` tend to `0`. -/
theorem first_term_dominates (x : ℕ → ℝ) {c : ℕ → Fin n ⊕ Fin m → ℝ}
    (hc : Tendsto (fun N : ℕ ↦
      (∑ i, log (c N i ^ 2 * partial₂ (fun c ↦ log (varHat N x c)) (c N) i i)) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (criterionU N x (c N) - N * log (varHat N x (c N))) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ log ((N : ℝ) + 2) / N) atTop (𝓝 0) := by
    have h2 := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).mul
        ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp_apply, id]
    field_simp
  have h3 := (hc.add (h1.const_mul ((n : ℝ) + m + 1))).add
    (tendsto_const_div_atTop_nhds_zero_nat (2 * log (((n : ℝ) + 1) * (m + 1))))
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun N ↦ ?_
  rw [criterionU]
  ring

/-- With the term `-k (ln 24 - 1)` that (4.10) omits, the penalty `k ln (N + 2)` exceeds the term
`2 k` of Akaike's criterion (1.1) exactly when `N ≥ 64`. -/
theorem akaike_penalty_lt_corrected (n m N : ℕ) :
    2 * ((n : ℝ) + m + 1) < (n + m + 1) * log (N + 2) - (n + m + 1) * (log 24 - 1) ↔ 64 ≤ N := by
  have hk : (0 : ℝ) < n + m + 1 := by positivity
  have h1 : 2 * ((n : ℝ) + m + 1) < (n + m + 1) * log (N + 2) - (n + m + 1) * (log 24 - 1) ↔
      log (24 * exp 1) < log (N + 2) := by
    rw [log_mul (by norm_num) (exp_pos 1).ne', log_exp, ← mul_sub, mul_comm 2,
      mul_lt_mul_iff_right₀ hk]
    constructor <;> intro h <;> linarith
  rw [h1, log_lt_log_iff (by positivity) (by positivity)]
  have h2 := exp_one_gt_d9
  have h3 := exp_one_lt_d9
  constructor
  · intro h
    by_contra h4
    have h5 : (N : ℝ) ≤ 63 := by exact_mod_cast (by omega : N ≤ 63)
    linarith
  · intro h
    have h5 : (64 : ℝ) ≤ N := by exact_mod_cast h
    linarith

/-- The criterion with the term `-(n + m + 1) (ln 24 - 1)` that (4.10) omits, in terms of the ratios
`|ξᵢ| / δ̂ᵢ`: each coefficient adds `1 + 2 ln (|ξᵢ| / δ̂ᵢ)`. For ratios between `1` and `√e` this is
less than the `2` of Akaike's criterion (1.1), so that the comparison `akaike_lt_criterionU` depends
on the omission. -/
theorem criterionU_corrected_eq_ratio (N : ℕ) (x : ℕ → ℝ) {c : Fin n ⊕ Fin m → ℝ}
    (hi : ∀ i, c i ≠ 0) (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) c i i) :
    criterionU N x c - (n + m + 1) * (log 24 - 1) = N * log (varHat N x c) +
        ∑ i, (1 + 2 * log (|c i| / optPrecision N x c (some i))) + (log (N + 2) - (log 24 - 1)) +
          2 * log ((n + 1) * (m + 1)) ∧
      ∀ i, |c i| / optPrecision N x c (some i) < √(exp 1) →
        1 + 2 * log (|c i| / optPrecision N x c (some i)) < 2 := by
  constructor
  · have hcard : ((Fintype.card (Fin n ⊕ Fin m) : ℕ) : ℝ) = n + m := by simp
    rw [criterionU_eq_ratio N x hi hc]
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    ring
  · intro i h
    have h0 : 0 < |c i| / optPrecision N x c (some i) :=
      div_pos (abs_pos.2 (hi i)) (sqrt_pos.2 (by have := hc i; positivity))
    have h1 := log_lt_log h0 h
    rw [log_sqrt (exp_pos 1).le, log_exp] at h1
    linarith

end Rissanen1978
