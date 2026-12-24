module

public import Rissanen1978.Section4.Criterion

/-! # Small coefficients

The paper writes a coefficient as `0` when it is smaller than its precision (4.9), and drops its
term from (4.10) (p. 471). For the autoregressive coefficients, `∑ e_t²` is a quadratic function of
each of them, and the effect on the length is explicit: the coefficient `0` lengthens the
description of the noise by more than it saves.

For one autoregressive coefficient, minimizing parameters as in (4.7) to (4.10) exist only when the
correlation of successive data is at least about `2 / √N`. When they exist, the criterion (4.10)
prefers the structure with the coefficient, whatever the data: the second term of (4.10) offsets the
growth of the third one with `N` when the coefficient is redundant. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology

variable {n N : ℕ} {x : ℕ → ℝ}

/-- The sum of squares as a function of one autoregressive coefficient. -/
theorem sumSq_add_smul_single (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin 0 → ℝ) (i : Fin n) (s : ℝ) :
    sumSq N x (c + s • Pi.single (.inl i) 1) = sumSq N x c +
      2 * s * ∑ t ∈ range N, residual c x t * lag x t i + s ^ 2 * ∑ t ∈ range N, lag x t i ^ 2 := by
  have h : ∀ t, residual (c + s • Pi.single (.inl i) 1) x t = residual c x t + s * lag x t i :=
    fun t ↦ by
      rw [residual_eq, residual_eq]
      simp [add_mul, sum_add_distrib, Pi.single_apply]
      ring
  simp only [sumSq, h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ ↦ by ring

theorem fderiv_sumSq_single (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin 0 → ℝ) (i : Fin n) :
    fderiv ℝ (sumSq N x) c (Pi.single (.inl i) 1) =
      2 * ∑ t ∈ range N, residual c x t * lag x t i := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c + s • Pi.single (Sum.inl i) (1 : ℝ))
      (Pi.single (Sum.inl i) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (Sum.inl i) (1 : ℝ))).const_add c
  have h2 : HasFDerivAt (sumSq N x) (fderiv ℝ (sumSq N x) c)
      (c + (0 : ℝ) • Pi.single (Sum.inl i) (1 : ℝ)) := by
    simpa using ((contDiff_sumSq (k := 1) N x).differentiable (by norm_num) c).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  refine h3.unique ?_
  have h4 : HasDerivAt (fun s : ℝ ↦ sumSq N x c +
      2 * s * ∑ t ∈ range N, residual c x t * lag x t i + s ^ 2 * ∑ t ∈ range N, lag x t i ^ 2)
      (2 * 1 * ∑ t ∈ range N, residual c x t * lag x t i +
        (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * ∑ t ∈ range N, lag x t i ^ 2) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _).const_add _).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)
  refine (h4.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact sumSq_add_smul_single N x c i s

theorem iteratedFDeriv_sumSq_single (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin 0 → ℝ) (i : Fin n) :
    iteratedFDeriv ℝ 2 (sumSq N x) c ![Pi.single (.inl i) 1, Pi.single (.inl i) 1] =
      2 * ∑ t ∈ range N, lag x t i ^ 2 := by
  refine (contDiff_sumSq (k := 2) N x).contDiffAt.iteratedFDeriv_two_eq_of_hasDerivAt
    (g := fun s ↦ fderiv ℝ (sumSq N x) (c + s • Pi.single (.inl i) 1) (Pi.single (.inl i) 1))
    (Eventually.of_forall fun s ↦ rfl) ?_
  have h : ∀ s : ℝ, fderiv ℝ (sumSq N x) (c + s • Pi.single (.inl i) 1) (Pi.single (.inl i) 1) =
      2 * ∑ t ∈ range N, residual c x t * lag x t i + s * (2 * ∑ t ∈ range N, lag x t i ^ 2) :=
    fun s ↦ by
      have h1 : ∀ t, residual (c + s • Pi.single (.inl i) 1) x t = residual c x t + s * lag x t i :=
        fun t ↦ by
          rw [residual_eq, residual_eq]
          simp [add_mul, sum_add_distrib, Pi.single_apply]
          ring
      rw [fderiv_sumSq_single]
      simp only [h1, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ ↦ by ring
  simp only [h]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const (2 * ∑ t ∈ range N, lag x t i ^ 2)).const_add
    (2 * ∑ t ∈ range N, residual c x t * lag x t i)).congr_deriv (one_mul _)

variable {ε : ℝ} {δ ξ : ParamIndex n 0 → ℝ}

/-- **Small coefficients** (`rem:ratio-lt-one`). Let `ξ` be minimizing parameters of a structure
`(n, 0)`, and let `ρ = |ξᵢ| / δ̂ᵢ` be the ratio of the coefficient `ξᵢ` and its precision (4.9).
Writing `ξᵢ` as `0`, with the other coefficients unchanged and the variance (4.5) recomputed,
multiplies `r̂` by `1 + (2 + 12 ρ²) / (N + 2) + 2 / (N + 2)²`, which lengthens the description of
the noise by `(N + 2) / 2` times its logarithm, about `1 + 6 ρ²`. This is always more than `1/2`,
and `1/2` is what the precision `δ̂ᵢ` adds to the right side of (4.8). So for `ρ ≤ 1`, when the
paper prescribes the coefficient `0`, the right side of (4.8) with the coefficient is the smaller
one. -/
theorem length_of_zero_coefficient (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) (i : Fin n) {ρ : ℝ}
    (hρ : ρ = |ξ (some (.inl i))| / optPrecision N x (fun i ↦ ξ (some i)) (some (.inl i))) :
    varHat N x (Function.update (fun i ↦ ξ (some i)) (.inl i) 0) =
        varHat N x (fun i ↦ ξ (some i)) * (1 + (2 + 12 * ρ ^ 2) / (N + 2) + 2 / (N + 2) ^ 2) ∧
      (N + 2) / 48 * (partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) (.inl i) (.inl i) *
        optPrecision N x (fun i ↦ ξ (some i)) (some (.inl i)) ^ 2) = 1 / 2 ∧
      1 / 2 < (N + 2) / 2 * (log (varHat N x (Function.update (fun i ↦ ξ (some i)) (.inl i) 0)) -
        log (varHat N x fun i ↦ ξ (some i))) ∧
      (ρ ≤ 1 → log ρ + 1 / 2 <
        (N + 2) / 2 * (log (varHat N x (Function.update (fun i ↦ ξ (some i)) (.inl i) 0)) -
          log (varHat N x fun i ↦ ξ (some i)))) := by
  classical
  obtain ⟨hr, hD⟩ := sumSq_of_isLocalMin hε hδ h0 hi hmin
  have hpos := partial₂_log_varHat_pos hε hδ h0 hi hmin (.inl i)
  set c : Fin n ⊕ Fin 0 → ℝ := fun i ↦ ξ (some i) with hc
  have hci : c (.inl i) ≠ 0 := hi _
  have hN : (0 : ℝ) < N + 2 := by positivity
  have hr0 : 0 < varHat N x c := hr ▸ h0
  have hS : sumSq N x c = (N + 2) * varHat N x c := sumSq_eq N x c
  have hS0 : sumSq N x c ≠ 0 := by rw [hS]; positivity
  have h1 : fderiv ℝ (sumSq N x) c (Pi.single (.inl i) 1) = -(2 * varHat N x c / c (.inl i)) := by
    rw [hD, hr]
    simp [Pi.single_apply, ite_div, hc]
    ring
  set A := ∑ t ∈ range N, lag x t i ^ 2 with hA
  set D := partial₂ (fun c ↦ log (varHat N x c)) c (.inl i) (.inl i) with hDdef
  have h2 : D = 2 * A / sumSq N x c - (2 * varHat N x c / c (.inl i)) ^ 2 / sumSq N x c ^ 2 := by
    have he : (fun c ↦ log (varHat N x c)) =ᶠ[𝓝 c] fun c ↦ log (sumSq N x c) + -log (N + 2) := by
      filter_upwards [(contDiff_sumSq N x (k := 0)).continuous.continuousAt.eventually_ne hS0]
        with c hc
      rw [varHat_eq, log_div hc (by positivity), sub_eq_add_neg]
    rw [hDdef, partial₂, (Filter.EventuallyEq.iteratedFDeriv ℝ he 2).eq_of_nhds,
      iteratedFDeriv_two_apply, show fderiv ℝ (fun c ↦ log (sumSq N x c) + -log (N + 2)) =
        fderiv ℝ fun c ↦ log (sumSq N x c) from funext fun c ↦ fderiv_add_const _,
      ← iteratedFDeriv_two_apply, iteratedFDeriv_two_log (contDiff_sumSq N x) hS0,
      iteratedFDeriv_sumSq_single, h1]
    ring
  have hδ2 : optPrecision N x c (some (.inl i)) ^ 2 = 24 / ((N + 2) * D) := by
    rw [optPrecision, sq_sqrt (by positivity)]
  have hρ2 : 12 * ρ ^ 2 = c (.inl i) ^ 2 * (N + 2) * D / 2 := by
    rw [hρ, div_pow, sq_abs, hδ2]
    field_simp
    ring
  have hup : Function.update c (.inl i) 0 = c + (-c (.inl i)) • Pi.single (.inl i) 1 := by
    ext j
    by_cases hj : j = .inl i
    · subst hj; simp
    · simp [hj]
  have h3 : varHat N x (Function.update c (.inl i) 0) =
      varHat N x c * (1 + (2 + 12 * ρ ^ 2) / (N + 2) + 2 / (N + 2) ^ 2) := by
    have h4 := fderiv_sumSq_single N x c i
    rw [h1] at h4
    have h5 : ∑ t ∈ range N, residual c x t * lag x t i = -(varHat N x c / c (.inl i)) := by
      linear_combination (-1 / 2 : ℝ) * h4
    rw [varHat_eq, hup, sumSq_add_smul_single, h5, ← hA, hρ2, h2, hS]
    field_simp
    ring
  have h4 : 1 / 2 < (N + 2) / 2 * (log (varHat N x (Function.update c (.inl i) 0)) -
      log (varHat N x c)) := by
    have hy : 0 < 2 / ((N : ℝ) + 2) := by positivity
    have hy1 : 1 + 2 / ((N : ℝ) + 2) < 1 + (2 + 12 * ρ ^ 2) / (N + 2) + 2 / (N + 2) ^ 2 := by
      have h5 : 2 / ((N : ℝ) + 2) ≤ (2 + 12 * ρ ^ 2) / (N + 2) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ρ]) hN.le
      have h6 : 0 < 2 / ((N : ℝ) + 2) ^ 2 := by positivity
      linarith
    rw [h3, log_mul hr0.ne' (by positivity), add_sub_cancel_left]
    have h5 := log_lt_log (by positivity) hy1
    have h6 := one_sub_inv_le_log_of_pos (show 0 < 1 + 2 / ((N : ℝ) + 2) by positivity)
    have h7 : 1 - (1 + 2 / ((N : ℝ) + 2))⁻¹ = 2 / (N + 4) := by field_simp; ring
    rw [h7] at h6
    have h8 : 1 / 2 ≤ ((N : ℝ) + 2) / 2 * (2 / (N + 4)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact h8.trans_lt (mul_lt_mul_of_pos_left (h6.trans_lt h5) (by positivity))
  refine ⟨h3, ?_, h4, fun h5 ↦ ?_⟩
  · rw [hδ2]
    field_simp
    norm_num
  · have h6 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (abs_nonneg _) (sqrt_nonneg _)
    linarith [log_nonpos h6 h5]

/-- **Existence of the minimizing parameters** (`eq:4.6`). For one autoregressive coefficient, the
length has a local minimizer with a nonzero coefficient only if the correlation of successive data,
`∑ x_t x_{t-1} / √(∑ x_t² ∑ x_{t-1}²)`, has at least the absolute value `2 √(N + 3) / (N + 4)`,
about `2 / √N`. So for data without a correlation, for which the coefficient is redundant, (4.7) to
(4.10) usually have nothing to apply to. -/
theorem correlation_of_isLocalMin {δ ξ : ParamIndex 1 0 → ℝ} (hε : 0 < ε) (hδ : ∀ i, 0 < δ i)
    (h0 : 0 < ξ none) (hi : ξ (some (.inl 0)) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) :
    4 * (N + 3) * ((∑ t ∈ range N, x t ^ 2) * ∑ t ∈ range N, lag x t 0 ^ 2) ≤
      (N + 4) ^ 2 * (∑ t ∈ range N, x t * lag x t 0) ^ 2 := by
  have hi' : ∀ i, ξ (some i) ≠ 0 := fun i ↦ by
    match i with
    | .inl 0 => exact hi
  obtain ⟨hr, hD⟩ := sumSq_of_isLocalMin hε hδ h0 hi' hmin
  set c : Fin 1 ⊕ Fin 0 → ℝ := fun i ↦ ξ (some i) with hc
  set a := c (.inl 0) with ha
  have ha0 : a ≠ 0 := hi
  have h1 : c = 0 + a • Pi.single (.inl 0) 1 := by
    ext j
    match j with
    | .inl 0 => simp [ha]
  have h2 : ∀ t, residual (0 : Fin 1 ⊕ Fin 0 → ℝ) x t = x t := fun t ↦ by
    rw [residual_eq]; simp
  have h3 : sumSq N x c = ∑ t ∈ range N, x t ^ 2 + 2 * a * ∑ t ∈ range N, x t * lag x t 0 +
      a ^ 2 * ∑ t ∈ range N, lag x t 0 ^ 2 := by
    rw [h1, sumSq_add_smul_single]
    simp only [sumSq, h2, Fin.val_zero]
  have h4 : ∑ t ∈ range N, residual c x t * lag x t 0 =
      ∑ t ∈ range N, x t * lag x t 0 + a * ∑ t ∈ range N, lag x t 0 ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [residual_eq]
    simp [← ha]
    ring
  have h5 := (fderiv_sumSq_single N x c 0).symm.trans (hD (Pi.single (.inl 0) 1))
  have h6 : (∑ i, (Pi.single (.inl 0) 1 : Fin 1 ⊕ Fin 0 → ℝ) i / ξ (some i)) = 1 / a := by
    simp [ha, hc]
  rw [h6, Fin.val_zero, h4, hr, varHat_eq, h3] at h5
  set S := ∑ t ∈ range N, x t ^ 2
  set B := ∑ t ∈ range N, x t * lag x t 0
  set A := ∑ t ∈ range N, lag x t 0 ^ 2
  have hN : (0 : ℝ) < N + 2 := by positivity
  have h7 : (N + 3) * A * a ^ 2 + (N + 4) * B * a + S = 0 := by
    field_simp at h5
    linear_combination h5
  have h8 : (2 * (N + 3) * A * a + (N + 4) * B) ^ 2 =
      (N + 4) ^ 2 * B ^ 2 - 4 * (N + 3) * (S * A) := by
    linear_combination 4 * (N + 3) * A * h7
  linarith [sq_nonneg (2 * (N + 3) * A * a + (N + 4) * B)]

/-! ### Redundant coefficients -/

/-- For `N ≥ 10`, `96 ρ² < (1 + (2 + 12 ρ²) / (N + 2)) ^ N`, in logarithms. -/
theorem log_ratio_lt {N : ℕ} (hN : 10 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    log 24 + 2 * log ρ + 2 * log 2 < N * log (1 + (2 + 12 * ρ ^ 2) / (N + 2)) := by
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set s := 2 + 12 * ρ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  -- the right side increases with `N`
  have h1 : 10 * log (1 + s / 12) ≤ N * log (1 + s / (N + 2)) := by
    have h2 := rpow_one_add_le_one_add_mul_self (s := s / 12)
        (by linarith [div_pos hs0 (by norm_num : (0 : ℝ) < 12)])
      (p := 10 / N) (by positivity) ((div_le_one hN0).2 hN')
    have h3 : 1 + 10 / N * (s / 12) ≤ 1 + s / (N + 2) := by
      have h4 : 10 / (N : ℝ) * (s / 12) = s * (10 / (12 * N)) := by field_simp
      have h5 : 10 / (12 * (N : ℝ)) ≤ 1 / (N + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [h4, div_eq_mul_one_div s]
      linarith [mul_le_mul_of_nonneg_left h5 hs0.le]
    have h6 := log_le_log (by positivity) (h2.trans h3)
    rw [log_rpow (by positivity)] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hN0.le
    have h8 : (N : ℝ) * (10 / N * log (1 + s / 12)) = 10 * log (1 + s / 12) := by field_simp
    linarith
  -- the inequality for `N = 10`
  have h2 : 96 * ρ ^ 2 < (1 + s / 12) ^ 10 := by
    have h3 := one_add_mul_le_pow (a := 7 / 9 * (1 + s / 12) - 1)
      (by linarith [div_pos hs0 (by norm_num : (0 : ℝ) < 12)]) 10
    have h4 : (1 + (7 / 9 * (1 + s / 12) - 1)) ^ 10 = (7 / 9) ^ 10 * (1 + s / 12) ^ 10 := by
      rw [← mul_pow]; ring
    rw [h4] at h3
    push_cast at h3
    norm_num at h3
    nlinarith [sq_nonneg ρ]
  have h3 : log 24 + 2 * log ρ + 2 * log 2 = log (96 * ρ ^ 2) := by
    rw [show (96 : ℝ) * ρ ^ 2 = 24 * ρ ^ 2 * 2 ^ 2 by ring, log_mul (by positivity) (by norm_num),
      log_mul (by norm_num) (by positivity), log_pow, log_pow]
    push_cast
    ring
  rw [h3]
  refine lt_of_lt_of_le ?_ h1
  have h4 := log_lt_log (by positivity) h2
  rwa [log_pow] at h4

/-- **The penalty for a coefficient** (`rem:akaike`). Let `ξ` be minimizing parameters of a
structure `(n, 0)`, with the ratios `ρᵢ = |ξᵢ| / δ̂ᵢ`. The coefficient `ξᵢ` adds
`ln (ξᵢ² ∂² ln r̂/∂ξᵢ²) + ln (N + 2) = ln (24 ρᵢ²)` to the second and third terms of (4.10). Unlike
the third term alone, this does not grow with `N` when the coefficient is redundant, so that `ρᵢ`
stays bounded. For `N ≥ 10` it is always less than what the coefficient saves in the first term,
`N ln r̂`, even after adding `2 ln 2`, the most that one more coefficient adds to the last term. -/
theorem penalty_lt_gain (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) (hN : 10 ≤ N)
    (i : Fin n) :
    log (ξ (some (.inl i)) ^ 2 *
        partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) (.inl i) (.inl i)) +
        log (N + 2) +
          2 * log 2 <
      N * log (varHat N x (Function.update (fun i ↦ ξ (some i)) (.inl i) 0)) -
        N * log (varHat N x fun i ↦ ξ (some i)) := by
  have hpos := partial₂_log_varHat_pos hε hδ h0 hi hmin (.inl i)
  have hr := (sumSq_of_isLocalMin hε hδ h0 hi hmin).1
  have hr0 : 0 < varHat N x fun i ↦ ξ (some i) := hr ▸ h0
  have ha := hi (.inl i)
  set D := partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) (.inl i) (.inl i) with hD
  set ρ := |ξ (some (.inl i))| / optPrecision N x (fun i ↦ ξ (some i)) (some (.inl i)) with hρ
  have hρ0 : 0 < ρ := div_pos (abs_pos.2 ha) (sqrt_pos.2 (by positivity))
  have h1 : ξ (some (.inl i)) ^ 2 * D * (N + 2) = 24 * ρ ^ 2 := by
    have h2 : optPrecision N x (fun i ↦ ξ (some i)) (some (.inl i)) ^ 2 = 24 / ((N + 2) * D) := by
      rw [optPrecision, ← hD, sq_sqrt (by positivity)]
    rw [hρ, div_pow, sq_abs, h2]
    field_simp
  have h2 : log (ξ (some (.inl i)) ^ 2 * D) + log (N + 2) = log 24 + 2 * log ρ := by
    rw [← log_mul (by positivity) (by positivity), h1, log_mul (by norm_num) (by positivity),
      log_pow]
    push_cast
    ring
  rw [h2, (length_of_zero_coefficient hε hδ h0 hi hmin i hρ).1, log_mul hr0.ne' (by positivity),
    mul_add, add_sub_cancel_left]
  refine (log_ratio_lt hN hρ0).trans_le (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_)
    (Nat.cast_nonneg N))
  have : 0 ≤ 2 / ((N : ℝ) + 2) ^ 2 := by positivity
  linarith

/-- **The criterion never rejects a coefficient** (`rem:akaike`). For at least ten observations,
whenever minimizing parameters of the structure `(1, 0)` exist, the criterion (4.10) is smaller for
`(1, 0)` than for `(0, 0)`, whatever the data. For white noise such parameters exist with a
probability that tends to that of `|Z| ≥ 2` for a normal variable `Z`, about 4.6 percent, by
`correlation_of_isLocalMin` and the central limit theorem (which is not used here). So the
probability of too large a structure does not tend to zero. -/
theorem criterionU_lt_of_isLocalMin {δ ξ : ParamIndex 1 0 → ℝ} (hε : 0 < ε) (hδ : ∀ i, 0 < δ i)
    (h0 : 0 < ξ none) (hi : ξ (some (.inl 0)) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ)
    (hN : 10 ≤ N) :
    criterionU N x (fun i ↦ ξ (some i)) < criterionU N x (0 : Fin 0 ⊕ Fin 0 → ℝ) := by
  have hi' : ∀ i, ξ (some i) ≠ 0 := fun i ↦ by
    match i with
    | .inl 0 => exact hi
  have h1 := penalty_lt_gain hε hδ h0 hi' hmin hN 0
  have h2 : varHat N x (Function.update (fun i ↦ ξ (some i)) (.inl 0) 0) =
      varHat N x (0 : Fin 0 ⊕ Fin 0 → ℝ) := by
    have h3 : Function.update (fun i ↦ ξ (some i)) (.inl 0) 0 = (0 : Fin 1 ⊕ Fin 0 → ℝ) := by
      ext j
      match j with
      | .inl 0 => simp
    rw [h3, varHat_eq, varHat_eq]
    simp [sumSq, residual_eq]
  rw [h2] at h1
  simp only [criterionU, Fintype.sum_sum_type, univ_unique, sum_singleton, univ_eq_empty, sum_empty,
    Fin.default_eq_zero, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, one_mul, mul_one, log_one,
    mul_zero]
  have h4 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h4]
  linarith

end Rissanen1978
