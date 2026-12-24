module

public import Rissanen1978.Section4.LengthCalculus

/-! # The length (4.4), its minimum over the variance, and its second derivatives

Equations (4.3) to (4.6), and the second derivatives of the length at the minimizing parameters. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology ProbabilityTheory
open scoped NNReal

variable {n m : ℕ}

/-- **Equation (4.3)** (`eq:4.3`). With the Gaussian density `h_r` of mean `0` and variance `r`, and
numbers written with precision `ε`, codewords of length `-ln (ε h_r(e_t))` describe `e₁, …, e_N`
with `N / 2 * ln (2π r / ε²) + 1 / 2 * ∑ e_t² / r` nats. -/
theorem equation4_3 (N : ℕ) (e : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0} (hr : r ≠ 0) :
    ∑ t ∈ range N, -log (ε * gaussianPDFReal 0 r (e t)) =
      N / 2 * log (2 * π * (r / ε ^ 2)) + 1 / 2 * ∑ t ∈ range N, e t ^ 2 / r := by
  have hr' : (0 : ℝ) < r := by positivity
  have h : ∀ t, -log (ε * gaussianPDFReal 0 r (e t)) =
      1 / 2 * log (2 * π * (r / ε ^ 2)) + 1 / 2 * (e t ^ 2 / r) := fun t ↦ by
    rw [gaussianPDFReal, log_mul hε.ne' (by positivity), log_mul (by positivity) (exp_ne_zero _),
      log_inv, log_sqrt (by positivity), log_exp,
      show 2 * π * ((r : ℝ) / ε ^ 2) = 2 * π * r / ε ^ 2 by ring, log_div (by positivity)
      (by positivity), log_pow]
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
  ring

/-- The precision `ε` adds a constant to the length: it changes no comparison between models. -/
theorem totalLength_sub_totalLength_precision (N : ℕ) (x : ℕ → ℝ) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') (δ : ParamIndex n m → ℝ) {ξ : ParamIndex n m → ℝ} (h0 : 0 < ξ none) :
    totalLength N x ε δ ξ - totalLength N x ε' δ ξ = N * log (ε' / ε) := by
  unfold totalLength
  rw [← mul_div_assoc, ← mul_div_assoc, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div hε'.ne' hε.ne', log_pow, log_pow]
  push_cast
  ring

/-- The part of the length (4.4) that does not depend on `ξ`. -/
noncomputable def lengthConst (N : ℕ) (ε : ℝ) (δ : ParamIndex n m → ℝ) : ℝ :=
  N / 2 * log (2 * π / ε ^ 2) - ∑ i, log (δ i) + log ((n + 1) * (m + 1))

theorem totalLength_eq_lengthForm (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ ξ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    totalLength N x ε δ ξ = lengthForm (N + 2) (lengthConst N ε δ) (sumSq N x) ξ := by
  have h1 : ∑ i, log (|ξ i| / δ i) = log (ξ none) + ∑ i, log (ξ (some i)) - ∑ i, log (δ i) := by
    rw [← Fintype.sum_option (fun i ↦ log (ξ i)), ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have : ξ i ≠ 0 := by
      cases i with
      | none => exact h0.ne'
      | some i => exact hi i
    rw [log_div (abs_ne_zero.2 this) (hδ i).ne', log_abs]
  have h2 : log (2 * π * (ξ none / ε ^ 2)) = log (2 * π / ε ^ 2) + log (ξ none) := by
    rw [← log_mul (by positivity) h0.ne']
    congr 1
    ring
  rw [totalLength, h1, h2, lengthForm, lengthConst, sumSq, ← sum_div]
  field_simp
  ring

theorem eventually_totalLength_eq (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ ξ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    totalLength N x ε δ =ᶠ[𝓝 ξ] lengthForm (N + 2) (lengthConst N ε δ) (sumSq N x) := by
  have h1 : ∀ᶠ ζ in 𝓝 ξ, 0 < ζ none :=
    (continuous_apply none).continuousAt.eventually (lt_mem_nhds h0)
  have h2 : ∀ᶠ ζ in 𝓝 ξ, ∀ i, ζ (some i) ≠ 0 :=
    eventually_all.2 fun i ↦ (continuous_apply (some i)).continuousAt.eventually_ne (hi i)
  filter_upwards [h1, h2] with ζ hζ0 hζi
  exact totalLength_eq_lengthForm N x hε hδ hζ0 hζi

/-- The length is smooth where the variance is positive and no coefficient vanishes. -/
theorem contDiffAt_totalLength (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ ξ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0)
    {k : ℕ∞} : ContDiffAt ℝ k (totalLength N x ε δ) ξ :=
  (contDiffAt_lengthForm (contDiff_sumSq N x) h0.ne' hi).congr_of_eventuallyEq
    (eventually_totalLength_eq N x hε hδ h0 hi)

/-! ### The best variance -/

/-- The length (4.4) as a function of the variance `r`, the coefficients being fixed. -/
theorem totalLength_update (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (ξ : ParamIndex n m → ℝ) {r : ℝ} (hr : 0 < r) :
    totalLength N x ε δ (Function.update ξ none r) =
      (N + 2) / 2 * log r + sumSq N x (fun i ↦ ξ (some i)) / (2 * r) +
        (N / 2 * log (2 * π / ε ^ 2) - log (δ none) + ∑ i, log (|ξ (some i)| / δ (some i)) +
          log ((n + 1) * (m + 1))) := by
  have h2 : log (2 * π * (r / ε ^ 2)) = log (2 * π / ε ^ 2) + log r := by
    rw [← log_mul (by positivity) hr.ne']
    congr 1
    ring
  rw [totalLength, Fintype.sum_option]
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
  rw [h2, abs_of_pos hr, log_div hr.ne' (hδ none).ne', sumSq, ← sum_div]
  field_simp
  ring

/-- **Equation (4.5)** (`eq:4.5`). For given coefficients, the derivative of the length (4.4) in the
variance `r` is `N / (2 r) + 1 / r - (∑ e_t²) / (2 r²)`; it vanishes at `r̂ = (∑ e_t²) / (N + 2)`
and at no other `r > 0`, and `r̂` is the only minimizer. -/
theorem equation4_5 (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (ξ : ParamIndex n m → ℝ)
    (hS : 0 < ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r ↦ totalLength N x ε δ (Function.update ξ none r))
      (N / (2 * r) + 1 / r - 1 / (2 * r ^ 2) * ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2)
      r ∧
    (N / (2 * r) + 1 / r -
        1 / (2 * r ^ 2) * ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2 = 0 ↔
      r = varHat N x fun i ↦ ξ (some i)) ∧
    (r ≠ varHat N x (fun i ↦ ξ (some i)) →
      totalLength N x ε δ (Function.update ξ none (varHat N x fun i ↦ ξ (some i))) <
        totalLength N x ε δ (Function.update ξ none r)) := by
  change 0 < sumSq N x (fun i ↦ ξ (some i)) at hS
  change HasDerivAt _ (N / (2 * r) + 1 / r - 1 / (2 * r ^ 2) * sumSq N x (fun i ↦ ξ (some i))) r ∧
    (N / (2 * r) + 1 / r - 1 / (2 * r ^ 2) * sumSq N x (fun i ↦ ξ (some i)) = 0 ↔ _) ∧ _
  set s := sumSq N x (fun i ↦ ξ (some i)) with hs
  have hv : varHat N x (fun i ↦ ξ (some i)) = s / (N + 2) := varHat_eq N x _
  have hv0 : 0 < s / ((N : ℝ) + 2) := by positivity
  rw [hv]
  refine ⟨?_, ?_, fun hne ↦ ?_⟩
  · have h1 : HasDerivAt (fun r : ℝ ↦ (N + 2) / 2 * log r + s / (2 * r) +
        (N / 2 * log (2 * π / ε ^ 2) - log (δ none) + ∑ i, log (|ξ (some i)| / δ (some i)) +
          log ((n + 1) * (m + 1)))) (N / (2 * r) + 1 / r - 1 / (2 * r ^ 2) * s) r := by
      have h2 := (((hasDerivAt_log hr.ne').const_mul (((N : ℝ) + 2) / 2)).add
        ((hasDerivAt_const r s).div ((hasDerivAt_id r).const_mul 2)
          (by simp; exact hr.ne'))).add_const
        (N / 2 * log (2 * π / ε ^ 2) - log (δ none) + ∑ i, log (|ξ (some i)| / δ (some i)) +
          log ((n + 1) * (m + 1)))
      refine h2.congr_deriv ?_
      simp
      field_simp
      ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with y hy
    exact totalLength_update N x hε hδ ξ hy
  · constructor
    · intro h
      field_simp at h ⊢
      nlinarith
    · rintro rfl
      field_simp
      ring
  · rw [totalLength_update N x hε hδ ξ hv0, totalLength_update N x hε hδ ξ hr, ← hs]
    have h1 : s / (N + 2) / r ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hr.ne').1 h).symm
    have h2 := log_lt_sub_one_of_pos (div_pos hv0 hr) h1
    rw [log_div hv0.ne' hr.ne'] at h2
    have h3 : s / (2 * (s / (N + 2))) = (N + 2) / 2 := by field_simp
    have h4 : s / (2 * r) = (N + 2) / 2 * (s / (N + 2) / r) := by field_simp
    rw [h3, h4]
    have h5 : (0 : ℝ) < (N + 2) / 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h2 h5]

/-- **Equation (4.6)** (`eq:4.6`), without the summand `-1/2` of the print: the length at the best
variance `r̂`. The formula of the print is for nonzero coefficients. The term of a coefficient that is
zero is `log 0 = 0` on both sides. -/
theorem equation4_6 (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (ξ : ParamIndex n m → ℝ)
    (hS : 0 < ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2) :
    totalLength N x ε δ (Function.update ξ none (varHat N x fun i ↦ ξ (some i))) =
      (N + 2) / 2 * (1 + log (varHat N x fun i ↦ ξ (some i))) +
        ∑ i, log (|ξ (some i)| / δ (some i)) + N / 2 * log (2 * π / ε ^ 2) + log (1 / δ none) +
        log ((n + 1) * (m + 1)) := by
  change 0 < sumSq N x (fun i ↦ ξ (some i)) at hS
  have hv := varHat_eq N x (fun i ↦ ξ (some i))
  have hv0 : 0 < varHat N x (fun i ↦ ξ (some i)) := by rw [hv]; positivity
  rw [totalLength_update N x hε hδ ξ hv0, sumSq_eq, one_div, log_inv]
  field_simp
  ring

/-- The right side of (4.6) as printed, with its summand `-1/2`, is not the minimum: it is smaller
by `1/2`. -/
theorem equation4_6_printed_ne (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (ξ : ParamIndex n m → ℝ)
    (hS : 0 < ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2) :
    totalLength N x ε δ (Function.update ξ none (varHat N x fun i ↦ ξ (some i))) ≠
      (N + 2) / 2 * (1 + log (varHat N x fun i ↦ ξ (some i))) +
        ∑ i, log (|ξ (some i)| / δ (some i)) + N / 2 * log (2 * π / ε ^ 2) + log (1 / δ none) +
        log ((n + 1) * (m + 1)) - 1 / 2 := by
  rw [equation4_6 N x hε hδ ξ hS]
  exact (sub_lt_self _ (by norm_num)).ne'

/-! ### The minimizing parameters -/

section Critical

variable {N : ℕ} {x : ℕ → ℝ} {ε : ℝ} {δ ξ : ParamIndex n m → ℝ}

/-- At minimizing parameters the variance is `r̂`, and the derivative of `∑ e_t²` balances that of
`∑ ln |ξᵢ|`. -/
theorem sumSq_of_isLocalMin (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) :
    ξ none = varHat N x (fun i ↦ ξ (some i)) ∧ ∀ v : Fin n ⊕ Fin m → ℝ,
      fderiv ℝ (sumSq N x) (fun i ↦ ξ (some i)) v = -(2 * ξ none * ∑ i, v i / ξ (some i)) := by
  have hmin' : IsLocalMin (lengthForm (N + 2) (lengthConst N ε δ) (sumSq N x)) ξ :=
    hmin.congr (eventually_totalLength_eq N x hε hδ h0 hi)
  have hg : ∀ v, lengthGrad (N + 2) (sumSq N x) ξ v = 0 := fun v ↦ by
    rw [← fderiv_lengthForm (K := lengthConst N ε δ) (contDiff_sumSq N x) h0.ne' hi,
      hmin'.fderiv_eq_zero]
    simp
  constructor
  · have h1 := hg (Pi.single none 1)
    simp only [lengthGrad, Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Pi.single_eq_of_ne, zero_div, sum_const_zero, add_zero] at h1
    have h2 : fderiv ℝ (sumSq N x) (fun i ↦ ξ (some i)) (fun _ : Fin n ⊕ Fin m ↦ (0 : ℝ)) = 0 :=
      map_zero _
    rw [h2] at h1
    rw [varHat_eq]
    field_simp at h1 ⊢
    linarith
  · intro v
    have h1 := hg (fun j ↦ j.elim 0 v)
    simp only [lengthGrad, Option.elim_none, Option.elim_some, zero_div, mul_zero, zero_add,
      sub_zero] at h1
    have h2 : (2 * ξ none) ≠ 0 := by positivity
    field_simp at h1
    linarith

/-- The second derivative of the length at minimizing parameters, in the directions `u` and `v`. -/
theorem iteratedFDeriv_two_totalLength (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ)
    (u v : ParamIndex n m → ℝ) :
    iteratedFDeriv ℝ 2 (totalLength N x ε δ) ξ ![u, v] =
      (N + 2) / 2 * (u none * v none / varHat N x (fun i ↦ ξ (some i)) ^ 2 +
        iteratedFDeriv ℝ 2 (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i))
          ![fun i ↦ u (some i), fun i ↦ v (some i)]) +
      ((u none * ∑ i, v (some i) / ξ (some i) + v none * ∑ i, u (some i) / ξ (some i)) /
          varHat N x (fun i ↦ ξ (some i)) +
        2 / (N + 2) * ((∑ i, u (some i) / ξ (some i)) * ∑ i, v (some i) / ξ (some i)) -
        ∑ i, u (some i) * v (some i) / ξ (some i) ^ 2) := by
  obtain ⟨hr, hD⟩ := sumSq_of_isLocalMin hε hδ h0 hi hmin
  have hS : sumSq N x (fun i ↦ ξ (some i)) = (N + 2) * ξ none := by rw [sumSq_eq, ← hr]
  have hS0 : sumSq N x (fun i ↦ ξ (some i)) ≠ 0 := by rw [hS]; positivity
  have hlog : iteratedFDeriv ℝ 2 (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i))
      ![fun i ↦ u (some i), fun i ↦ v (some i)] =
      iteratedFDeriv ℝ 2 (fun c ↦ log (sumSq N x c)) (fun i ↦ ξ (some i))
        ![fun i ↦ u (some i), fun i ↦ v (some i)] := by
    have he : (fun c ↦ log (varHat N x c)) =ᶠ[𝓝 (fun i ↦ ξ (some i))]
        fun c ↦ log (sumSq N x c) + -log (N + 2) := by
      filter_upwards [(contDiff_sumSq N x (k := 0)).continuous.continuousAt.eventually_ne hS0]
        with c hc
      rw [varHat_eq, log_div hc (by positivity), sub_eq_add_neg]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he 2).eq_of_nhds, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply,
      show fderiv ℝ (fun c ↦ log (sumSq N x c) + -log (N + 2)) =
          fderiv ℝ fun c ↦ log (sumSq N x c)
        from funext fun c ↦ fderiv_add_const _]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ
    (eventually_totalLength_eq N x hε hδ h0 hi) 2).eq_of_nhds,
    iteratedFDeriv_two_lengthForm (contDiff_sumSq N x) h0.ne' hi, hlog,
    iteratedFDeriv_two_log (contDiff_sumSq N x) hS0, hD, hD, hS, ← hr]
  have := h0.ne'
  field_simp
  ring

/-- **The second derivatives before (4.7)** (`eq:hessian`), with their exact remainders. At
minimizing parameters `ξ̂` of the length (4.4), with `r̂ = ξ̂₀`:

* `∂²L/∂ξ₀² = (N + 2) / (2 r̂²)`;
* `∂²L/∂ξᵢ∂ξⱼ = (N + 2) / 2 * ∂² ln r̂/∂ξᵢ∂ξⱼ + 2 / ((N + 2) ξ̂ᵢ ξ̂ⱼ) - [i = j] / ξ̂ᵢ²`;
* `∂²L/∂ξ₀∂ξᵢ = 1 / (r̂ ξ̂ᵢ)`.

The print gives the remainders as `O(Δ/N)` for the first two, and `0` for the third derivative.

Departure from the paper: the print differentiates the first two terms of (4.4) instead of the whole
length, which for the first derivative gives `(N + 4) / (2 r̂²)`. Here the whole length is
differentiated. -/
theorem secondDerivatives (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) :
    partial₂ (totalLength N x ε δ) ξ none none =
        (N + 2) / (2 * varHat N x (fun i ↦ ξ (some i)) ^ 2) ∧
      (∀ i j, partial₂ (totalLength N x ε δ) ξ (some i) (some j) =
        (N + 2) / 2 * partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i j +
          (2 / ((N + 2) * (ξ (some i) * ξ (some j))) - if i = j then 1 / ξ (some i) ^ 2 else 0)) ∧
      ∀ i, partial₂ (totalLength N x ε δ) ξ none (some i) =
        1 / (varHat N x (fun i ↦ ξ (some i)) * ξ (some i)) := by
  have hs : ∀ i : Fin n ⊕ Fin m, (fun k ↦ (Pi.single (some i) 1 : ParamIndex n m → ℝ) (some k)) =
      Pi.single i 1 := fun i ↦ by
    ext k
    simp [Pi.single_apply]
  have h0s : (fun k : Fin n ⊕ Fin m ↦ (Pi.single none 1 : ParamIndex n m → ℝ) (some k)) = 0 := by
    ext k
    simp
  refine ⟨?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [partial₂, iteratedFDeriv_two_totalLength hε hδ h0 hi hmin, h0s, iteratedFDeriv_two_apply]
    simp
    ring
  · rw [partial₂, iteratedFDeriv_two_totalLength hε hδ h0 hi hmin, hs, hs, partial₂]
    have hij : ∑ k, (Pi.single (some i) 1 : ParamIndex n m → ℝ) (some k) *
        (Pi.single (some j) 1 : ParamIndex n m → ℝ) (some k) / ξ (some k) ^ 2 =
        if i = j then 1 / ξ (some i) ^ 2 else 0 := by
      simp only [Pi.single_apply, Option.some.injEq]
      split_ifs with h
      · subst h
        rw [sum_eq_single i] <;> simp +contextual
      · refine sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = i
        · subst hk; simp [h]
        · simp [hk]
    rw [hij]
    simp [Pi.single_apply, ite_div]
    field_simp
  · rw [partial₂, iteratedFDeriv_two_totalLength hε hδ h0 hi hmin, h0s, iteratedFDeriv_two_apply]
    simp [Pi.single_apply, ite_div]
    ring

/-- The mixed derivative `∂²L/∂ξ₀∂ξᵢ`, which the print gives as `0`, is not `0` at any minimizing
parameters. -/
theorem partial₂_none_some_ne_zero (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) (i : Fin n ⊕ Fin m) :
    partial₂ (totalLength N x ε δ) ξ none (some i) ≠ 0 := by
  rw [(secondDerivatives hε hδ h0 hi hmin).2.2 i, ← (sumSq_of_isLocalMin hε hδ h0 hi hmin).1]
  exact one_div_ne_zero (mul_ne_zero h0.ne' (hi i))

/-- At minimizing parameters `∂² ln r̂ / ∂ξᵢ²` is positive, so that (4.9) defines the precisions. -/
theorem partial₂_log_varHat_pos (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ) (i : Fin n ⊕ Fin m) :
    0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i := by
  have h1 := hmin.iteratedFDeriv_two_nonneg (contDiffAt_totalLength (k := 3) N x hε hδ h0 hi)
    (Pi.single (some i) 1)
  change 0 ≤ partial₂ _ _ _ _ at h1
  rw [(secondDerivatives hε hδ h0 hi hmin).2.1 i i, ite_eq_left rfl] at h1
  have hN : (1 : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := (sumSq_of_isLocalMin hε hδ h0 hi hmin).1
      simp [varHat] at this
      linarith
    · exact_mod_cast hN
  have h2 : 0 < 1 / ξ (some i) ^ 2 := by have := hi i; positivity
  have h3 : 2 / ((N + 2) * (ξ (some i) * ξ (some i))) = 2 / (N + 2) * (1 / ξ (some i) ^ 2) := by
    have := hi i
    field_simp
  have h4 : (2 : ℝ) / (N + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  rw [h3] at h1
  have h5 : 0 < ((N : ℝ) + 2) / 2 * partial₂ (fun c ↦ log (varHat N x c))
      (fun i ↦ ξ (some i)) i i := by
    nlinarith
  exact (pos_iff_pos_of_mul_pos h5).1 (by positivity)

end Critical

end Rissanen1978
