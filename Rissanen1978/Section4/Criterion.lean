module

public import Rissanen1978.Section4.Minimum
public import Rissanen1978.Basic.Analysis.BoxAverage

/-! # The optimum precisions and the final criterion

Equations (4.7) to (4.10). -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology MeasureTheory

variable {n m : ℕ}

/-! ### Equation (4.7) -/

theorem iteratedFDeriv_two_eq_sum_partial₂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ξ w : ι → ℝ) :
    iteratedFDeriv ℝ 2 f ξ ![w, w] = ∑ i, ∑ j, partial₂ f ξ i j * (w i * w j) := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : ι → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [partial₂, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  simp only [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- Changing the precisions of the parameters adds a constant to the length, near a parameter vector
of positive variance and nonzero coefficients. -/
theorem eventually_totalLength_sub (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {ξ : ParamIndex n m → ℝ} (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    ∀ᶠ ζ in 𝓝 ξ, ∀ δ δ' : ParamIndex n m → ℝ, (∀ i, 0 < δ i) → (∀ i, 0 < δ' i) →
      totalLength N x ε δ ζ - totalLength N x ε δ ξ =
        totalLength N x ε δ' ζ - totalLength N x ε δ' ξ := by
  have h1 : ∀ᶠ ζ in 𝓝 ξ, 0 < ζ none :=
    (continuous_apply none).continuousAt.eventually (lt_mem_nhds h0)
  have h2 : ∀ᶠ ζ in 𝓝 ξ, ∀ i, ζ (some i) ≠ 0 :=
    eventually_all.2 fun i ↦ (continuous_apply (some i)).continuousAt.eventually_ne (hi i)
  filter_upwards [h1, h2] with ζ hζ0 hζi δ δ' hδ hδ'
  rw [totalLength_eq_lengthForm N x hε hδ hζ0 hζi, totalLength_eq_lengthForm N x hε hδ h0 hi,
    totalLength_eq_lengthForm N x hε hδ' hζ0 hζi, totalLength_eq_lengthForm N x hε hδ' h0 hi]
  simp only [lengthForm]
  ring

/-- The minimizing parameters do not depend on the precisions with which they are written. -/
theorem isLocalMin_totalLength_iff (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ δ' ξ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i) (hδ' : ∀ i, 0 < δ' i) (h0 : 0 < ξ none)
    (hi : ∀ i, ξ (some i) ≠ 0) :
    IsLocalMin (totalLength N x ε δ) ξ ↔ IsLocalMin (totalLength N x ε δ') ξ := by
  have h := eventually_totalLength_sub N x hε h0 hi
  constructor <;> intro hmin
  · filter_upwards [hmin, h] with ζ h1 h2
    linarith [h2 δ δ' hδ hδ']
  · filter_upwards [hmin, h] with ζ h1 h2
    linarith [h2 δ δ' hδ hδ']

/-- The second-order term of the length at `ξ̂`, with `Δ` the errors of the parameters: the bracket
of (4.7) and the terms that come from `∑ ln |ξᵢ|`. -/
theorem half_iteratedFDeriv_two_totalLength {N : ℕ} {x : ℕ → ℝ} {ε : ℝ} {δ ξ : ParamIndex n m → ℝ}
    (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0)
    (hmin : IsLocalMin (totalLength N x ε δ) ξ) (Δ : ParamIndex n m → ℝ) :
    1 / 2 * iteratedFDeriv ℝ 2 (totalLength N x ε δ) ξ ![Δ, Δ] =
      (N + 2) / 4 * (Δ none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 +
        ∑ i, ∑ j, partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i j *
          (Δ (some i) * Δ (some j))) +
      (Δ none / varHat N x (fun i ↦ ξ (some i)) * ∑ i, Δ (some i) / ξ (some i) +
        1 / (N + 2) * (∑ i, Δ (some i) / ξ (some i)) ^ 2 -
        1 / 2 * ∑ i, Δ (some i) ^ 2 / ξ (some i) ^ 2) := by
  rw [iteratedFDeriv_two_totalLength hε hδ h0 hi hmin, iteratedFDeriv_two_eq_sum_partial₂]
  simp only [← pow_two]
  field_simp
  ring

/-- **Equation (4.7)** (`eq:4.7`), with the remainder of the second derivatives written out. Near
the minimizing parameters `ξ̂`, with `r̂ = ξ̂₀` and errors `Δ`, `L(ξ̂ + Δ) = L(ξ̂) + (N + 2) / 4 *
[Δ₀² / r̂² + ∑ᵢⱼ (∂² ln r̂ / ∂ξᵢ∂ξⱼ) Δᵢ Δⱼ] + E(Δ) + O(‖Δ‖³)`, where `E(Δ) = (Δ₀ / r̂) ∑ᵢ Δᵢ / ξ̂ᵢ +
(∑ᵢ Δᵢ / ξ̂ᵢ)² / (N + 2) - 1/2 * ∑ᵢ Δᵢ² / ξ̂ᵢ²` is of the order `‖Δ‖²`. The print has `O(Δ/N)` in
place of `E(Δ)`. The constants do not depend on the precisions `δ`. -/
theorem equation4_7 (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {ξ : ParamIndex n m → ℝ}
    (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    ∃ C > 0, ∃ η > 0, ∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) →
      IsLocalMin (totalLength N x ε δ) ξ → ∀ Δ : ParamIndex n m → ℝ, ‖Δ‖ ≤ η →
      |totalLength N x ε δ (ξ + Δ) - (totalLength N x ε δ ξ +
        (N + 2) / 4 * (Δ none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 +
          ∑ i, ∑ j, partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i j *
            (Δ (some i) * Δ (some j))) +
        (Δ none / varHat N x (fun i ↦ ξ (some i)) * ∑ i, Δ (some i) / ξ (some i) +
          1 / (N + 2) * (∑ i, Δ (some i) / ξ (some i)) ^ 2 -
          1 / 2 * ∑ i, Δ (some i) ^ 2 / ξ (some i) ^ 2))| ≤ C * ‖Δ‖ ^ 3 := by
  by_cases hex : IsLocalMin (totalLength N x ε (fun _ : ParamIndex n m ↦ (1 : ℝ))) ξ
  swap
  · exact ⟨1, one_pos, 1, one_pos, fun δ hδ hmin ↦
      absurd ((isLocalMin_totalLength_iff N x hε hδ (fun _ ↦ one_pos) h0 hi).1 hmin) hex⟩
  have h1 : ∀ i : ParamIndex n m, 0 < (fun _ : ParamIndex n m ↦ (1 : ℝ)) i := fun _ ↦ one_pos
  obtain ⟨C, hC, η, hη, hT⟩ := (contDiffAt_totalLength (k := 3) N x hε h1 h0
    hi).exists_abs_sub_le_of_fderiv_eq_zero hex.fderiv_eq_zero
  obtain ⟨η', hη', hsub⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_totalLength_sub N x hε h0 hi)
  refine ⟨C, hC, min η (η' / 2), by positivity, fun δ hδ hmin Δ hΔ ↦ ?_⟩
  have h2 := hsub (ξ + Δ) (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have := hΔ.trans (min_le_right _ _)
    linarith) δ _ hδ h1
  have h3 := hT Δ (hΔ.trans (min_le_left _ _))
  rw [half_iteratedFDeriv_two_totalLength hε h1 h0 hi hex] at h3
  convert h3 using 2
  linarith

/-! ### Equation (4.8) -/

/-- **Equation (4.8)** (`eq:4.8`), with its remainder. The mean of the length over independent
errors `Δᵢ`, each uniform on `[-δᵢ/2, δᵢ/2]`, is the right side of (4.8), plus
`∑ᵢ δᵢ² / 24 * (2 / ((N + 2) ξ̂ᵢ²) - 1 / ξ̂ᵢ²)`, up to `O(‖δ‖³)`. -/
theorem equation4_8 (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {ξ : ParamIndex n m → ℝ}
    (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    ∃ C > 0, ∃ η > 0, ∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) → ‖δ‖ ≤ η →
      IsLocalMin (totalLength N x ε δ) ξ →
      |(⨍ Δ in Set.Icc (fun i ↦ -(δ i / 2)) (fun i ↦ δ i / 2), totalLength N x ε δ (ξ + Δ)) -
        (meanLength N x ε ξ δ +
          ∑ i, δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2))| ≤
        C * ‖δ‖ ^ 3 := by
  obtain ⟨C, hC, η, hη, hT⟩ := equation4_7 N x hε h0 hi
  have hreg : ∀ᶠ ζ in 𝓝 ξ, 0 < ζ none ∧ ∀ i, ζ (some i) ≠ 0 :=
    ((continuous_apply none).continuousAt.eventually (lt_mem_nhds h0)).and
      (eventually_all.2 fun i ↦ (continuous_apply (some i)).continuousAt.eventually_ne (hi i))
  obtain ⟨η', hη', hgood⟩ := Metric.eventually_nhds_iff_ball.1 hreg
  refine ⟨C, hC, min η (η' / 2), by positivity, fun δ hδ hδη hmin ↦ ?_⟩
  set B : Set (ParamIndex n m → ℝ) := Set.Icc (fun i ↦ -(δ i / 2)) (fun i ↦ δ i / 2) with hB
  have hnorm : ∀ Δ ∈ B, ‖Δ‖ ≤ ‖δ‖ := fun Δ hΔ ↦ by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    have h1 := hΔ.1 i
    have h2 := hΔ.2 i
    have h3 := norm_le_pi_norm δ i
    rw [Real.norm_eq_abs, abs_of_pos (hδ i)] at h3
    have := hδ i
    simp only at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hvol : volume.real B = ∏ i, δ i := by
    rw [measureReal_def, hB,
      Real.volume_Icc_pi_toReal fun k ↦ by have := hδ k; simp only; linarith]
    exact prod_congr rfl fun k _ ↦ by ring
  have hvol0 : 0 < volume.real B := by rw [hvol]; exact prod_pos fun i _ ↦ hδ i
  have hBc : IsCompact B := isCompact_Icc
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  set H := fun i j ↦ partial₂ (totalLength N x ε δ) ξ i j with hH
  -- the second-order term and its mean
  set Q : (ParamIndex n m → ℝ) → ℝ := fun Δ ↦ ∑ i, ∑ j, 1 / 2 * H i j * (Δ i * Δ j) with hQ
  have hQint : IntegrableOn Q B :=
    (by fun_prop : Continuous Q).continuousOn.integrableOn_compact hBc
  have hQmean : ⨍ Δ in B, Q Δ = ∑ i, H i i * δ i ^ 2 / 24 := by
    have hc : ∀ i j, IntegrableOn (fun Δ : ParamIndex n m → ℝ ↦ 1 / 2 * H i j * (Δ i * Δ j)) B :=
      fun i j ↦ (by fun_prop : Continuous fun Δ : ParamIndex n m → ℝ ↦
        1 / 2 * H i j * (Δ i * Δ j)).continuousOn.integrableOn_compact hBc
    have hm : ∀ i j, (volume.real B)⁻¹ * ∫ Δ in B, 1 / 2 * H i j * (Δ i * Δ j) =
        if i = j then H i i * δ i ^ 2 / 24 else 0 := fun i j ↦ by
      have h1 := setAverage_box_mul hδ i j
      rw [setAverage_eq, smul_eq_mul, ← hB] at h1
      rw [integral_const_mul, mul_left_comm, h1]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [setAverage_eq, smul_eq_mul, hQ, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hc i j, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hc i j, mul_sum]
    simp_rw [hm]
    simp
  have hLint : IntegrableOn (fun Δ ↦ totalLength N x ε δ (ξ + Δ)) B := by
    refine ContinuousOn.integrableOn_compact hBc fun Δ hΔ ↦ ?_
    have h1 := hgood (ξ + Δ) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have := (hnorm Δ hΔ).trans (hδη.trans (min_le_right _ _))
      linarith)
    have h2 := (contDiffAt_totalLength (k := 0) N x hε hδ h1.1 h1.2).continuousAt
    have h3 : ContinuousAt (fun Δ : ParamIndex n m → ℝ ↦ ξ + Δ) Δ := by fun_prop
    exact (ContinuousAt.comp (f := fun Δ ↦ ξ + Δ) h2 h3).continuousWithinAt
  have hval : meanLength N x ε ξ δ +
      ∑ i, δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2) =
      totalLength N x ε δ ξ + ⨍ Δ in B, Q Δ := by
    obtain ⟨hd0, hdi, -⟩ := secondDerivatives hε hδ h0 hi hmin
    rw [hQmean, Fintype.sum_option, meanLength]
    simp only [hH, hd0, hdi, ite_true]
    have : ∀ i, ((N + 2) / 2 * partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i +
        (2 / ((N + 2) * (ξ (some i) * ξ (some i))) - 1 / ξ (some i) ^ 2)) * δ (some i) ^ 2 / 24 =
        (N + 2) / 48 * (partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i *
          δ (some i) ^ 2) +
        δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2) := fun i ↦ by
      rw [← pow_two (ξ (some i))]
      ring
    simp_rw [this]
    rw [sum_add_distrib, ← mul_sum]
    ring
  have hdiff : (⨍ Δ in B, totalLength N x ε δ (ξ + Δ)) -
      (totalLength N x ε δ ξ + ⨍ Δ in B, Q Δ) =
      (volume.real B)⁻¹ *
        ∫ Δ in B, (totalLength N x ε δ (ξ + Δ) - (totalLength N x ε δ ξ + Q Δ)) := by
    have hcst : IntegrableOn (fun _ : ParamIndex n m → ℝ ↦ totalLength N x ε δ ξ) B :=
      integrableOn_const hBfin
    have e1 : ∫ Δ in B, (totalLength N x ε δ (ξ + Δ) - (totalLength N x ε δ ξ + Q Δ)) =
        (∫ Δ in B, totalLength N x ε δ (ξ + Δ)) - ∫ Δ in B, (totalLength N x ε δ ξ + Q Δ) :=
      integral_sub hLint (hcst.add hQint)
    have e2 : ∫ Δ in B, (totalLength N x ε δ ξ + Q Δ) =
        volume.real B * totalLength N x ε δ ξ + ∫ Δ in B, Q Δ := by
      rw [integral_add hcst hQint, setIntegral_const, smul_eq_mul]
    rw [e1, e2, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [hval, hdiff, abs_mul, abs_of_pos (inv_pos.2 hvol0), inv_mul_le_iff₀ hvol0]
  have hb : ∀ Δ ∈ B, ‖totalLength N x ε δ (ξ + Δ) - (totalLength N x ε δ ξ + Q Δ)‖ ≤
      C * ‖δ‖ ^ 3 := fun Δ hΔ ↦ by
    have h1 := hT δ hδ hmin Δ ((hnorm Δ hΔ).trans (hδη.trans (min_le_left _ _)))
    have h2 : Q Δ = 1 / 2 * iteratedFDeriv ℝ 2 (totalLength N x ε δ) ξ ![Δ, Δ] := by
      rw [iteratedFDeriv_two_eq_sum_partial₂, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by simp only [hH]; ring
    rw [h2, half_iteratedFDeriv_two_totalLength hε hδ h0 hi hmin, ← add_assoc]
    refine h1.trans ?_
    gcongr
    exact hnorm Δ hΔ
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) hBc.measure_lt_top hb
  rwa [Real.norm_eq_abs, mul_comm] at this

/-! ### Equations (4.9) and (4.10) -/

/-- `-ln δ + k δ²` has its strict minimum over `δ > 0` at `√(1 / (2 k))`. -/
theorem neg_log_add_mul_sq_lt {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (hne : d ≠ √(1 / (2 * k))) :
    -log √(1 / (2 * k)) + k * √(1 / (2 * k)) ^ 2 < -log d + k * d ^ 2 := by
  have h1 : 0 < 2 * k * d ^ 2 := by positivity
  have h2 : 2 * k * d ^ 2 ≠ 1 := fun h ↦ hne (by
    rw [show 1 / (2 * k) = d ^ 2 by field_simp; linarith, sqrt_sq hd.le])
  have h3 := log_lt_sub_one_of_pos h1 h2
  rw [log_mul (by positivity) (by positivity), log_pow] at h3
  rw [sq_sqrt (by positivity), log_sqrt (by positivity), one_div, log_inv]
  push_cast at h3
  field_simp
  linarith

section

variable {N : ℕ} {x : ℕ → ℝ} {ε : ℝ} {ξ : ParamIndex n m → ℝ}

/-- The length at `ξ` plus `(N + 2) / 48 * (δ₀² / r̂² + ∑ᵢ κᵢ δᵢ²)`, as a function of the precisions
`δ`. The right side of (4.8) is the case `κᵢ = ∂² ln r̂ / ∂ξᵢ²` (`meanLength_eq_quadraticLength`),
and the mean length up to the third order in `δ` the case `κᵢ = correctedCurvature`
(`meanLength_add_eq_quadraticLength`). -/
noncomputable def quadraticLength (N : ℕ) (x : ℕ → ℝ) (ε : ℝ) (ξ : ParamIndex n m → ℝ)
    (κ : Fin n ⊕ Fin m → ℝ) (δ : ParamIndex n m → ℝ) : ℝ :=
  totalLength N x ε δ ξ + (N + 2) / 48 *
    (δ none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 + ∑ i, κ i * δ (some i) ^ 2)

/-- The precisions `r̂ √(24 / (N + 2))` and `√(24 / ((N + 2) κᵢ))`, the best ones for
`quadraticLength`. -/
noncomputable def quadraticPrecision (N : ℕ) (x : ℕ → ℝ) (c κ : Fin n ⊕ Fin m → ℝ) :
    ParamIndex n m → ℝ
  | none => varHat N x c * √(24 / (N + 2))
  | some i => √(24 / ((N + 2) * κ i))

theorem meanLength_eq_quadraticLength (δ : ParamIndex n m → ℝ) :
    meanLength N x ε ξ δ = quadraticLength N x ε ξ
      (fun i ↦ partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i) δ := rfl

theorem optPrecision_eq_quadraticPrecision (c : Fin n ⊕ Fin m → ℝ) :
    optPrecision N x c =
      quadraticPrecision N x c fun i ↦ partial₂ (fun c ↦ log (varHat N x c)) c i i := by
  funext i
  cases i <;> rfl

variable {κ : Fin n ⊕ Fin m → ℝ}

theorem quadraticPrecision_eq (hr : 0 < varHat N x fun i ↦ ξ (some i)) (i : ParamIndex n m) :
    quadraticPrecision N x (fun i ↦ ξ (some i)) κ i =
      √(1 / (2 * i.elim ((N + 2) / 48 * (1 / varHat N x (fun i ↦ ξ (some i)) ^ 2))
        fun i ↦ (N + 2) / 48 * κ i)) := by
  cases i with
  | none =>
    simp only [quadraticPrecision, Option.elim_none]
    rw [show 1 / (2 * (((N : ℝ) + 2) / 48 * (1 / varHat N x (fun i ↦ ξ (some i)) ^ 2))) =
      varHat N x (fun i ↦ ξ (some i)) ^ 2 * (24 / (N + 2)) by field_simp; norm_num,
      sqrt_mul (by positivity), sqrt_sq hr.le]
  | some i =>
    simp only [quadraticPrecision, Option.elim_some]
    congr 1
    rw [← mul_assoc, ← div_div, ← div_div]
    congr 1
    field_simp
    norm_num

theorem quadraticPrecision_pos (hr : 0 < varHat N x fun i ↦ ξ (some i)) (hκ : ∀ i, 0 < κ i)
    (i : ParamIndex n m) : 0 < quadraticPrecision N x (fun i ↦ ξ (some i)) κ i := by
  rw [quadraticPrecision_eq hr]
  cases i with
  | none => simp only [Option.elim_none]; positivity
  | some i => have := hκ i; simp only [Option.elim_some]; positivity

/-- `quadraticLength` is least, among all positive precisions, for `quadraticPrecision`, and only
for them. -/
theorem quadraticLength_lt (h0 : ξ none ≠ 0) (hi : ∀ i, ξ (some i) ≠ 0)
    (hr : 0 < varHat N x fun i ↦ ξ (some i)) (hκ : ∀ i, 0 < κ i) {δ : ParamIndex n m → ℝ}
    (hδ : ∀ i, 0 < δ i) (hne : δ ≠ quadraticPrecision N x (fun i ↦ ξ (some i)) κ) :
    quadraticLength N x ε ξ κ (quadraticPrecision N x (fun i ↦ ξ (some i)) κ) <
      quadraticLength N x ε ξ κ δ := by
  set k : ParamIndex n m → ℝ := fun i ↦
    i.elim ((N + 2) / 48 * (1 / varHat N x (fun i ↦ ξ (some i)) ^ 2)) fun i ↦ (N + 2) / 48 * κ i
    with hk
  have hk0 : ∀ i, 0 < k i := fun i ↦ by
    cases i with
    | none => simp only [hk, Option.elim_none]; positivity
    | some i => have := hκ i; simp only [hk, Option.elim_some]; positivity
  have hξ : ∀ i, ξ i ≠ 0 := fun i ↦ by cases i with | none => exact h0 | some i => exact hi i
  have hform : ∀ d : ParamIndex n m → ℝ, (∀ i, 0 < d i) → quadraticLength N x ε ξ κ d =
      (N / 2 * log (2 * π * (ξ none / ε ^ 2)) +
        1 / 2 * ∑ t ∈ Finset.range N, residual (fun i ↦ ξ (some i)) x t ^ 2 / ξ none +
        ∑ i, log |ξ i| + log ((n + 1) * (m + 1))) + ∑ i, (-log (d i) + k i * d i ^ 2) := by
    intro d hd
    have h1 : ∑ i, log (|ξ i| / d i) = ∑ i, log |ξ i| + ∑ i, -log (d i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by
        rw [log_div (abs_ne_zero.2 (hξ i)) (hd i).ne', sub_eq_add_neg]
    have h2 : ∑ i, k i * d i ^ 2 = (N + 2) / 48 *
        (d none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 + ∑ i, κ i * d (some i) ^ 2) := by
      rw [Fintype.sum_option, mul_add, mul_sum]
      simp only [hk, Option.elim_none, Option.elim_some]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ ↦ by ring
    rw [quadraticLength, totalLength, h1, ← h2, sum_add_distrib]
    ring
  rw [hform δ hδ, hform _ (quadraticPrecision_pos hr hκ)]
  have hopt : ∀ i, quadraticPrecision N x (fun i ↦ ξ (some i)) κ i = √(1 / (2 * k i)) :=
    quadraticPrecision_eq hr
  simp_rw [hopt]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine add_lt_add_right (sum_lt_sum (fun i _ ↦ ?_) ⟨j, mem_univ j, ?_⟩) _
  · by_cases h : δ i = √(1 / (2 * k i))
    · rw [h]
    · exact (neg_log_add_mul_sq_lt (hk0 i) (hδ i) h).le
  · exact neg_log_add_mul_sq_lt (hk0 j) (hδ j) (by rwa [← hopt j])

/-- Twice the least value of `quadraticLength`. -/
theorem two_mul_quadraticLength (hε : 0 < ε) (h0 : ξ none = varHat N x fun i ↦ ξ (some i))
    (hi : ∀ i, ξ (some i) ≠ 0) (hr : 0 < varHat N x fun i ↦ ξ (some i)) (hκ : ∀ i, 0 < κ i) :
    2 * quadraticLength N x ε ξ κ (quadraticPrecision N x (fun i ↦ ξ (some i)) κ) =
      (N * log (varHat N x fun i ↦ ξ (some i)) + ∑ i, log (ξ (some i) ^ 2 * κ i) +
        (n + m + 1) * log (N + 2) + 2 * log ((n + 1) * (m + 1))) +
        (N + 2 + N * log (2 * π / ε ^ 2)) - (n + m + 1) * (log 24 - 1) := by
  have hpos := quadraticPrecision_pos hr hκ
  have hS : 0 < ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2 := by
    rw [varHat] at hr
    exact (pos_iff_pos_of_mul_pos hr).1 (by positivity)
  have h1 := equation4_6 N x hε hpos ξ hS
  rw [← h0, Function.update_eq_self, h0] at h1
  rw [quadraticLength, h1]
  set r := varHat N x (fun i ↦ ξ (some i)) with hrdef
  have hM : (0 : ℝ) < N + 2 := by positivity
  have e0 : quadraticPrecision N x (fun i ↦ ξ (some i)) κ none = r * √(24 / (N + 2)) := rfl
  have ei : ∀ i, quadraticPrecision N x (fun i ↦ ξ (some i)) κ (some i) =
      √(24 / ((N + 2) * κ i)) := fun _ ↦ rfl
  have l0 : log (1 / (r * √(24 / (N + 2)))) = -log r - (log 24 - log (N + 2)) / 2 := by
    rw [one_div, log_inv, log_mul hr.ne' (by positivity), log_sqrt (by positivity),
      log_div (by norm_num) hM.ne']
    ring
  have li : ∀ i, log (|ξ (some i)| / √(24 / ((N + 2) * κ i))) =
      1 / 2 * log (ξ (some i) ^ 2 * κ i) + (log (N + 2) - log 24) / 2 := fun i ↦ by
    have hci := hκ i
    have hξ := hi i
    rw [log_div (by positivity) (by positivity), log_sqrt (by positivity),
      log_div (by norm_num) (by positivity), log_mul hM.ne' hci.ne',
      log_mul (by positivity) hci.ne', log_abs, log_pow]
    push_cast
    ring
  have q0 : (r * √(24 / (N + 2))) ^ 2 / r ^ 2 = 24 / (N + 2) := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
  have qi : ∀ i, κ i * √(24 / ((N + 2) * κ i)) ^ 2 = 24 / (N + 2) := fun i ↦ by
    have hci := hκ i
    rw [sq_sqrt (by positivity)]
    field_simp
  have hcard : ((Fintype.card (Fin n ⊕ Fin m) : ℕ) : ℝ) = n + m := by simp
  simp_rw [e0, ei, l0, li, q0, qi]
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    hcard]
  field_simp
  ring

/-- **Equation (4.9)** (`eq:4.9`). The right side of (4.8), `meanLength`, is least, among all
positive precisions, for `δ̂₀ = r̂ √(24 / (N + 2))` and `δ̂ᵢ = √(24 / ((N + 2) ∂² ln r̂ / ∂ξᵢ²))`,
and only for them. As in the paper, `meanLength` is without the second sum of `equation4_8`, whose
effect on the best precisions is in `equation4_9_corrected`. -/
theorem equation4_9 (h0 : ξ none ≠ 0) (hi : ∀ i, ξ (some i) ≠ 0)
    (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i) :
    (∀ i, 0 < optPrecision N x (fun i ↦ ξ (some i)) i) ∧
      ∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) → δ ≠ optPrecision N x (fun i ↦ ξ (some i)) →
        meanLength N x ε ξ (optPrecision N x fun i ↦ ξ (some i)) < meanLength N x ε ξ δ := by
  rw [optPrecision_eq_quadraticPrecision]
  simp only [meanLength_eq_quadraticLength]
  exact ⟨quadraticPrecision_pos hr hc, fun δ hδ hne ↦ quadraticLength_lt h0 hi hr hc hδ hne⟩

/-- **Equation (4.10)** (`eq:4.10`). Twice the least value of `meanLength`, the right side of (4.8),
is the criterion `U` of the print, plus `N + 2 + N ln (2π / ε²)`, which depends on neither the model
nor its parameters, minus `(n + m + 1) (ln 24 - 1)`, which the print omits and which depends on the
structure `(n, m)`. -/
theorem equation4_10 (hε : 0 < ε) (h0 : ξ none = varHat N x fun i ↦ ξ (some i))
    (hi : ∀ i, ξ (some i) ≠ 0) (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i) :
    2 * meanLength N x ε ξ (optPrecision N x fun i ↦ ξ (some i)) =
      criterionU N x (fun i ↦ ξ (some i)) + (N + 2 + N * log (2 * π / ε ^ 2)) -
        (n + m + 1) * (log 24 - 1) := by
  rw [optPrecision_eq_quadraticPrecision, meanLength_eq_quadraticLength]
  exact two_mul_quadraticLength hε h0 hi hr hc

/-! ### The precisions and the criterion with the second sum of (4.8) -/

/-- `∂² ln r̂ / ∂ξᵢ² + (2 / (N + 2)) (2 / ((N + 2) ξᵢ²) - 1 / ξᵢ²)`, which at minimizing parameters is
`(2 / (N + 2)) ∂²L/∂ξᵢ²` (`correctedCurvature_eq`). It takes the place of `∂² ln r̂ / ∂ξᵢ²` when the
second sum of `equation4_8` is kept. -/
noncomputable def correctedCurvature (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ)
    (i : Fin n ⊕ Fin m) : ℝ :=
  partial₂ (fun c ↦ log (varHat N x c)) c i i +
    2 / (N + 2) * (2 / ((N + 2) * c i ^ 2) - 1 / c i ^ 2)

/-- The mean of the length up to the third order in the precisions (`equation4_8`) is
`quadraticLength` for the curvatures `correctedCurvature`. -/
theorem meanLength_add_eq_quadraticLength (δ : ParamIndex n m → ℝ) :
    meanLength N x ε ξ δ +
        ∑ i, δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2) =
      quadraticLength N x ε ξ (correctedCurvature N x fun i ↦ ξ (some i)) δ := by
  have hM : ((N : ℝ) + 2) ≠ 0 := by positivity
  have h : ∀ i, correctedCurvature N x (fun i ↦ ξ (some i)) i * δ (some i) ^ 2 =
      partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i * δ (some i) ^ 2 +
        48 / (N + 2) *
          (δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2)) :=
    fun i ↦ by
      rw [correctedCurvature]
      ring
  rw [quadraticLength, meanLength]
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum]
  field_simp
  ring_nf

/-- At minimizing parameters `correctedCurvature` is `(2 / (N + 2)) ∂²L/∂ξᵢ²`, and it is not
negative. -/
theorem correctedCurvature_eq {δ : ParamIndex n m → ℝ} (hε : 0 < ε) (hδ : ∀ i, 0 < δ i)
    (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) (hmin : IsLocalMin (totalLength N x ε δ) ξ)
    (i : Fin n ⊕ Fin m) :
    correctedCurvature N x (fun i ↦ ξ (some i)) i =
        2 / (N + 2) * partial₂ (totalLength N x ε δ) ξ (some i) (some i) ∧
      0 ≤ correctedCurvature N x (fun i ↦ ξ (some i)) i := by
  have h1 : correctedCurvature N x (fun i ↦ ξ (some i)) i =
      2 / (N + 2) * partial₂ (totalLength N x ε δ) ξ (some i) (some i) := by
    rw [(secondDerivatives hε hδ h0 hi hmin).2.1 i i, ite_eq_left rfl, correctedCurvature]
    have := hi i
    field_simp
  refine ⟨h1, ?_⟩
  have h2 := hmin.iteratedFDeriv_two_nonneg (contDiffAt_totalLength (k := 3) N x hε hδ h0 hi)
    (Pi.single (some i) 1)
  change 0 ≤ partial₂ _ _ _ _ at h2
  rw [h1]
  positivity

/-- The best precisions when the second sum of `equation4_8` is kept, for positive second
derivatives `∂²L/∂ξᵢ²`. The precision of the variance is that of (4.9), and those of the
coefficients are `√(24 / ((N + 2) κᵢ))` with `κᵢ = correctedCurvature`. They are larger than those of
(4.9) when there are data. -/
theorem equation4_9_corrected (h0 : ξ none ≠ 0) (hi : ∀ i, ξ (some i) ≠ 0)
    (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hκ : ∀ i, 0 < correctedCurvature N x (fun i ↦ ξ (some i)) i) :
    (∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) →
      δ ≠ quadraticPrecision N x (fun i ↦ ξ (some i))
        (correctedCurvature N x fun i ↦ ξ (some i)) →
      quadraticLength N x ε ξ (correctedCurvature N x fun i ↦ ξ (some i))
          (quadraticPrecision N x (fun i ↦ ξ (some i))
            (correctedCurvature N x fun i ↦ ξ (some i))) <
        quadraticLength N x ε ξ (correctedCurvature N x fun i ↦ ξ (some i)) δ) ∧
    ∀ i, optPrecision N x (fun i ↦ ξ (some i)) (some i) <
      quadraticPrecision N x (fun i ↦ ξ (some i))
        (correctedCurvature N x fun i ↦ ξ (some i)) (some i) := by
  refine ⟨fun δ hδ hne ↦ quadraticLength_lt h0 hi hr hκ hδ hne, fun i ↦ ?_⟩
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [varHat] at hr
    · exact_mod_cast hN
  have h1 : 0 < 1 / ξ (some i) ^ 2 := by have := hi i; positivity
  have h2 : correctedCurvature N x (fun i ↦ ξ (some i)) i <
      partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i := by
    have h3 : (2 : ℝ) / (N + 2) * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2) =
        -(2 / (N + 2) * (N / (N + 2)) * (1 / ξ (some i) ^ 2)) := by
      have := hi i
      field_simp
      ring
    rw [correctedCurvature, h3]
    have : 0 < (2 : ℝ) / (N + 2) * (N / (N + 2)) * (1 / ξ (some i) ^ 2) := by positivity
    linarith
  have h4 := hκ i
  exact sqrt_lt_sqrt (by have := h4.trans h2; positivity)
    (div_lt_div_of_pos_left (by norm_num) (by positivity) (by gcongr))

/-- The criterion when the second sum of `equation4_8` is kept: in (4.10) `∂² ln r̂ / ∂ξᵢ²` is
replaced by `correctedCurvature`, and the omitted term is the same. -/
theorem equation4_10_corrected (hε : 0 < ε) (h0 : ξ none = varHat N x fun i ↦ ξ (some i))
    (hi : ∀ i, ξ (some i) ≠ 0) (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hκ : ∀ i, 0 < correctedCurvature N x (fun i ↦ ξ (some i)) i) :
    2 * quadraticLength N x ε ξ (correctedCurvature N x fun i ↦ ξ (some i))
        (quadraticPrecision N x (fun i ↦ ξ (some i))
          (correctedCurvature N x fun i ↦ ξ (some i))) =
      (N * log (varHat N x fun i ↦ ξ (some i)) +
        ∑ i, log (ξ (some i) ^ 2 * correctedCurvature N x (fun i ↦ ξ (some i)) i) +
        (n + m + 1) * log (N + 2) + 2 * log ((n + 1) * (m + 1))) +
        (N + 2 + N * log (2 * π / ε ^ 2)) - (n + m + 1) * (log 24 - 1) :=
  two_mul_quadraticLength hε h0 hi hr hκ

/-- The two curvatures have the ratio `1 - N / (12 (N + 2) ρᵢ²)`, with `ρᵢ = |ξᵢ| / δ̂ᵢ` the size of
the coefficient relative to its precision (4.9). The second sum of `equation4_8` therefore changes the
criterion by `∑ᵢ ln (1 - N / (12 (N + 2) ρᵢ²))`. -/
theorem correctedCurvature_eq_mul (hi : ∀ i, ξ (some i) ≠ 0)
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i)
    (i : Fin n ⊕ Fin m) :
    correctedCurvature N x (fun i ↦ ξ (some i)) i =
      partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i *
        (1 - N / (12 * (N + 2) *
          (|ξ (some i)| / optPrecision N x (fun i ↦ ξ (some i)) (some i)) ^ 2)) := by
  have h1 := hc i
  have h2 := hi i
  rw [div_pow, sq_abs, optPrecision, sq_sqrt (by positivity), correctedCurvature]
  field_simp
  ring

end

end Rissanen1978
