module

public import Mathlib

/-! # Averages over a box

For independent `Δᵢ`, each uniform on `[-δᵢ/2, δᵢ/2]`, the mean of `Δᵢ Δⱼ` is `δᵢ² / 12` if `i = j`
and `0` otherwise. -/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {ι : Type*} [Fintype ι]

private theorem integral_Icc_symm_id {d : ℝ} (hd : 0 < d) :
    ∫ y in Set.Icc (-(d / 2)) (d / 2), y = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_id]
  ring

private theorem integral_Icc_symm_sq {d : ℝ} (hd : 0 < d) :
    ∫ y in Set.Icc (-(d / 2)) (d / 2), y * y = d ^ 3 / 12 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [← pow_two]
  rw [integral_pow]
  norm_num
  ring

private theorem integral_Icc_symm_one {d : ℝ} (hd : 0 < d) :
    ∫ _ in Set.Icc (-(d / 2)) (d / 2), (1 : ℝ) = d := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- The mean of `Δᵢ Δⱼ` over the box `∏ᵢ [-δᵢ/2, δᵢ/2]`. -/
theorem setAverage_box_mul [DecidableEq ι] {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (i j : ι) :
    ⨍ Δ in Set.Icc (fun k ↦ -(δ k / 2)) (fun k ↦ δ k / 2), Δ i * Δ j =
      if i = j then δ i ^ 2 / 12 else 0 := by
  have hvol : volume.real (Set.Icc (fun k ↦ -(δ k / 2)) fun k ↦ δ k / 2) = ∏ k, δ k := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun k ↦ by have := hδ k; simp only; linarith]
    exact prod_congr rfl fun k _ ↦ by ring
  have hprod : ∀ Δ : ι → ℝ, Δ i * Δ j =
      ∏ k, (if k = i then Δ k else 1) * (if k = j then Δ k else 1) := fun Δ ↦ by
    rw [prod_mul_distrib]
    simp
  rw [setAverage_eq, hvol, smul_eq_mul]
  simp_rw [hprod]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun k y ↦ (if k = i then y else 1) * (if k = j then y else 1))]
  have hP : ∏ k, δ k ≠ 0 := prod_ne_zero_iff.2 fun k _ ↦ (hδ k).ne'
  split_ifs with hij
  · subst hij
    have : ∀ k, ∫ y in Set.Icc (-(δ k / 2)) (δ k / 2), (if k = i then y else 1) *
        (if k = i then y else 1) = δ k * if k = i then δ i ^ 2 / 12 else 1 := fun k ↦ by
      by_cases hk : k = i
      · subst hk
        simp only [ite_true]
        rw [integral_Icc_symm_sq (hδ k)]
        ring
      · simp only [hk, ite_false, mul_one]
        exact integral_Icc_symm_one (hδ k)
    simp_rw [this]
    rw [prod_mul_distrib]
    simp only [prod_ite_eq', mem_univ, ite_true]
    field_simp
  · have h0 : ∫ y in Set.Icc (-(δ i / 2)) (δ i / 2), (if i = i then y else 1) *
        (if i = j then y else 1) = 0 := by
      simp only [ite_true, hij, ite_false, mul_one]
      exact integral_Icc_symm_id (hδ i)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) h0)

end MeasureTheory
