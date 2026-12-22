module

public import Rissanen1978.Basic.InformationTheory.DiscreteLaw

/-! # A log-Lipschitz comparison density

For masses `P(k)` on the points `k` of the integer lattice, the function
`g(x) = ∑ₖ P(k) ∏ᵢ exp (-|xᵢ - kᵢ|)` is integrable, at most `1`, and its logarithm is Lipschitz. It
serves as a comparison density for a law whose cells of side `1` have the masses `P(k)`. -/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace InformationTheory

variable {ι : Type*} [Fintype ι]

/-- `g(x) = ∑ₖ P(k) ∏ᵢ exp (-|xᵢ - kᵢ|)`, the product being `exp (-∑ᵢ |xᵢ - kᵢ|)`. -/
noncomputable def latticeMixture (P : (ι → ℤ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑' k, P k * exp (-∑ i, |x i - k i|)

variable {P : (ι → ℤ) → ℝ} (hP : ∀ k, 0 ≤ P k) (hP1 : HasSum P 1)
include hP hP1

theorem summable_latticeMixture (x : ι → ℝ) : Summable fun k ↦ P k * exp (-∑ i, |x i - k i|) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hP k) (exp_nonneg _)) (fun k ↦ ?_)
    hP1.summable
  refine mul_le_of_le_one_right (hP k) (exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

theorem latticeMixture_le_one (x : ι → ℝ) : latticeMixture P x ≤ 1 := by
  rw [← hP1.tsum_eq]
  refine (summable_latticeMixture hP hP1 x).tsum_le_tsum (fun k ↦ ?_) hP1.summable
  refine mul_le_of_le_one_right (hP k) (exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

theorem le_latticeMixture (k : ι → ℤ) (x : ι → ℝ) :
    P k * exp (-∑ i, |x i - k i|) ≤ latticeMixture P x :=
  (summable_latticeMixture hP hP1 x).le_tsum k fun j _ ↦ mul_nonneg (hP j) (exp_nonneg _)

theorem latticeMixture_pos (x : ι → ℝ) : 0 < latticeMixture P x := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < P k := by
    by_contra h
    push Not at h
    have h0 : P = 0 := funext fun k ↦ le_antisymm (h k) (hP k)
    rw [h0] at hP1
    exact one_ne_zero (hP1.unique hasSum_zero)
  exact (mul_pos hk (exp_pos _)).trans_le (le_latticeMixture hP hP1 k x)

/-- `g(x) ≤ exp (∑ᵢ |xᵢ - yᵢ|) g(y)`. -/
theorem latticeMixture_le_mul (x y : ι → ℝ) :
    latticeMixture P x ≤ exp (∑ i, |x i - y i|) * latticeMixture P y := by
  rw [latticeMixture, latticeMixture, ← tsum_mul_left]
  refine (summable_latticeMixture hP hP1 x).tsum_le_tsum (fun k ↦ ?_)
    ((summable_latticeMixture hP hP1 y).mul_left _)
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hP k)
  have : ∑ i, |y i - k i| ≤ ∑ i, |x i - y i| + ∑ i, |x i - k i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_sub_comm (x i) (y i)]
    exact abs_sub_le _ _ _
  linarith

/-- The logarithm of the mixture is Lipschitz. -/
theorem log_latticeMixture_le (x y : ι → ℝ) :
    log (latticeMixture P x) ≤ log (latticeMixture P y) + ∑ i, |x i - y i| := by
  have h1 := log_le_log (latticeMixture_pos hP hP1 x) (latticeMixture_le_mul hP hP1 x y)
  rw [log_mul (exp_ne_zero _) (latticeMixture_pos hP hP1 y).ne', log_exp] at h1
  linarith

theorem abs_log_latticeMixture_sub_le (x y : ι → ℝ) :
    |log (latticeMixture P x) - log (latticeMixture P y)| ≤ ∑ i, |x i - y i| := by
  rw [abs_le]
  have h1 := log_latticeMixture_le hP hP1 x y
  have h2 := log_latticeMixture_le hP hP1 y x
  simp_rw [fun i ↦ abs_sub_comm (y i) (x i)] at h2
  constructor <;> linarith

theorem continuous_log_latticeMixture : Continuous fun x ↦ log (latticeMixture P x) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x : ι → ℝ ↦ ∑ i, |x i - y i|) (𝓝 y) (𝓝 0) := by
    have : Continuous fun x : ι → ℝ ↦ ∑ i, |x i - y i| := by fun_prop
    simpa using this.tendsto y
  exact squeeze_zero (fun x ↦ norm_nonneg _) (fun x ↦ abs_log_latticeMixture_sub_le hP hP1 x y) h1

theorem continuous_latticeMixture : Continuous (latticeMixture P) := by
  refine (continuous_exp.comp (continuous_log_latticeMixture hP hP1)).congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [exp_log (latticeMixture_pos hP hP1 x)]

omit hP hP1 in
theorem integrable_exp_neg_abs : Integrable fun x : ℝ ↦ exp (-|x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

omit hP hP1 in
theorem integrable_exp_neg_sum_abs (k : ι → ℤ) :
    Integrable (fun x : ι → ℝ ↦ exp (-∑ i, |x i - k i|)) ∧
      ∫ x : ι → ℝ, exp (-∑ i, |x i - k i|) = ∫ x : ι → ℝ, exp (-∑ i, |x i|) := by
  have h1 : (fun x : ι → ℝ ↦ exp (-∑ i, |x i|)) = fun x ↦ ∏ i, exp (-|x i|) := by
    funext x
    rw [← exp_sum, Finset.sum_neg_distrib]
  have h2 : Integrable fun x : ι → ℝ ↦ exp (-∑ i, |x i|) := by
    rw [h1]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_abs
  set a : ι → ℝ := fun i ↦ k i with ha
  exact ⟨h2.comp_sub_right a, integral_sub_right_eq_self (fun x ↦ exp (-∑ i, |x i|)) a⟩

theorem integrable_latticeMixture : Integrable (latticeMixture P) := by
  have hc := (continuous_latticeMixture hP hP1).aestronglyMeasurable (μ := volume)
  refine ⟨hc, ?_⟩
  have h1 : ∀ x, ‖latticeMixture P x‖ₑ = ∑' k, ENNReal.ofReal (P k * exp (-∑ i, |x i - k i|)) :=
    fun x ↦ by
      rw [Real.eNorm_eq_ofReal (latticeMixture_pos hP hP1 x).le, latticeMixture,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hP k) (exp_nonneg _))
          (summable_latticeMixture hP hP1 x)]
  rw [HasFiniteIntegral]
  simp_rw [h1]
  have hmeas : ∀ k : ι → ℤ, Measurable fun x : ι → ℝ ↦
      ENNReal.ofReal (P k * exp (-∑ i, |x i - k i|)) := fun k ↦
    (ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun x : ι → ℝ ↦ P k * exp (-∑ i, |x i - k i|))).measurable
  rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
  have h2 : ∀ k, ∫⁻ x : ι → ℝ, ENNReal.ofReal (P k * exp (-∑ i, |x i - k i|)) =
      ENNReal.ofReal (P k * ∫ x : ι → ℝ, exp (-∑ i, |x i|)) := fun k ↦ by
    obtain ⟨h3, h4⟩ := integrable_exp_neg_sum_abs k
    rw [← ofReal_integral_eq_lintegral_ofReal (h3.const_mul _)
      (ae_of_all _ fun x ↦ mul_nonneg (hP k) (exp_nonneg _)), integral_const_mul, h4]
  simp_rw [h2]
  exact (hP1.summable.mul_right _).tsum_ofReal_lt_top

end InformationTheory
