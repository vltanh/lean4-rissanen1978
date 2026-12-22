module

public import Mathlib

/-! # Laws on countable sets

Integrals over countable sets as sums, and the entropy `-∑ P(k) log P(k)` of a law on a countable
set. -/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace InformationTheory

variable {K : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem integrable_iff_summable_measureReal {μ : Measure K} (hμ : ∀ k, μ {k} ≠ ⊤) {F : K → ℝ} :
    Integrable F μ ↔ Summable fun k ↦ μ.real {k} * F k := by
  have hm : AEStronglyMeasurable F μ := (measurable_of_countable F).aestronglyMeasurable
  have h1 : ∀ k, ‖F k‖ₑ * μ {k} = ENNReal.ofReal |μ.real {k} * F k| := fun k ↦ by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      measureReal_def, ENNReal.ofReal_toReal (hμ k), Real.eNorm_eq_ofReal_abs, mul_comm]
  rw [← summable_abs_iff]
  constructor
  · intro h
    have h2 := h.2
    rw [HasFiniteIntegral, lintegral_countable'] at h2
    simp_rw [h1] at h2
    refine (ENNReal.summable_toReal h2.ne).congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  · intro h
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    simp_rw [h1]
    exact h.tsum_ofReal_lt_top

theorem hasSum_integral_measureReal {μ : Measure K} (hμ : ∀ k, μ {k} ≠ ⊤) {F : K → ℝ}
    (hF : Integrable F μ) : HasSum (fun k ↦ μ.real {k} * F k) (∫ k, F k ∂μ) := by
  rw [integral_countable hF]
  exact ((integrable_iff_summable_measureReal hμ).1 hF).hasSum

theorem hasSum_measureReal_singleton (μ : Measure K) [IsProbabilityMeasure μ] :
    HasSum (fun k ↦ μ.real {k}) 1 := by
  have h := hasSum_integral_measureReal (μ := μ) (fun k ↦ measure_ne_top _ _)
    (F := fun _ ↦ 1) (integrable_const 1)
  simpa using h

/-- The entropy `-∑ₖ P(k) log P(k)` of a law on a countable set, in natural units. -/
noncomputable def lawEntropy (μ : Measure K) : ℝ :=
  ∑' k, negMulLog (μ.real {k})

/-- The entropy of a law on a countable set is finite. -/
def FiniteLawEntropy (μ : Measure K) : Prop :=
  Summable fun k ↦ negMulLog (μ.real {k})

omit [Countable K] [MeasurableSingletonClass K] in
theorem lawEntropy_nonneg (μ : Measure K) [IsProbabilityMeasure μ] : 0 ≤ lawEntropy μ :=
  tsum_nonneg fun _ ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one

theorem finiteLawEntropy_iff (μ : Measure K) [IsFiniteMeasure μ] :
    FiniteLawEntropy μ ↔ Integrable (fun k ↦ log (μ.real {k})) μ := by
  rw [integrable_iff_summable_measureReal fun k ↦ measure_ne_top _ _, FiniteLawEntropy,
    ← summable_neg_iff]
  simp only [negMulLog, neg_mul, neg_neg]

theorem lawEntropy_eq_integral {μ : Measure K} [IsFiniteMeasure μ] (h : FiniteLawEntropy μ) :
    lawEntropy μ = -∫ k, log (μ.real {k}) ∂μ := by
  have h1 := hasSum_integral_measureReal (μ := μ) (fun k ↦ measure_ne_top _ _)
    ((finiteLawEntropy_iff μ).1 h)
  rw [lawEntropy, ← h1.tsum_eq, ← tsum_neg]
  simp only [negMulLog, neg_mul]

omit [Countable K] [MeasurableSingletonClass K] in
/-- A law on a finite set of atoms has finite entropy. -/
theorem finiteLawEntropy_of_finite {μ : Measure K} {s : Set K} (hs : s.Finite)
    (h : ∀ k ∉ s, μ.real {k} = 0) : FiniteLawEntropy μ :=
  summable_of_ne_finset_zero (s := hs.toFinset) fun k hk ↦ by
    rw [h k (by simpa using hk), negMulLog_zero]

end InformationTheory
