module

public import Rissanen1978.Basic.InformationTheory.Truncation
public import Mathlib.Probability.Distributions.Uniform

/-! # Uniform laws, bounded variables and changes of scale -/

@[expose] public section

open MeasureTheory Real Filter Topology ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A uniform random variable has the density `1 / ν(s)` on `s`, of entropy `log ν(s)`. -/
theorem isDensityOf_of_isUniform {E : Type*} [MeasurableSpace E] {ν : Measure E} {Y : Ω → E}
    {s : Set E} (hY : pdf.IsUniform Y s P ν) (hs : MeasurableSet s) (h0 : ν s ≠ 0) (h1 : ν s ≠ ⊤) :
    IsDensityOf (s.indicator fun _ ↦ ((ν s).toReal)⁻¹) Y P ν ∧
      Integrable (fun x ↦ negMulLog (s.indicator (fun _ ↦ ((ν s).toReal)⁻¹) x)) ν ∧
      diffEntropy (s.indicator fun _ ↦ ((ν s).toReal)⁻¹) ν = log (ν s).toReal := by
  refine ⟨⟨indicator_nonneg fun _ _ ↦ by positivity,
    (measurable_const.indicator hs).aemeasurable, ?_⟩, ?_, diffEntropy_uniform hs h0 h1⟩
  · have h2 : (fun x ↦ ENNReal.ofReal (s.indicator (fun _ ↦ ((ν s).toReal)⁻¹) x)) =
        s.indicator fun _ ↦ (ν s)⁻¹ := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 h1), ENNReal.ofReal_toReal h1]
      · simp [hx]
    rw [hY.map_eq, h2, withDensity_indicator hs, withDensity_const, ProbabilityTheory.cond]
  · have h2 : (fun x ↦ negMulLog (s.indicator (fun _ ↦ ((ν s).toReal)⁻¹) x)) =
        s.indicator fun _ ↦ negMulLog ((ν s).toReal)⁻¹ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [h2]
    exact (integrableOn_const h1).integrable_indicator hs

/-- The nearest integer to a bounded random variable has a finite entropy. -/
theorem finiteLawEntropy_round_of_bounded {z : Ω → ℝ} (hz : Measurable z) {C : ℝ}
    (h : ∀ᵐ ω ∂P, |z ω| ≤ C) : FiniteLawEntropy (P.map fun ω ↦ round (z ω)) := by
  have hm : Measurable fun ω ↦ round (z ω) := by
    have := (measurable_round_div 1).comp hz
    simp only [Function.comp_def, div_one] at this
    exact this
  refine finiteLawEntropy_of_finite (Set.finite_Icc (-⌈C + 1⌉) ⌈C + 1⌉) fun k hk ↦ ?_
  rw [map_measureReal_apply hm (measurableSet_singleton k), measureReal_def]
  have hsub : (fun ω ↦ round (z ω)) ⁻¹' {k} ⊆ {ω | ¬|z ω| ≤ C} := fun ω hω hC ↦ hk (by
    have h1 : round (z ω) = k := hω
    have h2 := abs_le.1 (abs_sub_round (z ω))
    have h3 := abs_le.1 (show |z ω| ≤ C from hC)
    have h4 := Int.le_ceil (C + 1)
    rw [h1] at h2
    constructor
    · have : (-⌈C + 1⌉ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ⌈C + 1⌉ := by linarith
      exact_mod_cast this)
  exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl (measure_mono_null hsub h))

/-- The density of `c Y`. -/
theorem IsDensityOf.const_smul {ι : Type*} [Fintype ι] {Y : Ω → ι → ℝ} {p : (ι → ℝ) → ℝ}
    (h : IsDensityOf p Y P volume) (hY : Measurable Y) {c : ℝ} (hc : c ≠ 0) :
    IsDensityOf (fun y ↦ |(c ^ Fintype.card ι)⁻¹| * p (c⁻¹ • y)) (fun ω ↦ c • Y ω) P volume := by
  have hq : MeasureTheory.QuasiMeasurePreserving (fun y : ι → ℝ ↦ c⁻¹ • y) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hc)]
    exact Measure.smul_absolutelyContinuous
  have hpm : AEMeasurable (fun y ↦ ENNReal.ofReal (p (c⁻¹ • y))) :=
    (h.aemeasurable.comp_quasiMeasurePreserving hq).ennreal_ofReal
  refine ⟨fun y ↦ mul_nonneg (abs_nonneg _) (h.nonneg _),
    (h.aemeasurable.comp_quasiMeasurePreserving hq).const_mul _, ?_⟩
  set σ : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.smul₀ c hc with hσ
  have h1 : (volume : Measure (ι → ℝ)).map σ =
      ENNReal.ofReal |(c ^ Fintype.card ι)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) hc
    rwa [Module.finrank_fintype_fun_eq_card] at this
  rw [show (fun ω ↦ c • Y ω) = σ ∘ Y from rfl, ← Measure.map_map σ.measurable hY, h.map_eq]
  ext s hs
  rw [Measure.map_apply σ.measurable hs, withDensity_apply _ (σ.measurable hs),
    withDensity_apply _ hs]
  have h2 : ∫⁻ y in s, ENNReal.ofReal (p (c⁻¹ • y)) ∂(volume.map σ) =
      ∫⁻ x in σ ⁻¹' s, ENNReal.ofReal (p x) := by
    rw [σ.restrict_map, lintegral_map_equiv]
    refine lintegral_congr fun x ↦ ?_
    simp [hσ, smul_smul, inv_mul_cancel₀ hc]
  rw [← h2, h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul'' _ hpm.restrict]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _)]

end InformationTheory
