module

public import Mathlib
public import InformationTheory.Ensembles.Density

/-! # Bounded densities

A random variable whose law is at most a multiple of a measure `ν`, and whose values are in a set of
finite measure, has a density with respect to `ν`, whose entropy is finite. -/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace InformationTheory

theorem exists_isDensityOf_of_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure E} [SigmaFinite ν] {Y : Ω → E}
    (hY : Measurable Y) {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : P.map Y ≤ C • ν) {K : Set E}
    (hK : MeasurableSet K) (hνK : ν K ≠ ⊤) (hYK : ∀ᵐ ω ∂P, Y ω ∈ K) :
    ∃ f : E → ℝ, IsDensityOf f Y P ν ∧ Integrable (fun x ↦ negMulLog (f x)) ν := by
  have hac : P.map Y ≪ ν := (Measure.absolutelyContinuous_of_le h).trans
    Measure.smul_absolutelyContinuous
  set r := (P.map Y).rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have h1 : r ≤ᵐ[ν] fun _ ↦ C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun s hs _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact h s
  have h2 : ∀ᵐ x ∂ν, x ∉ K → r x = 0 := by
    have h3 : ∫⁻ x in Kᶜ, r x ∂ν = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, Measure.map_apply hY hK.compl]
      exact hYK
    exact (ae_restrict_iff' hK.compl).1 ((lintegral_eq_zero_iff hrm).1 h3)
  refine ⟨fun x ↦ (r x).toReal, ⟨fun _ ↦ ENNReal.toReal_nonneg, hrm.ennreal_toReal.aemeasurable,
      ?_⟩,
    ?_⟩
  · rw [withDensity_congr_ae (g := r), Measure.withDensity_rnDeriv_eq _ _ hac]
    filter_upwards [h1] with x hx
    exact ENNReal.ofReal_toReal (hx.trans_lt hC.lt_top).ne
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C.toReal)).exists_bound_of_continuousOn
      continuous_negMulLog.continuousOn
    refine Integrable.mono' (g := K.indicator fun _ ↦ B)
      ((integrable_indicator_iff hK).2 (integrableOn_const hνK))
      (continuous_negMulLog.measurable.comp hrm.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [h1, h2] with x hx hx'
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      exact hB _ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hC hx⟩
    · rw [Set.indicator_of_notMem hxK, hx' hxK]
      simp

end InformationTheory
