module

public import Rissanen1978.Basic.InformationTheory.Truncation

/-! # Models with many parameters

Without a cost for the parameters, the first term of the length (3.3) can be brought as near to the
entropy as one likes, by models with more and more parameters. An example is the model whose density
is constant on each cell of length `ε`, with the probabilities of the cells as parameters. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory

namespace Rissanen1978

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : Ω → ℝ} {p : ℝ → ℝ}

/-- The density that is constant on the cells of length `ε` around the multiples of `ε`, with the
probabilities that the values of `z` have there. -/
noncomputable def histogram (ε : ℝ) (z : Ω → ℝ) (P : Measure Ω) (y : ℝ) : ℝ :=
  (P.map fun ω ↦ round (z ω / ε)).real {round (y / ε)} / ε

variable [IsProbabilityMeasure P]

theorem isProbDensity_histogram (hz : Measurable z) {ε : ℝ} (hε : 0 < ε) :
    IsProbDensity (histogram ε z P) volume := by
  have hm : Measurable fun ω ↦ round (z ω / ε) := (measurable_round_div ε).comp hz
  have : IsProbabilityMeasure (P.map fun ω ↦ round (z ω / ε)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  set μ := P.map fun ω ↦ round (z ω / ε) with hμ
  set F : (Unit → ℤ) → ℝ := fun k ↦ μ.real {k ()} / ε with hF
  have h1 : HasSum F (1 / ε) := by
    have h2 := (hasSum_measureReal_singleton μ).div_const ε
    exact (Equiv.funUnique Unit ℤ).hasSum_iff.2 h2
  have h3 : (fun y : Unit → ℝ ↦ F (truncate ε y)) = fun y ↦ histogram ε z P (y ()) := rfl
  have h4 := (integrable_comp_truncate hε F).2 h1.summable
  have h5 := hasSum_comp_truncate hε h4
  rw [h3] at h4 h5
  refine ⟨fun y ↦ div_nonneg measureReal_nonneg hε.le, integrable_unit.1 h4, ?_⟩
  rw [integral_unit (histogram ε z P)] at h5
  refine h5.unique ?_
  have h6 := h1.mul_left ε
  rw [mul_one_div_cancel hε.ne'] at h6
  simpa using h6

/-- **The first term of the length for models with more parameters** (`rem:overfit`). Let the noise
have the density `p`, with the entropy `h(p)`, and let the model be a histogram, whose parameters
are the probabilities of the cells of length `ε`; for bounded noise they are finite in number. The
mean `-∫ p log q_ε` of the first term of (3.3) is, up to the constant `-log` of the precision, at
least the entropy `h(p)` by (2.1), and it tends to `h(p)` as the number of parameters increases,
`ε → 0`. -/
theorem histogram_limit (hz : Measurable z) (hp : IsDensityOf p z P volume)
    (hpi : Integrable fun x ↦ negMulLog (p x))
    (hfin : FiniteLawEntropy (P.map fun ω ↦ round (z ω))) :
    (∀ ε > 0, diffEntropy p ≤ -∫ y, p y * log (histogram ε z P y)) ∧
      Tendsto (fun ε ↦ -∫ y, p y * log (histogram ε z P y)) (𝓝[>] 0) (𝓝 (diffEntropy p)) ∧
      ∀ C : ℝ, (∀ ω, |z ω| ≤ C) → ∀ ε > 0,
        {k | (P.map fun ω ↦ round (z ω / ε)).real {k} ≠ 0}.Finite := by
  have h1 : ∀ ε > 0, -∫ y, p y * log (histogram ε z P y) = truncatedEntropy₁ ε z P + log ε := by
    intro ε hε
    have hm : Measurable fun ω ↦ round (z ω / ε) := (measurable_round_div ε).comp hz
    have : IsProbabilityMeasure (P.map fun ω ↦ round (z ω / ε)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have hfε := hp.finiteLawEntropy_round hz hfin hε
    set μ := P.map fun ω ↦ round (z ω / ε) with hμ
    have hi := (finiteLawEntropy_iff μ).1 hfε
    have hq : Measurable fun y ↦ log (histogram ε z P y) :=
      (measurable_of_countable fun k : ℤ ↦ log (μ.real {k} / ε)).comp (measurable_round_div ε)
    have h2 : ∫ ω, log (histogram ε z P (z ω)) ∂P = ∫ k, log (μ.real {k} / ε) ∂μ := by
      rw [hμ, integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      rfl
    have h3 : ∫ k, log (μ.real {k} / ε) ∂μ = ∫ k, (log (μ.real {k}) - log ε) ∂μ := by
      refine integral_congr_ae ?_
      have h4 : ∀ᵐ k ∂μ, μ.real {k} ≠ 0 := by
        rw [ae_iff_of_countable]
        exact fun k hk ↦ by rwa [measureReal_def, ENNReal.toReal_ne_zero,
          and_iff_left (measure_ne_top _ _)]
      filter_upwards [h4] with k hk
      rw [log_div hk hε.ne']
    rw [← hp.integral_comp hz hq.aemeasurable, h2, h3, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, truncatedEntropy₁, lawEntropy_eq_integral hfε]
    ring
  refine ⟨fun ε hε ↦ ?_, ?_, fun C hC ε hε ↦ ?_⟩
  · rw [h1 ε hε]
    exact hp.diffEntropy_le_truncatedEntropy₁ hz hfin hpi hε
  · refine (hp.tendsto_truncatedEntropy₁ hz hfin hpi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (h1 ε hε).symm
  · have hm : Measurable fun ω ↦ round (z ω / ε) := (measurable_round_div ε).comp hz
    refine (Set.finite_Icc (-⌈C / ε + 1⌉) ⌈C / ε + 1⌉).subset fun k hk ↦ ?_
    have hk' : (P.map fun ω ↦ round (z ω / ε)).real {k} ≠ 0 := hk
    rw [map_measureReal_apply hm (measurableSet_singleton k)] at hk'
    obtain ⟨ω, hω⟩ := Set.ne_empty_iff_nonempty.1
      fun h : (fun ω ↦ round (z ω / ε)) ⁻¹' {k} = ∅ ↦ hk' (by rw [h, measureReal_empty])
    have h2 : round (z ω / ε) = k := hω
    have h3 := abs_le.1 (abs_sub_round (z ω / ε))
    have h4 : |z ω / ε| ≤ C / ε := by
      rw [abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right (hC ω) hε.le
    have h5 := abs_le.1 h4
    have h6 := Int.le_ceil (C / ε + 1)
    rw [h2] at h3
    constructor
    · have : (-⌈C / ε + 1⌉ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ⌈C / ε + 1⌉ := by linarith
      exact_mod_cast this

end Rissanen1978
