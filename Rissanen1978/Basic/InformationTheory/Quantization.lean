module

public import Rissanen1978.Basic.InformationTheory.LogLipschitz
public import InformationTheory.Differential.Basic

/-! # The entropy of truncated variables

Let a random vector of `ℝ^N` have the density `f`, of finite entropy `h(f) = -∫ f log f`, and let
its components be rounded to the nearest multiples of `ε`. If the entropy of the vector rounded to
integers is finite, then the entropy `H_ε` of the rounded vector is finite for every `ε > 0`,
`H_ε + N log ε ≥ h(f)`, and `H_ε + N log ε → h(f)` as `ε → 0`.

This is a theorem of A. Rényi, On the dimension and entropy of probability distributions, Acta Math.
Acad. Sci. Hungar. 10 (1959) 193-215. The proof here is another one: the inequality is Jensen's (in
the form of the tangent line inequality for `t log t`), and the limit follows from Lebesgue's
differentiation theorem and Fatou's lemma, applied to the nonnegative integrand
`f log (f / g) - f + g` of the relative entropy with respect to a function `g` whose logarithm is
Lipschitz (`latticeMixture`).

## Main definitions

* `InformationTheory.truncate ε x`: the integers `round (xᵢ / ε)`, so that the numbers `xᵢ` are
  written as multiples of `ε` with errors at most `ε / 2`.
* `InformationTheory.densityLaw f`: the law with density `f`.

## Main results

* `InformationTheory.finiteLawEntropy_truncate`,
  `InformationTheory.diffEntropy_le_lawEntropy_truncate`
* `InformationTheory.tendsto_lawEntropy_truncate`
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace InformationTheory

variable {ι : Type*} [Fintype ι]

/-! ### Truncation -/

/-- The numbers `xᵢ` truncated to the precision `±ε/2`: the integers `kᵢ` for which `ε kᵢ` is the
multiple of `ε` nearest to `xᵢ`. -/
noncomputable def truncate (ε : ℝ) (x : ι → ℝ) : ι → ℤ :=
  fun i ↦ round (x i / ε)

omit [Fintype ι] in
theorem measurable_truncate (ε : ℝ) : Measurable (truncate ε : (ι → ℝ) → ι → ℤ) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [truncate, round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

omit [Fintype ι] in
/-- The truncated numbers differ from the given ones by at most `ε / 2`. -/
theorem abs_sub_mul_truncate_le {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    |x i - ε * truncate ε x i| ≤ ε / 2 := by
  have h := abs_sub_round (x i / ε)
  have h1 : x i - ε * truncate ε x i = ε * (x i / ε - round (x i / ε)) := by
    rw [truncate]; field_simp
  rw [h1, abs_mul, abs_of_pos hε]
  nlinarith

omit [Fintype ι] in
theorem truncate_preimage_singleton {ε : ℝ} (hε : 0 < ε) (k : ι → ℤ) :
    truncate ε ⁻¹' {k} = Set.pi Set.univ fun i ↦ Set.Ico (ε * k i - ε / 2) (ε * k i + ε / 2) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, truncate, round_eq,
    Int.floor_eq_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  refine forall_congr' fun i ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩
  · constructor
    · have := mul_le_mul_of_nonneg_left h1 hε.le
      have h3 : ε * (x i / ε + 1 / 2) = x i + ε / 2 := by field_simp
      linarith
    · have := mul_lt_mul_of_pos_left h2 hε
      have h3 : ε * (x i / ε + 1 / 2) = x i + ε / 2 := by field_simp
      linarith
  · constructor
    · refine le_of_mul_le_mul_left ?_ hε
      have h3 : ε * (x i / ε + 1 / 2) = x i + ε / 2 := by field_simp
      linarith
    · refine lt_of_mul_lt_mul_left ?_ hε.le
      have h3 : ε * (x i / ε + 1 / 2) = x i + ε / 2 := by field_simp
      linarith

theorem volume_truncate_preimage {ε : ℝ} (hε : 0 < ε) (k : ι → ℤ) :
    volume (truncate ε ⁻¹' {k}) = ENNReal.ofReal (ε ^ Fintype.card ι) := by
  rw [truncate_preimage_singleton hε, Real.volume_pi_Ico]
  have h : ∀ i, ε * (k i : ℝ) + ε / 2 - (ε * k i - ε / 2) = ε := fun i ↦ by ring
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hε.le]

/-- The cell of `k` is, up to a null set, a closed ball in the maximum norm. -/
theorem truncate_preimage_ae_eq_closedBall {ε : ℝ} (hε : 0 < ε) (k : ι → ℤ) :
    truncate ε ⁻¹' {k} =ᵐ[volume] Metric.closedBall (fun i ↦ ε * (k i : ℝ)) (ε / 2) := by
  rw [truncate_preimage_singleton hε, closedBall_pi _ (by positivity)]
  simp_rw [Real.closedBall_eq_Icc]
  rw [Set.pi_univ_Icc]
  exact Measure.univ_pi_Ico_ae_eq_Icc

/-! ### The law with a density -/

/-- The law on `ℝ^N` with density `f`. -/
noncomputable def densityLaw (f : (ι → ℝ) → ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x)

section

variable {f : (ι → ℝ) → ℝ} (hf : IsProbDensity f)
include hf

theorem IsProbDensity.aemeasurable_ofReal : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
  hf.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal

theorem isProbabilityMeasure_densityLaw : IsProbabilityMeasure (densityLaw f) := by
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (ae_of_all _ hf.1), hf.2.2, ENNReal.ofReal_one]

theorem densityLaw_real_apply {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (densityLaw f).real s = ∫ x in s, f x := by
  rw [measureReal_def, densityLaw, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1.integrableOn (ae_of_all _ hf.1),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf.1 x)]

theorem integrable_densityLaw_iff {u : (ι → ℝ) → ℝ} :
    Integrable u (densityLaw f) ↔ Integrable (fun x ↦ f x * u x) := by
  rw [densityLaw, integrable_withDensity_iff_integrable_smul₀' (hf.aemeasurable_ofReal)
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hf.1 x), smul_eq_mul]

theorem integral_densityLaw (u : (ι → ℝ) → ℝ) :
    ∫ x, u x ∂densityLaw f = ∫ x, f x * u x := by
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable_ofReal
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hf.1 x), smul_eq_mul]

theorem ae_densityLaw_iff {p : (ι → ℝ) → Prop} :
    (∀ᵐ x ∂densityLaw f, p x) ↔ ∀ᵐ x, f x ≠ 0 → p x := by
  rw [densityLaw, ae_withDensity_iff' hf.aemeasurable_ofReal]
  refine eventually_congr (ae_of_all _ fun x ↦ ?_)
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, (hf.1 x).lt_iff_ne', ne_eq]

end

/-! ### Cells -/

/-- The probability of the cell of `k`. -/
noncomputable def cellProb (f : (ι → ℝ) → ℝ) (ε : ℝ) (k : ι → ℤ) : ℝ :=
  ((densityLaw f).map (truncate ε)).real {k}

section

variable {f : (ι → ℝ) → ℝ} (hf : IsProbDensity f) {ε : ℝ} (hε : 0 < ε)
include hf

theorem isProbabilityMeasure_map_truncate (ε : ℝ) :
    IsProbabilityMeasure ((densityLaw f).map (truncate ε)) :=
  have := isProbabilityMeasure_densityLaw hf
  (Measure.isProbabilityMeasure_map_iff (measurable_truncate ε).aemeasurable).2 this

omit hf in
theorem cellProb_nonneg (f : (ι → ℝ) → ℝ) (ε : ℝ) (k : ι → ℤ) : 0 ≤ cellProb f ε k :=
    measureReal_nonneg

theorem cellProb_le_one (ε : ℝ) (k : ι → ℤ) : cellProb f ε k ≤ 1 :=
  have := isProbabilityMeasure_map_truncate hf ε
  measureReal_le_one

theorem hasSum_cellProb (ε : ℝ) : HasSum (cellProb f ε) 1 :=
  have := isProbabilityMeasure_map_truncate hf ε
  hasSum_measureReal_singleton _

theorem cellProb_eq_integral (ε : ℝ) (k : ι → ℤ) :
    cellProb f ε k = ∫ x in truncate ε ⁻¹' {k}, f x := by
  rw [cellProb, map_measureReal_apply (measurable_truncate ε) (measurableSet_singleton k),
    densityLaw_real_apply hf ((measurable_truncate ε) (measurableSet_singleton k))]

/-- Almost every point where `f ≠ 0` lies in a cell of positive probability. -/
theorem ae_cellProb_ne_zero (ε : ℝ) :
    ∀ᵐ x ∂densityLaw f, cellProb f ε (truncate ε x) ≠ 0 := by
  have := isProbabilityMeasure_map_truncate hf ε
  have h : ∀ᵐ k ∂(densityLaw f).map (truncate ε), cellProb f ε k ≠ 0 := by
    rw [ae_iff_of_countable]
    intro k hk
    rw [cellProb, measureReal_def]
    exact (ENNReal.toReal_pos hk (measure_ne_top _ _)).ne'
  exact ae_of_ae_map (measurable_truncate ε).aemeasurable h

theorem integrable_comp_truncate_densityLaw (F : (ι → ℤ) → ℝ) :
    Integrable (fun x ↦ F (truncate ε x)) (densityLaw f) ↔
      Summable fun k ↦ cellProb f ε k * F k := by
  have := isProbabilityMeasure_map_truncate hf ε
  have h := integrable_iff_summable_measureReal (μ := (densityLaw f).map (truncate ε))
    (fun k ↦ measure_ne_top _ _) (F := F)
  rw [integrable_map_measure (measurable_of_countable F).aestronglyMeasurable
    (measurable_truncate ε).aemeasurable] at h
  exact h

theorem hasSum_comp_truncate_densityLaw {F : (ι → ℤ) → ℝ}
    (hF : Integrable (fun x ↦ F (truncate ε x)) (densityLaw f)) :
    HasSum (fun k ↦ cellProb f ε k * F k) (∫ x, F (truncate ε x) ∂densityLaw f) := by
  have := isProbabilityMeasure_map_truncate hf ε
  have hm := (measurable_of_countable F).aestronglyMeasurable (μ := (densityLaw f).map (truncate ε))
  have h1 := hasSum_integral_measureReal (μ := (densityLaw f).map (truncate ε))
    (fun k ↦ measure_ne_top _ _)
    ((integrable_map_measure hm (measurable_truncate ε).aemeasurable).2 hF)
  rwa [integral_map (measurable_truncate ε).aemeasurable hm] at h1

include hε

omit hf in
theorem map_truncate_volume_singleton (k : ι → ℤ) :
    ((volume : Measure (ι → ℝ)).map (truncate ε)) {k} = ENNReal.ofReal (ε ^ Fintype.card ι) := by
  rw [Measure.map_apply (measurable_truncate ε) (measurableSet_singleton k),
    volume_truncate_preimage hε]

omit hf in
theorem integrable_comp_truncate (F : (ι → ℤ) → ℝ) :
    Integrable (fun x : ι → ℝ ↦ F (truncate ε x)) ↔ Summable F := by
  have h1 := integrable_iff_summable_measureReal (μ := (volume : Measure (ι → ℝ)).map (truncate ε))
    (fun k ↦ by rw [map_truncate_volume_singleton hε]; exact ENNReal.ofReal_ne_top) (F := F)
  rw [integrable_map_measure (measurable_of_countable F).aestronglyMeasurable
    (measurable_truncate ε).aemeasurable] at h1
  change Integrable (F ∘ truncate ε) ↔ _
  rw [h1]
  simp_rw [measureReal_def, map_truncate_volume_singleton hε,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _)]
  exact summable_mul_left_iff (pow_pos hε _).ne'

omit hf in
theorem hasSum_comp_truncate {F : (ι → ℤ) → ℝ} (hF : Integrable fun x : ι → ℝ ↦ F (truncate ε x)) :
    HasSum (fun k ↦ ε ^ Fintype.card ι * F k) (∫ x : ι → ℝ, F (truncate ε x)) := by
  have hm := (measurable_of_countable F).aestronglyMeasurable
    (μ := (volume : Measure (ι → ℝ)).map (truncate ε))
  have h1 := hasSum_integral_measureReal (μ := (volume : Measure (ι → ℝ)).map (truncate ε))
    (fun k ↦ by rw [map_truncate_volume_singleton hε]; exact ENNReal.ofReal_ne_top)
    ((integrable_map_measure hm (measurable_truncate ε).aemeasurable).2 hF)
  rw [integral_map (measurable_truncate ε).aemeasurable hm] at h1
  simpa only [measureReal_def, map_truncate_volume_singleton hε,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _)] using h1

/-- The mean of `f` over the cell of `k`. -/
theorem average_cell (k : ι → ℤ) :
    ⨍ x in Metric.closedBall (fun i ↦ ε * (k i : ℝ)) (ε / 2), f x =
      cellProb f ε k / ε ^ Fintype.card ι := by
  have h := truncate_preimage_ae_eq_closedBall hε k
  rw [setAverage_eq, ← setIntegral_congr_set h, ← measureReal_congr h, measureReal_def,
    volume_truncate_preimage hε, ENNReal.toReal_ofReal (pow_nonneg hε.le _), smul_eq_mul,
    cellProb_eq_integral hf, inv_mul_eq_div]

end

/-- **Lebesgue's differentiation theorem on the cells**: the mean of `f` over the cell of `x` tends
to `f(x)` as `ε → 0`, for almost all `x`. -/
theorem ae_tendsto_cellMean {f : (ι → ℝ) → ℝ} (hf : IsProbDensity f) :
    ∀ᵐ x, Tendsto (fun ε ↦ cellProb f ε (truncate ε x) / ε ^ Fintype.card ι) (𝓝[>] 0)
      (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume)
    hf.2.1.locallyIntegrable 1] with x hx
  have h1 := hx (l := 𝓝[>] (0 : ℝ)) (fun ε i ↦ ε * (truncate ε x i : ℝ)) (fun ε ↦ ε / 2) (by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact half_pos (Set.mem_Ioi.1 hε))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : (0 : ℝ) < ε := hε
      rw [one_mul, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i ↦ abs_sub_mul_truncate_le hε x i)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact average_cell hf hε _

/-! ### The comparison function -/

/-- When the entropy of the vector rounded to integers is finite, there is a function `l` on `ℝ^N`,
Lipschitz for the norm `∑ᵢ |xᵢ|`, whose exponential is integrable and which is integrable for the
law of density `f`. -/
theorem exists_lipschitz_comparison {f : (ι → ℝ) → ℝ} (hf : IsProbDensity f)
    (h1 : FiniteLawEntropy ((densityLaw f).map (truncate 1))) :
    ∃ l : (ι → ℝ) → ℝ, Continuous l ∧ (∀ x y, |l x - l y| ≤ ∑ i, |x i - y i|) ∧
      Integrable (fun x ↦ exp (l x)) ∧ Integrable l (densityLaw f) := by
  have hprob := isProbabilityMeasure_map_truncate hf 1
  have hprob' := isProbabilityMeasure_densityLaw hf
  have hP := cellProb_nonneg f 1
  have hP1 := hasSum_cellProb hf 1
  have hc := continuous_log_latticeMixture hP hP1
  refine ⟨fun x ↦ log (latticeMixture (cellProb f 1) x), hc,
    abs_log_latticeMixture_sub_le hP hP1, ?_, ?_⟩
  · refine (integrable_latticeMixture hP hP1).congr (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [exp_log (latticeMixture_pos hP hP1 x)]
  · have h2 : Integrable (fun x ↦ log (cellProb f 1 (truncate 1 x))) (densityLaw f) :=
      (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_truncate 1).aemeasurable).1 ((finiteLawEntropy_iff _).1 h1)
    refine (h2.neg.add (integrable_const (Fintype.card ι / 2 : ℝ))).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_cellProb_ne_zero hf 1] with x hx
    have h3 : 0 < cellProb f 1 (truncate 1 x) := (hP _).lt_of_ne hx.symm
    have h4 := log_le_log (by positivity) (le_latticeMixture hP hP1 (truncate 1 x) x)
    rw [log_mul h3.ne' (exp_ne_zero _), log_exp] at h4
    have h5 : ∑ i, |x i - truncate 1 x i| ≤ Fintype.card ι / 2 := by
      calc ∑ i, |x i - truncate 1 x i| ≤ ∑ _i : ι, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by simpa using abs_sub_mul_truncate_le one_pos x i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h6 := log_nonpos (latticeMixture_pos hP hP1 x).le (latticeMixture_le_one hP hP1 x)
    rw [Real.norm_eq_abs, abs_of_nonpos h6]
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith

/-! ### The theorem -/

section Main

variable {f : (ι → ℝ) → ℝ} (hf : IsProbDensity f)
  (h1 : FiniteLawEntropy ((densityLaw f).map (truncate 1)))
include hf

omit hf in
/-- The distance from a point to the center of its cell. -/
theorem sum_abs_sub_center_le {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    ∑ i, |x i - ε * truncate ε x i| ≤ Fintype.card ι * ε / 2 := by
  calc ∑ i, |x i - ε * truncate ε x i| ≤ ∑ _i : ι, ε / 2 :=
        Finset.sum_le_sum fun i _ ↦ abs_sub_mul_truncate_le hε x i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit hf in
/-- The entropy term of a cell of volume `v` in terms of the mean density over the cell. -/
theorem negMulLog_cell {v P : ℝ} (hv : 0 < v) (hP : 0 ≤ P) :
    negMulLog P = v * negMulLog (P / v) - P * log v := by
  rcases hP.eq_or_lt with rfl | hP
  · simp
  · rw [negMulLog, negMulLog, log_div hP.ne' hv.ne']
    field_simp
    ring

/-- The entropy of the truncated vector is finite, and the sum of the nonnegative terms
`a log (a / b) - a + b` over the cells, with `a` the mean of `f` over the cell and `b` the
exponential of `l` at its center, in terms of it. -/
theorem hasSum_cells {l : (ι → ℝ) → ℝ}
    (hl : ∀ x y, |l x - l y| ≤ ∑ i, |x i - y i|)
    (hg : Integrable fun x ↦ exp (l x)) (hlf : Integrable l (densityLaw f)) {ε : ℝ} (hε : 0 < ε) :
    FiniteLawEntropy ((densityLaw f).map (truncate ε)) ∧
      Integrable (fun x ↦ l fun i ↦ ε * truncate ε x i) (densityLaw f) ∧
      Integrable (fun x : ι → ℝ ↦ exp (l fun i ↦ ε * truncate ε x i)) ∧
      Integrable (fun x : ι → ℝ ↦ -negMulLog (cellProb f ε (truncate ε x) / ε ^ Fintype.card ι) -
        cellProb f ε (truncate ε x) / ε ^ Fintype.card ι * l (fun i ↦ ε * truncate ε x i) -
        cellProb f ε (truncate ε x) / ε ^ Fintype.card ι + exp (l fun i ↦ ε * truncate ε x i)) ∧
      ∫ x : ι → ℝ, (-negMulLog (cellProb f ε (truncate ε x) / ε ^ Fintype.card ι) -
        cellProb f ε (truncate ε x) / ε ^ Fintype.card ι * l (fun i ↦ ε * truncate ε x i) -
        cellProb f ε (truncate ε x) / ε ^ Fintype.card ι + exp (l fun i ↦ ε * truncate ε x i)) =
      -(lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε) -
        ∫ x, l (fun i ↦ ε * truncate ε x i) ∂densityLaw f - 1 +
        ∫ x : ι → ℝ, exp (l fun i ↦ ε * truncate ε x i) := by
  have hprob := isProbabilityMeasure_densityLaw hf
  set v := ε ^ Fintype.card ι with hvdef
  have hv : 0 < v := pow_pos hε _
  set r : (ι → ℤ) → ι → ℝ := fun k i ↦ ε * k i with hr
  set P := cellProb f ε with hPdef
  have hP0 : ∀ k, 0 ≤ P k := cellProb_nonneg f ε
  have hP1 : HasSum P 1 := hasSum_cellProb hf ε
  have hclose : ∀ x, |l (r (truncate ε x)) - l x| ≤ Fintype.card ι * ε / 2 := fun x ↦ by
    rw [abs_sub_comm]
    exact (hl _ _).trans (sum_abs_sub_center_le hε x)
  have hrm : ∀ {μ : Measure (ι → ℝ)} (F : (ι → ℤ) → ℝ),
      AEStronglyMeasurable (fun x ↦ F (truncate ε x)) μ := fun F ↦
    ((measurable_of_countable F).comp (measurable_truncate ε)).aestronglyMeasurable
  have I1 : Integrable (fun x ↦ l (r (truncate ε x))) (densityLaw f) := by
    refine (hlf.abs.add (integrable_const (Fintype.card ι * ε / 2))).mono' (hrm fun k ↦ l (r k)) ?_
    refine ae_of_all _ fun x ↦ ?_
    have h2 := hclose x
    have h3 := abs_sub_abs_le_abs_sub (l (r (truncate ε x))) (l x)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  have I2 : Integrable fun x : ι → ℝ ↦ exp (l (r (truncate ε x))) := by
    refine (hg.const_mul (exp (Fintype.card ι * ε / 2))).mono' (hrm fun k ↦ exp (l (r k))) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    exact exp_le_exp.2 (by linarith [(abs_le.1 (hclose x)).2])
  have hlogv : log v = Fintype.card ι * log ε := by rw [hvdef, log_pow]
  have S1 : HasSum (fun k ↦ P k * l (r k)) (∫ x, l (r (truncate ε x)) ∂densityLaw f) :=
    hasSum_comp_truncate_densityLaw hf (F := fun k ↦ l (r k)) I1
  have S2 : HasSum (fun k ↦ v * exp (l (r k))) (∫ x : ι → ℝ, exp (l (r (truncate ε x)))) :=
    hasSum_comp_truncate hε (F := fun k ↦ exp (l (r k))) I2
  -- the nonnegative terms
  have hE : ∀ k, 0 ≤ -negMulLog (P k / v) - P k / v * l (r k) - P k / v + exp (l (r k)) :=
      fun k ↦ by
    have := negMulLog_add_mul_log_le (a := P k / v) (b := exp (l (r k)))
      (div_nonneg (hP0 k) hv.le) (exp_pos _).le fun h ↦ absurd h (exp_ne_zero _)
    rw [log_exp] at this
    linarith
  have hfin : FiniteLawEntropy ((densityLaw f).map (truncate ε)) := by
    have hsum : Summable fun k ↦ v * exp (l (r k)) - P k - P k * l (r k) - P k * log v :=
      ((S2.summable.sub hP1.summable).sub S1.summable).sub (hP1.summable.mul_right _)
    refine Summable.of_nonneg_of_le (fun k ↦ negMulLog_nonneg (hP0 k) (cellProb_le_one hf ε k))
      (fun k ↦ ?_) hsum
    change negMulLog (P k) ≤ _
    rw [negMulLog_cell hv (hP0 k)]
    have h2 := mul_nonneg hv.le (hE k)
    have h3 : v * (-negMulLog (P k / v) - P k / v * l (r k) - P k / v + exp (l (r k))) =
        -(v * negMulLog (P k / v)) - P k * l (r k) - P k + v * exp (l (r k)) := by
      field_simp
    linarith
  have S3 : HasSum (fun k ↦ v * (-negMulLog (P k / v) - P k / v * l (r k) - P k / v +
      exp (l (r k)))) (-(lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε) -
        ∫ x, l (r (truncate ε x)) ∂densityLaw f - 1 + ∫ x : ι → ℝ, exp (l (r (truncate ε x)))) := by
    have hH : HasSum (fun k ↦ negMulLog (P k)) (lawEntropy ((densityLaw f).map (truncate ε))) :=
      hfin.hasSum
    have h2 := (((hH.add (hP1.mul_right (log v))).neg.sub S1).sub hP1).add S2
    rw [one_mul, hlogv] at h2
    refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr h2
    rw [negMulLog_cell hv (hP0 k), hlogv]
    field_simp
    ring
  have I3 : Integrable fun x : ι → ℝ ↦ -negMulLog (P (truncate ε x) / v) -
      P (truncate ε x) / v * l (r (truncate ε x)) - P (truncate ε x) / v +
        exp (l (r (truncate ε x))) := by
    refine (integrable_comp_truncate hε fun k ↦ -negMulLog (P k / v) - P k / v * l (r k) - P k / v +
      exp (l (r k))).2 ?_
    exact (summable_mul_left_iff hv.ne').1 S3.summable
  have S4 := hasSum_comp_truncate hε (F := fun k ↦ -negMulLog (P k / v) - P k / v * l (r k) -
    P k / v + exp (l (r k))) I3
  exact ⟨hfin, I1, I2, I3, S4.unique S3⟩

include h1

/-- **The entropy of truncated variables is finite** for every precision when it is for the
precision `1`. -/
theorem finiteLawEntropy_truncate {ε : ℝ} (hε : 0 < ε) :
    FiniteLawEntropy ((densityLaw f).map (truncate ε)) := by
  obtain ⟨l, hlc, hl, hg, hlf⟩ := exists_lipschitz_comparison hf h1
  exact (hasSum_cells hf hl hg hlf hε).1

/-- **Truncation and entropy**: `h(f) ≤ H_ε + N log ε`, by Jensen's inequality on each cell. -/
theorem diffEntropy_le_lawEntropy_truncate (hh : Integrable fun x ↦ negMulLog (f x)) {ε : ℝ}
    (hε : 0 < ε) :
    diffEntropy f ≤ lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε := by
  have hfin := finiteLawEntropy_truncate hf h1 hε
  set v := ε ^ Fintype.card ι with hvdef
  have hv : 0 < v := pow_pos hε _
  set P := cellProb f ε with hPdef
  have hP0 : ∀ k, 0 ≤ P k := cellProb_nonneg f ε
  have hP1 : HasSum P 1 := hasSum_cellProb hf ε
  have hH : HasSum (fun k ↦ negMulLog (P k)) (lawEntropy ((densityLaw f).map (truncate ε))) :=
    hfin.hasSum
  have hlogv : log v = Fintype.card ι * log ε := by rw [hvdef, log_pow]
  -- the integral of the logarithm of the mean
  have S1 : HasSum (fun k ↦ P k * log (P k / v))
      (-(lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε)) := by
    have h2 := (hH.add (hP1.mul_right (log v))).neg
    rw [one_mul, hlogv] at h2
    refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr h2
    rcases (hP0 k).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [log_div h0.ne' hv.ne', negMulLog, hlogv]; ring
  have I1 : Integrable (fun x ↦ log (P (truncate ε x) / v)) (densityLaw f) :=
    (integrable_comp_truncate_densityLaw hf fun k ↦ log (P k / v)).2 S1.summable
  have E1 := (hasSum_comp_truncate_densityLaw hf I1).unique S1
  rw [integral_densityLaw hf] at E1
  have I1' := (integrable_densityLaw_iff hf).1 I1
  have I2 : Integrable fun x : ι → ℝ ↦ P (truncate ε x) / v :=
    (integrable_comp_truncate hε fun k ↦ P k / v).2 (hP1.summable.div_const v)
  have E2 : ∫ x : ι → ℝ, P (truncate ε x) / v = 1 := by
    refine (hasSum_comp_truncate hε (F := fun k ↦ P k / v) I2).unique ?_
    refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr hP1
    rw [← hvdef]
    field_simp
  have I3 : Integrable fun x : ι → ℝ ↦ P (truncate ε x) / v - f x := I2.sub hf.2.1
  have key : diffEntropy f ≤
      ∫ x, (P (truncate ε x) / v - f x - f x * log (P (truncate ε x) / v)) := by
    refine integral_mono_ae hh (I3.sub I1') ?_
    filter_upwards [(ae_densityLaw_iff hf).1 (ae_cellProb_ne_zero hf ε)] with x hx
    have h2 := negMulLog_add_mul_log_le (a := f x) (b := P (truncate ε x) / v) (hf.1 x)
      (div_nonneg (hP0 _) hv.le) fun h3 ↦ by
        by_contra h4
        exact hx h4 ((div_eq_zero_iff.1 h3).resolve_right hv.ne')
    linarith
  rw [integral_sub I3 I1', integral_sub I2 hf.2.1, E1, E2, hf.2.2] at key
  linarith

/-- **Rényi's theorem on the entropy of truncated variables**: `H_ε + N log ε → h(f)` as `ε → 0`,
for a random vector of `ℝ^N` whose density has the finite entropy `h(f)`, when the entropy of the
vector rounded to integers is finite. -/
theorem tendsto_lawEntropy_truncate (hh : Integrable fun x ↦ negMulLog (f x)) :
    Tendsto (fun ε ↦ lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε)
      (𝓝[>] 0) (𝓝 (diffEntropy f)) := by
  obtain ⟨l, hlc, hl, hg, hlf⟩ := exists_lipschitz_comparison hf h1
  have hprob := isProbabilityMeasure_densityLaw hf
  set c : ℝ → ℝ := fun ε ↦ Fintype.card ι * ε / 2 with hc
  have hc0 : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have : Continuous c := by fun_prop
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hc] using h2
  have hclose : ∀ {ε : ℝ}, 0 < ε → ∀ x : ι → ℝ, |l (fun i ↦ ε * truncate ε x i) - l x| ≤ c ε :=
    fun hε x ↦ by
      rw [abs_sub_comm]
      exact (hl _ _).trans (sum_abs_sub_center_le hε x)
  -- the limits of the two integrals
  have L1 : Tendsto (fun ε ↦ ∫ x, l (fun i ↦ ε * truncate ε x i) ∂densityLaw f) (𝓝[>] 0)
      (𝓝 (∫ x, l x ∂densityLaw f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hc0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨-, I1, -⟩ := hasSum_cells hf hl hg hlf hε
    rw [← integral_sub I1 hlf]
    refine (norm_integral_le_of_norm_le_const (C := c ε) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · exact hclose hε x
    · simp
  have L2 : Tendsto (fun ε ↦ ∫ x : ι → ℝ, exp (l fun i ↦ ε * truncate ε x i)) (𝓝[>] 0)
      (𝓝 (∫ x, exp (l x))) := by
    have hlow : Tendsto (fun ε ↦ exp (-c ε) * ∫ x, exp (l x)) (𝓝[>] 0) (𝓝 (∫ x, exp (l x))) := by
      have := ((continuous_exp.tendsto _).comp hc0.neg).mul_const (∫ x, exp (l x))
      simpa using this
    have hupp : Tendsto (fun ε ↦ exp (c ε) * ∫ x, exp (l x)) (𝓝[>] 0) (𝓝 (∫ x, exp (l x))) := by
      have := ((continuous_exp.tendsto _).comp hc0).mul_const (∫ x, exp (l x))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_ <;>
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨-, -, I2, -⟩ := hasSum_cells hf hl hg hlf hε
      rw [← integral_const_mul]
      refine integral_mono (by first | exact hg.const_mul _ | exact I2)
        (by first | exact I2 | exact hg.const_mul _) fun x ↦ ?_
      simp only
      rw [← exp_add]
      have := abs_le.1 (hclose hε x)
      exact exp_le_exp.2 (by linarith)
  -- the limit integrand
  set E : (ι → ℝ) → ℝ := fun x ↦ -negMulLog (f x) - f x * l x - f x + exp (l x) with hE
  have hE0 : ∀ x, 0 ≤ E x := fun x ↦ by
    have := negMulLog_add_mul_log_le (a := f x) (b := exp (l x)) (hf.1 x) (exp_pos _).le
      fun h ↦ absurd h (exp_ne_zero _)
    rw [log_exp] at this
    simp only [hE]
    linarith
  have hlf' := (integrable_densityLaw_iff hf).1 hlf
  have J1 : Integrable fun x ↦ -negMulLog (f x) := hh.neg
  have J2 : Integrable fun x ↦ -negMulLog (f x) - f x * l x := J1.sub hlf'
  have J3 : Integrable fun x ↦ -negMulLog (f x) - f x * l x - f x := J2.sub hf.2.1
  have IE : Integrable E := J3.add hg
  have hEint : ∫ x, E x = -diffEntropy f - ∫ x, l x ∂densityLaw f - 1 + ∫ x, exp (l x) := by
    simp only [hE]
    rw [integral_add J3 hg, integral_sub J2 hf.2.1, integral_sub J1 hlf', hf.2.2, integral_neg,
      integral_densityLaw hf, diffEntropy]
  set Eε : ℝ → (ι → ℝ) → ℝ := fun ε x ↦
    -negMulLog (cellProb f ε (truncate ε x) / ε ^ Fintype.card ι) -
      cellProb f ε (truncate ε x) / ε ^ Fintype.card ι * l (fun i ↦ ε * truncate ε x i) -
      cellProb f ε (truncate ε x) / ε ^ Fintype.card ι + exp (l fun i ↦ ε * truncate ε x i) with hEε
  have hEε0 : ∀ {ε : ℝ}, 0 < ε → ∀ x, 0 ≤ Eε ε x := fun {ε} hε x ↦ by
    have := negMulLog_add_mul_log_le (a := cellProb f ε (truncate ε x) / ε ^ Fintype.card ι)
      (b := exp (l fun i ↦ ε * truncate ε x i))
      (div_nonneg (cellProb_nonneg f ε _) (pow_nonneg hε.le _)) (exp_pos _).le
      fun h ↦ absurd h (exp_ne_zero _)
    rw [log_exp] at this
    simp only [hEε]
    linarith
  have hlim : ∀ᵐ x, Tendsto (fun ε ↦ Eε ε x) (𝓝[>] 0) (𝓝 (E x)) := by
    filter_upwards [ae_tendsto_cellMean hf] with x hx
    have h2 : Tendsto (fun ε ↦ l fun i ↦ ε * truncate ε x i) (𝓝[>] 0) (𝓝 (l x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hc0
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hclose hε x
    exact ((((continuous_negMulLog.tendsto _).comp hx).neg.sub (hx.mul h2)).sub hx).add
      ((continuous_exp.tendsto _).comp h2)
  -- Fatou's lemma
  have hmeas : ∀ ε, Measurable (Eε ε) := fun ε ↦
    (measurable_of_countable fun k : ι → ℤ ↦ -negMulLog (cellProb f ε k / ε ^ Fintype.card ι) -
      cellProb f ε k / ε ^ Fintype.card ι * l (fun i ↦ ε * k i) -
      cellProb f ε k / ε ^ Fintype.card ι + exp (l fun i ↦ ε * k i)).comp (measurable_truncate ε)
  have hfatou : ENNReal.ofReal (∫ x, E x) ≤
      liminf (fun ε ↦ ∫⁻ x, ENNReal.ofReal (Eε ε x)) (𝓝[>] 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal IE (ae_of_all _ hE0)]
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun ε ↦ (hmeas ε).ennreal_ofReal)
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
  set u : ℝ → ℝ := fun ε ↦ lawEntropy ((densityLaw f).map (truncate ε)) + Fintype.card ι * log ε
    with hu
  set T : ℝ → ℝ := fun ε ↦ -∫ x, l (fun i ↦ ε * truncate ε x i) ∂densityLaw f - 1 +
    ∫ x : ι → ℝ, exp (l fun i ↦ ε * truncate ε x i) with hT
  have hTlim : Tendsto T (𝓝[>] 0) (𝓝 ((∫ x, E x) + diffEntropy f)) := by
    have h3 : (∫ x, E x) + diffEntropy f = -∫ x, l x ∂densityLaw f - 1 + ∫ x, exp (l x) := by
      rw [hEint]; ring
    rw [h3]
    exact (L1.neg.sub_const 1).add L2
  have hcells : ∀ {ε : ℝ}, 0 < ε → Integrable (Eε ε) ∧ ∫ x, Eε ε x = T ε - u ε := fun {ε} hε ↦ by
    obtain ⟨-, -, -, I3, h3⟩ := hasSum_cells hf hl hg hlf hε
    refine ⟨I3, h3.trans ?_⟩
    simp only [hT, hu]
    ring
  have hgt : ∀ b < ∫ x, E x, ∀ᶠ ε in 𝓝[>] 0, b < ∫ x, Eε ε x := by
    intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hb0.trans_le (integral_nonneg (hEε0 hε))
    · have h3 : ENNReal.ofReal b < ENNReal.ofReal (∫ x, E x) :=
        (ENNReal.ofReal_lt_ofReal_iff (hb0.trans_lt hb)).2 hb
      filter_upwards [eventually_lt_of_lt_liminf (h3.trans_le hfatou), self_mem_nhdsWithin]
        with ε h4 hε
      rw [← ofReal_integral_eq_lintegral_ofReal (hcells hε).1 (ae_of_all _ (hEε0 hε))] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0).1 h4
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le (diffEntropy_le_lawEntropy_truncate hf h1 hh hε)
  · intro a ha
    have h5 : (∫ x, E x) + diffEntropy f <
        (∫ x, E x) + diffEntropy f + (a - diffEntropy f) / 2 := by
      linarith
    filter_upwards [hgt ((∫ x, E x) - (a - diffEntropy f) / 2) (by linarith),
      hTlim.eventually (gt_mem_nhds h5), self_mem_nhdsWithin] with ε h3 h4 hε
    rw [(hcells hε).2] at h3
    change u ε < a
    linarith

end Main

end InformationTheory
