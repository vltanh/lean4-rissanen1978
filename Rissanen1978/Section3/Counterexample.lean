module

public import Rissanen1978.Section3.Truncation
public import Rissanen1978.Basic.InformationTheory.UniformLaw

/-! # The minimization of `R_ε` over models that change volumes

Two invertible models of the type (3.2) for the same two observations. In the first one,
`x_t = 2 e_t`. In the second one, `x_t = e_t + 1` if `x_{t-1} ≥ 1` and `x_t = e_t` otherwise. The
data are such that the noise `(e₁, e₂)` of the second model is uniform on `[0, 2) × [0, 1)`, hence
independent. Then `x₁` and `x₂` are uniform on `[0, 2)` and dependent.

As `ε → 0`, the sum of the entropies of the truncated noise is smaller for the first model by
`log 2`, one bit, while `R_ε` is smaller for the second one by the same amount. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory ProbabilityTheory Set
open scoped ENNReal

namespace Rissanen1978

/-- A change of scale of a random vector. -/
theorem IsRegular.const_smul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} (h : IsRegular x f P) {c : ℝ}
    (hc : 0 < c) :
    IsRegular (fun ω ↦ c • x ω) (fun y ↦ |(c ^ Fintype.card ι)⁻¹| * f (c⁻¹ • y)) P := by
  refine ⟨⟨h.measurable.const_smul c, h.isDensityOf.const_smul h.measurable hc.ne', ?_⟩, fun i ↦ ?_⟩
  · simp only [negMulLog_mul]
    exact ((((h.isDensityOf.isProbDensity h.measurable).2.1.comp_smul
      (inv_ne_zero hc.ne')).mul_const
      _).add ((h.integrable.comp_smul (inv_ne_zero hc.ne')).const_mul _))
  · have h1 := h.finite₁ (inv_pos.2 hc) i
    simp only [div_inv_eq_mul] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm c] using h1

namespace Counterexample

/-- The model `x_t = 2 e_t`. -/
noncomputable def scaleModel : DynamicModel 1 0 where
  f _ _ := Equiv.mulLeft₀ 2 two_ne_zero

/-- The amount `1` by which the second model shifts `x_t` when `x_{t-1} ≥ 1`. -/
noncomputable def shift (y : ℝ) : ℝ :=
  if 1 ≤ y then 1 else 0

/-- The model `x_t = e_t + 1` if `x_{t-1} ≥ 1` and `x_t = e_t` otherwise. -/
noncomputable def shiftModel : DynamicModel 1 0 where
  f y _ := Equiv.addRight (shift (y 0))

theorem measurable_shift : Measurable shift :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem volumePreserving_shiftModel : shiftModel.VolumePreserving :=
  DynamicModel.volumePreserving_of_add _ (g := fun y _ ↦ shift (y 0))
    (measurable_shift.comp (by fun_prop)) fun _ _ _ ↦ rfl

theorem noise_scaleModel (x : ℕ → ℝ) (t : ℕ) : scaleModel.noise x t = x t / 2 := by
  rw [DynamicModel.noise_eq, Equiv.symm_apply_eq]
  change x t = 2 * (x t / 2)
  ring

theorem noiseEquiv_scaleModel (x : Fin 2 → ℝ) : scaleModel.noiseEquiv 2 x = (2⁻¹ : ℝ) • x := by
  funext t
  change scaleModel.noise _ _ = _
  rw [noise_scaleModel, DynamicModel.padded_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The intervals `[0, 2)` and `[0, 1)` on which the noise of the second model is uniform. -/
def noiseSet (i : Fin 2) : Set ℝ :=
  Ico 0 (if i = 0 then 2 else 1)

/-- The law of the noise of the second model: `e₁` and `e₂` are independent, uniform on `[0, 2)` and
on `[0, 1)`. -/
noncomputable def noiseLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i ↦ ProbabilityTheory.cond volume (noiseSet i)

/-- The data: the output of the second model. -/
noncomputable def data (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (shiftModel.noiseEquiv 2).symm e

theorem data_zero (e : Fin 2 → ℝ) : data e 0 = e 0 := by
  change shiftModel.output (DynamicModel.padded e) (0 : ℕ) = _
  rw [DynamicModel.output_eq]
  change DynamicModel.padded e ((0 : Fin 2) : ℕ) + shift (lag _ 0 _) = _
  rw [DynamicModel.padded_apply]
  simp [lag, shift]

theorem data_one (e : Fin 2 → ℝ) : data e 1 = e 1 + shift (e 0) := by
  have h : shiftModel.output (DynamicModel.padded e) 0 = e 0 := data_zero e
  change shiftModel.output (DynamicModel.padded e) (1 : ℕ) = _
  rw [DynamicModel.output_eq]
  change DynamicModel.padded e ((1 : Fin 2) : ℕ) + shift (lag _ 1 _) = _
  rw [DynamicModel.padded_apply]
  simp [lag, h]

theorem volume_noiseSet (i : Fin 2) :
    volume (noiseSet i) = ENNReal.ofReal (if i = 0 then 2 else 1) := by
  rw [noiseSet, Real.volume_Ico, sub_zero]

theorem volume_noiseSet_ne_zero (i : Fin 2) : volume (noiseSet i) ≠ 0 := by
  rw [volume_noiseSet]
  split_ifs <;> simp

theorem volume_noiseSet_ne_top (i : Fin 2) : volume (noiseSet i) ≠ ⊤ := by
  rw [volume_noiseSet]
  exact ENNReal.ofReal_ne_top

instance (i : Fin 2) : IsProbabilityMeasure (ProbabilityTheory.cond volume (noiseSet i)) :=
  cond_isProbabilityMeasure_of_finite (volume_noiseSet_ne_zero i) (volume_noiseSet_ne_top i)

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw; infer_instance

theorem isUniform_noise : pdf.IsUniform id (univ.pi noiseSet) noiseLaw := by
  refine ⟨aemeasurable_id, ?_⟩
  rw [Measure.map_id, noiseLaw]
  refine Measure.pi_eq fun t ht ↦ ?_
  have h1 : MeasurableSet (univ.pi noiseSet) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [cond_apply h1, ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi,
    ENNReal.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ ↦ (cond_apply measurableSet_Ico _ _).symm
  · exact fun i _ j _ _ ↦ Or.inl (volume_noiseSet_ne_zero i)

theorem isUniform_noise_apply (i : Fin 2) : pdf.IsUniform (fun e ↦ e i) (noiseSet i) noiseLaw := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  exact (measurePreserving_eval (fun i ↦ ProbabilityTheory.cond volume (noiseSet i)) i).map_eq

theorem isUniform_data_zero : pdf.IsUniform (fun e ↦ data e 0) (Ico 0 2) noiseLaw := by
  simp only [data_zero]
  exact isUniform_noise_apply 0

theorem isUniform_data_one : pdf.IsUniform (fun e ↦ data e 1) (Ico 0 2) noiseLaw := by
  simp only [data_one]
  have hm : Measurable fun e : Fin 2 → ℝ ↦ e 1 + shift (e 0) :=
    (measurable_pi_apply 1).add (measurable_shift.comp (measurable_pi_apply 0))
  refine ⟨hm.aemeasurable, ?_⟩
  ext T hT
  have hT1 : MeasurableSet ((fun y : ℝ ↦ y + 1) ⁻¹' T) := (measurable_add_const 1) hT
  have h1 : (fun e : Fin 2 → ℝ ↦ e 1 + shift (e 0)) ⁻¹' T =
      univ.pi ![Iio 1, T] ∪ univ.pi ![Ici 1, (fun y : ℝ ↦ y + 1) ⁻¹' T] := by
    ext e
    simp only [mem_preimage, mem_union, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_Iio, mem_Ici, shift]
    split_ifs with h
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have h2 : Disjoint (univ.pi ![Iio (1 : ℝ), T])
      (univ.pi ![Ici 1, (fun y : ℝ ↦ y + 1) ⁻¹' T]) := by
    refine Set.disjoint_left.2 fun e h3 h4 ↦ ?_
    exact absurd (h3 0 (mem_univ _)) (not_lt.2 (h4 0 (mem_univ _)))
  have h3 : MeasurableSet (univ.pi ![Ici (1 : ℝ), (fun y : ℝ ↦ y + 1) ⁻¹' T]) := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i
    · exact measurableSet_Ici
    · exact hT1
  have h4 : volume (Ico (0 : ℝ) 1 ∩ (fun y : ℝ ↦ y + 1) ⁻¹' T) = volume (Ico (1 : ℝ) 2 ∩ T) := by
    rw [← measure_preimage_add_right volume 1 (Ico (1 : ℝ) 2 ∩ T), preimage_inter,
      Set.preimage_add_const_Ico]
    norm_num
  have h5 : volume (Ico (0 : ℝ) 2 ∩ T) =
      volume (Ico (0 : ℝ) 1 ∩ T) + volume (Ico (1 : ℝ) 2 ∩ T) := by
    rw [← Ico_union_Ico_eq_Ico (zero_le_one' ℝ) one_le_two, union_inter_distrib_right]
    refine measure_union ?_ (measurableSet_Ico.inter hT)
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    exact absurd hy.1.2 (not_lt.2 hy'.1.1)
  have h6 : volume (Ico (0 : ℝ) 2 ∩ Iio 1) = 1 := by
    rw [Ico_inter_Iio, min_eq_right one_le_two, Real.volume_Ico]
    simp
  have h7 : volume (Ico (0 : ℝ) 2 ∩ Ici 1) = 1 := by
    rw [inter_comm, ← Ici_inter_Iio, ← inter_assoc, Ici_inter_Ici, Ici_inter_Iio, Real.volume_Ico]
    norm_num
  rw [Measure.map_apply hm hT, h1, measure_union h2 h3, noiseLaw, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, noiseSet, one_ne_zero, ite_true, ite_false]
  simp only [cond_apply measurableSet_Ico]
  rw [h4, h5, h6, h7, Real.volume_Ico, Real.volume_Ico]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul, mul_one, mul_add]

theorem noise_bounded (i : Fin 2) : ∀ᵐ e ∂noiseLaw, |e i| ≤ 2 := by
  have h := (isUniform_noise_apply i).map_eq
  have h1 : ∀ᵐ y ∂noiseLaw.map (fun e ↦ e i), y ∈ noiseSet i := by
    rw [h]
    exact ae_cond_mem measurableSet_Ico
  filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h1] with e he
  have h2 : e i < if i = 0 then 2 else 1 := he.2
  rw [abs_of_nonneg he.1]
  split_ifs at h2 <;> linarith

theorem measurable_data : Measurable data :=
  (volumePreserving_shiftModel.noiseMeasurableEquiv 2).symm.measurable

theorem data_bounded (i : Fin 2) : ∀ᵐ e ∂noiseLaw, |data e i| ≤ 3 := by
  filter_upwards [noise_bounded 0, noise_bounded 1] with e h0 h1
  fin_cases i
  · change |data e 0| ≤ 3
    rw [data_zero]; linarith
  · change |data e 1| ≤ 3
    rw [data_one]
    refine (abs_add_le _ _).trans ?_
    have : |shift (e 0)| ≤ 1 := by
      unfold shift
      split_ifs <;> simp
    linarith

theorem volume_noiseSet_pi : volume (univ.pi noiseSet) = 2 := by
  rw [volume_pi_pi, Fin.prod_univ_two, volume_noiseSet, volume_noiseSet]
  simp

/-- The noise of the second model has a density of entropy `log 2`. -/
theorem isRegular_noise : ∃ g, IsRegular (fun e : Fin 2 → ℝ ↦ e) g noiseLaw ∧
    diffEntropy g = log 2 := by
  obtain ⟨h1, h2, h3⟩ := isDensityOf_of_isUniform isUniform_noise
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) (by rw [volume_noiseSet_pi]; simp)
    (by rw [volume_noiseSet_pi]; simp)
  refine ⟨_, ⟨⟨measurable_id, h1, h2⟩, fun i ↦
    finiteLawEntropy_round_of_bounded (measurable_pi_apply i) (noise_bounded i)⟩, ?_⟩
  rw [h3, volume_noiseSet_pi]
  simp

/-- The data have a density of entropy `log 2`. -/
theorem isRegular_data : ∃ f, IsRegular data f noiseLaw ∧ diffEntropy f = log 2 := by
  obtain ⟨g, hg, hg2⟩ := isRegular_noise
  have hv := volumePreserving_shiftModel
  have h := hg.comp (φ := (hv.noiseMeasurableEquiv 2).symm)
    ((hv.measurePreserving_noiseEquiv 2).symm (hv.noiseMeasurableEquiv 2)) fun i ↦
      finiteLawEntropy_round_of_bounded ((measurable_pi_apply i).comp measurable_data)
        (data_bounded i)
  exact ⟨_, h.1, h.2.trans hg2⟩

/-- The entropies of the truncated values of a variable that is uniform on `[0, c)`. -/
theorem uniform_Ico {z : (Fin 2 → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (h : pdf.IsUniform z (Ico 0 c) noiseLaw) :
    ∃ g : ℝ → ℝ, IsDensityOf g z noiseLaw volume ∧ Integrable (fun x ↦ negMulLog (g x)) ∧
      diffEntropy g = log c := by
  have hvol : volume (Ico 0 c) = ENNReal.ofReal c := by rw [Real.volume_Ico, sub_zero]
  obtain ⟨h1, h2, h3⟩ := isDensityOf_of_isUniform h measurableSet_Ico
    (by rw [hvol]; simpa using hc) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  exact ⟨_, h1, h2, by rw [h3, hvol, ENNReal.toReal_ofReal hc.le]⟩

end Counterexample

open Counterexample

/-- **`R_ε` and the sum of the entropies need not have the same minimizing parameters**
(`rem:min-counterexample`). There are two invertible models of the type (3.2), and data
`x = (x₁, x₂)` with a density, for which the noises `e` and `e'` also have densities, all the
entropies being finite, with the following property. As `ε → 0`, the difference of the sums
`∑ᵢ H_ε(eᵢ) - ∑ᵢ H_ε(eᵢ')` tends to `-log 2`, but the difference `R_ε(e) - R_ε(e')` tends to
`log 2`: for small `ε` the sum is minimized by the first model and `R_ε` by the second one. By (3.6)
the ratios of the entropies tend to one for both models. -/
theorem minimization_counterexample :
    ∃ (M M' : DynamicModel 1 0) (P : Measure (Fin 2 → ℝ)) (x : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (f g g' : (Fin 2 → ℝ) → ℝ), IsProbabilityMeasure P ∧ IsRegular x f P ∧
      IsRegular (fun ω ↦ M.noiseEquiv 2 (x ω)) g P ∧
      IsRegular (fun ω ↦ M'.noiseEquiv 2 (x ω)) g' P ∧
      Tendsto (fun ε ↦ ∑ i, truncatedEntropy₁ ε (fun ω ↦ M.noiseEquiv 2 (x ω) i) P -
        ∑ i, truncatedEntropy₁ ε (fun ω ↦ M'.noiseEquiv 2 (x ω) i) P) (𝓝[>] 0) (𝓝 (-log 2)) ∧
      Tendsto (fun ε ↦ truncatedDependence ε (fun ω ↦ M.noiseEquiv 2 (x ω)) P -
        truncatedDependence ε (fun ω ↦ M'.noiseEquiv 2 (x ω)) P) (𝓝[>] 0) (𝓝 (log 2)) := by
  obtain ⟨f, hf, hf2⟩ := isRegular_data
  obtain ⟨g', hg', hg2'⟩ := isRegular_noise
  have hc : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  have h1 : ∀ e : Fin 2 → ℝ, shiftModel.noiseEquiv 2 (data e) = e :=
    (shiftModel.noiseEquiv 2).apply_symm_apply
  -- the limits for the data
  have hu : ∀ i, pdf.IsUniform (fun e ↦ data e i) (Ico 0 2) noiseLaw := fun i ↦ by
    fin_cases i
    · exact isUniform_data_zero
    · exact isUniform_data_one
  choose d hd hdi hdh using fun i ↦ uniform_Ico two_pos (hu i)
  obtain ⟨L1, L2⟩ := tendsto_truncatedDependence hf hd hdi
  -- the limits for the noise of the second model
  have hu' : ∀ i : Fin 2, ∃ g : ℝ → ℝ, IsDensityOf g (fun e : Fin 2 → ℝ ↦ e i) noiseLaw volume ∧
      Integrable (fun x ↦ negMulLog (g x)) ∧ diffEntropy g = log (if i = 0 then 2 else 1) :=
    fun i ↦ uniform_Ico (by split_ifs <;> norm_num) (isUniform_noise_apply i)
  choose d' hd' hdi' hdh' using hu'
  obtain ⟨L1', L2'⟩ := tendsto_truncatedDependence hg' hd' hdi'
  simp only [Fin.sum_univ_two, hdh, hf2, hdh', hg2', one_ne_zero, ite_true, ite_false, log_one,
    Fintype.card_fin] at L1 L2 L1' L2'
  -- the change of scale
  have hs : Tendsto (fun ε : ℝ ↦ ε / 2⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ ε / 2⁻¹) (𝓝 0) (𝓝 (0 / 2⁻¹)) :=
        tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε (by norm_num)
  refine ⟨scaleModel, shiftModel, noiseLaw, data, f, _, g', inferInstance, hf,
    by simpa only [noiseEquiv_scaleModel] using hf.const_smul (c := 2⁻¹) (by norm_num),
    by simpa only [h1] using hg', ?_, ?_⟩
  · simp only [h1, noiseEquiv_scaleModel, (truncated_smul hc _ _).2.1, Fin.sum_univ_two]
    have h2 := ((L1.comp hs).sub L1').sub_const (2 * log 2)
    refine (h2.congr' ?_).trans_eq (by ring_nf)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h3 : log (ε / 2⁻¹) = log ε + log 2 := by
      rw [div_inv_eq_mul, log_mul (ne_of_gt hε) two_ne_zero]
    simp only [Function.comp_apply, h3, Nat.cast_ofNat]
    ring
  · simp only [h1, noiseEquiv_scaleModel, (truncated_smul hc _ _).2.2]
    have h2 := (L2.comp hs).sub L2'
    exact h2.trans_eq (congrArg 𝓝 (by ring))

end Rissanen1978
