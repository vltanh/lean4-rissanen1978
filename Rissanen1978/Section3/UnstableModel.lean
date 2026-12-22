module

public import Rissanen1978.Basic.InformationTheory.BoundedDensity
public import Rissanen1978.Basic.InformationTheory.UniformLaw
public import Rissanen1978.Section3.FixedPrecision
public import InformationTheory.RateDistortion.CodingBlocks

/-! # The limit of many observations for an unstable linear model

Two linear models (4.1) with one coefficient, `x_t = e_t` and `x_t = 2 x_{t-1} + e_t`, for
stationary data for which the noise of the second model is independent and uniform on `[-1/2, 1/2]`.
As `2 > 1`, the data are a function of the future noise: `x_t = -∑_{j ≥ 1} 2^{-j} e_{t+j}`. They are
in `[-1/2, 1/2]` too, without being uniform, so that their entropy is smaller than that of the
noise, and the first model has the shorter length (3.3). But the data depend on each other, so that
the measure of independence per value stays away from zero for the first model, while it tends to
zero for the second one. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Rissanen1978

section Dependence

variable {ι : Type*} [Fintype ι] {K : Type*} [Countable K] [MeasurableSpace K]
  [MeasurableSingletonClass K] {P : Measure (ι → K)} [IsProbabilityMeasure P]

/-- A set of values that do not occur, but would have the probability `c` for independent variables,
bounds the measure of independence (3.5) from below by `-log (1 - c)`. -/
theorem neg_log_le_dependence (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) {E : Set (ι → K)}
    (hE : P E = 0) {c : ℝ} (hc : c < 1)
    (hcE : c ≤ (Measure.pi fun i ↦ P.map fun l ↦ l i).real E) : -log (1 - c) ≤ dependence P := by
  classical
  set Q := Measure.pi fun i ↦ P.map fun l ↦ l i with hQ
  have hs : 0 < 1 - c := by linarith
  have hEm : MeasurableSet E := E.to_countable.measurableSet
  have hQk : ∀ k, ∏ i, (P.map fun l ↦ l i).real {k i} = Q.real {k} := fun k ↦ by
    rw [hQ, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  obtain ⟨-, h1, h2⟩ := equation3_5 h
  rw [← h2] at h1
  simp only [hQk] at h1
  have h3 : HasSum (fun k ↦ Q.real {k} * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) k) (Q.real Eᶜ) := by
    have h4 := hasSum_integral_measureReal (μ := Q) (fun k ↦ measure_ne_top _ _)
      (F := Eᶜ.indicator fun _ ↦ 1) ((integrable_const 1).indicator hEm.compl)
    rwa [integral_indicator_const _ hEm.compl, smul_eq_mul, mul_one] at h4
  have h5 := ((hasSum_measureReal_singleton P).mul_left (1 - log (1 - c))).sub
      (h3.div_const (1 - c))
  have h6 := hasSum_le (fun k ↦ ?_) h5 h1
  · rw [probReal_compl_eq_one_sub hEm] at h6
    have h7 : (1 - Q.real E) / (1 - c) ≤ 1 := (div_le_one hs).2 (by linarith)
    linarith
  · rcases (measureReal_nonneg (μ := P) (s := {k})).eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 ≤ Q.real {k} * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) k / (1 - c) :=
        div_nonneg (mul_nonneg measureReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          hs.le
      linarith
    · have hkE : k ∉ E := fun hk ↦ h0.ne' (by
        rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.2 hk) hE]; rfl)
      have hq : 0 < Q.real {k} := by rw [← hQk]; exact prod_marginal_pos P h0
      rw [Set.indicator_of_mem (Set.mem_compl hkE), mul_one]
      have h8 := one_sub_inv_le_log_of_pos
        (show 0 < P.real {k} / Q.real {k} * (1 - c) by positivity)
      rw [log_mul (by positivity) hs.ne'] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 h0.le
      have h10 : P.real {k} * (1 - (P.real {k} / Q.real {k} * (1 - c))⁻¹) =
          P.real {k} - Q.real {k} / (1 - c) := by field_simp
      rw [h10] at h9
      linarith

end Dependence

namespace UnstableModel

/-- The uniform distribution on `[-1/2, 1/2]`. -/
noncomputable def unif : Measure ℝ :=
  volume.restrict (Set.Icc (-(1 / 2)) (1 / 2))

instance : IsProbabilityMeasure unif :=
  ⟨by rw [unif, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- The law of a sequence of independent values that are uniform on `[-1/2, 1/2]`. -/
noncomputable def law : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ ↦ unif

instance : IsProbabilityMeasure law := by
  unfold law; infer_instance

/-- The nearest number of `[-1/2, 1/2]`. It changes the values of `law` with probability zero only,
and makes the series of `data` converge for all sequences. -/
noncomputable def clip (y : ℝ) : ℝ :=
  max (-(1 / 2)) (min y (1 / 2))

theorem continuous_clip : Continuous clip := by
  unfold clip; fun_prop

theorem abs_clip_le (y : ℝ) : |clip y| ≤ 1 / 2 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The value `x₀ = -∑_{j ≥ 1} 2^{-j} e_j` of the data. The value `x_t` is that of the shifted
sequence. -/
noncomputable def data (u : ℤ → ℝ) : ℝ :=
  -∑' j : ℕ, (1 / 2) ^ (j + 1) * clip (u (j + 1))

theorem hasSum_bound : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * (1 / 2)) (1 / 2) := by
  have h := ((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (1 / 4))
  convert h using 1
  · funext j; ring
  · norm_num

theorem norm_term_le (u : ℤ → ℝ) (j : ℕ) :
    ‖(1 / 2 : ℝ) ^ (j + 1) * clip (u (j + 1))‖ ≤ (1 / 2) ^ (j + 1) * (1 / 2) := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  exact abs_clip_le _

theorem abs_data_le (u : ℤ → ℝ) : |data u| ≤ 1 / 2 := by
  rw [data, abs_neg]
  exact tsum_of_norm_bounded hasSum_bound (norm_term_le u)

theorem measurable_data : Measurable data := by
  refine (Continuous.neg ?_).measurable
  exact continuous_tsum (fun j ↦ (continuous_const.mul (continuous_clip.comp (continuous_apply _))))
    hasSum_bound.summable fun j u ↦ norm_term_le u j

/-- The data satisfy `x_{t+1} = 2 x_t + e_{t+1}`. -/
theorem data_shift (u : ℤ → ℝ) : data (sampleShift u) = 2 * data u + clip (u 1) := by
  have h1 : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * clip (u (j + 1)) :=
    Summable.of_norm_bounded hasSum_bound.summable (norm_term_le u)
  rw [data, data, h1.tsum_eq_zero_add]
  have h2 : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * clip (sampleShift u (j + 1)) =
      2 * ((1 / 2) ^ (j + 1 + 1) * clip (u ((j + 1 : ℕ) + 1))) := fun j ↦ by
    rw [sampleShift, pow_succ _ (j + 1)]
    push_cast
    ring
  simp only [h2, tsum_mul_left]
  norm_num
  ring

theorem ergodic_shift : Ergodic sampleShift law := by
  have h := isErgodicSequence_infinitePi unif
  rwa [IsErgodicSequence, show sampleLaw (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k)
    (Measure.infinitePi fun _ : ℤ ↦ unif) =
      Measure.infinitePi fun _ : ℤ ↦ unif from Measure.map_id] at h

theorem iIndepFun_eval : iIndepFun (fun (k : ℤ) (u : ℤ → ℝ) ↦ u k) law :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

theorem map_eval (k : ℤ) : law.map (fun u ↦ u k) = unif :=
  Measure.infinitePi_map_eval _ _

theorem map_clip : unif.map clip = unif := by
  have h : clip =ᵐ[unif] id := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy ↦ ?_)
    rw [clip, min_eq_left hy.2, max_eq_right hy.1]
    rfl
  rw [Measure.map_congr h, Measure.map_id]

/-- The sequence without its values at the times `k ≤ 1`, from the time `2` on. -/
noncomputable def future (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 1 ≤ k then u (k + 1) else 0

theorem measurable_future : Measurable future := by
  refine Measurable.of_eval fun k ↦ ?_
  unfold future
  split_ifs <;> fun_prop

theorem data_iterate_future (u : ℤ → ℝ) (i : ℕ) :
    data (sampleShift^[i] (future u)) = data (sampleShift^[i] (sampleShift u)) := by
  have h : ∀ j : ℕ, sampleShift^[i] (future u) (j + 1) = sampleShift^[i] (sampleShift u) (j + 1) :=
    fun j ↦ by
      rw [iterate_sampleShift, iterate_sampleShift, future, ite_eq_left (by omega)]
      rfl
  simp only [data, h]

theorem indepFun_future : IndepFun (fun u : ℤ → ℝ ↦ u 1) future law := by
  have h := indep_iSup_of_disjoint (S := {1}) (T := Set.Ici 2)
    (fun k ↦ (measurable_pi_apply k).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 iIndepFun_eval)
    (by simp)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _ (_) _ _ fun k ↦ ?_)
    unfold future
    split_ifs with hk
    · exact Measurable.mono (comap_measurable fun u : ℤ → ℝ ↦ u (k + 1))
        (le_iSup₂_of_le (k + 1) (show (2 : ℤ) ≤ k + 1 by omega) le_rfl) le_rfl
    · exact measurable_const
  · exact le_iSup₂_of_le 1 rfl le_rfl

/-- The first `N` data. -/
noncomputable def dataVec (N : ℕ) (u : ℤ → ℝ) (t : Fin N) : ℝ :=
  data (sampleShift^[t] u)

theorem measurable_dataVec (N : ℕ) : Measurable (dataVec N) :=
  Measurable.of_eval fun t ↦ measurable_data.comp (measurable_sampleShift.iterate t)

theorem unif_preimage_le (d : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    unif ((fun y ↦ (d - clip y) / 2) ⁻¹' B) ≤ 2 * volume B := by
  have hm : Measurable fun y : ℝ ↦ (d - y) / 2 := by fun_prop
  rw [show (fun y ↦ (d - clip y) / 2) = (fun y ↦ (d - y) / 2) ∘ clip from rfl, Set.preimage_comp,
    ← Measure.map_apply continuous_clip.measurable (hm hB), map_clip]
  refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
  have h1 : (fun y : ℝ ↦ (d - y) / 2) ⁻¹' B = (fun y ↦ d - y) ⁻¹' ((fun y ↦ 2⁻¹ * y) ⁻¹' B) := by
    ext y
    simp only [Set.mem_preimage]
    rw [div_eq_inv_mul]
  rw [h1, (Measure.measurePreserving_sub_left (volume : Measure ℝ) d).measure_preimage
    ((measurable_const_mul _) hB).nullMeasurableSet, Real.volume_preimage_mul_left (by norm_num)]
  norm_num

/-- The law of the first `N` data is at most `2^N` times the volume. -/
theorem map_dataVec_le (N : ℕ) : law.map (dataVec N) ≤ (2 : ℝ≥0∞) ^ N • volume := by
  induction N with
  | zero =>
    refine Measure.le_iff.2 fun A hA ↦ ?_
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    have h0 : law.map (dataVec 0) = Measure.dirac 0 := by
      rw [show dataVec 0 = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _, Measure.map_const]
      simp
    rw [h0, hv]
    simp
  | succ N ih =>
    refine Measure.le_iff.2 fun A hA ↦ ?_
    let σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
    have hσm : MeasurePreserving σ := volume_preserving_piFinSuccAbove _ _
    let G : ℝ × (ℤ → ℝ) → ℝ × (Fin N → ℝ) := fun p ↦ ((data p.2 - clip p.1) / 2, dataVec N p.2)
    have hG : Measurable G :=
      (((measurable_data.comp measurable_snd).sub
        (continuous_clip.measurable.comp measurable_fst)).div_const
        2).prodMk ((measurable_dataVec N).comp measurable_snd)
    have hpair : Measurable fun u : ℤ → ℝ ↦ (u 1, future u) :=
      (measurable_pi_apply 1).prodMk measurable_future
    have h1 : ∀ u, σ (dataVec (N + 1) u) = G (u 1, future u) := fun u ↦ by
      have h2 := data_iterate_future u 0
      simp only [Function.iterate_zero, id_eq] at h2
      refine Prod.ext ?_ (funext fun t ↦ ?_)
      · change data u = (data (future u) - clip (u 1)) / 2
        rw [h2, data_shift]
        ring
      · change data (sampleShift^[(t : ℕ) + 1] u) = data (sampleShift^[t] (future u))
        rw [data_iterate_future, Function.iterate_succ_apply]
    have hB : MeasurableSet (σ.symm ⁻¹' A) := σ.symm.measurable hA
    have h2 : dataVec (N + 1) ⁻¹' A = (fun u ↦ (u 1, future u)) ⁻¹' (G ⁻¹' (σ.symm ⁻¹' A)) := by
      ext u
      simp only [Set.mem_preimage, ← h1, σ.symm_apply_apply]
    have h3 : law.map (fun u ↦ dataVec N (future u)) = law.map (dataVec N) := by
      have h4 : (fun u ↦ dataVec N (future u)) = dataVec N ∘ sampleShift :=
        funext fun u ↦ funext fun t ↦ data_iterate_future u t
      rw [h4, ← Measure.map_map (measurable_dataVec N) measurable_sampleShift,
        ergodic_shift.toMeasurePreserving.map_eq]
    have hvm : Measurable fun y ↦ volume ((fun s : ℝ ↦ (s, y)) ⁻¹' (σ.symm ⁻¹' A)) :=
      measurable_measure_prodMk_right hB
    rw [Measure.map_apply (measurable_dataVec _) hA, h2, ← Measure.map_apply hpair (hG hB),
      indepFun_future.map_prod_eq_prod_map_map (measurable_pi_apply 1).aemeasurable
        measurable_future.aemeasurable, map_eval, Measure.prod_apply_symm (hG hB)]
    calc ∫⁻ w, unif ((fun s ↦ (s, w)) ⁻¹' (G ⁻¹' (σ.symm ⁻¹' A))) ∂law.map future
        ≤ ∫⁻ w, 2 * volume ((fun s : ℝ ↦ (s, dataVec N w)) ⁻¹' (σ.symm ⁻¹' A)) ∂law.map future :=
          lintegral_mono fun w ↦ unif_preimage_le (data w)
            (B := (fun s : ℝ ↦ (s, dataVec N w)) ⁻¹' (σ.symm ⁻¹' A)) (measurable_prodMk_right hB)
      _ = 2 * ∫⁻ y, volume ((fun s : ℝ ↦ (s, y)) ⁻¹' (σ.symm ⁻¹' A)) ∂law.map (dataVec N) := by
          have h5 : Measurable fun w ↦ volume ((fun s : ℝ ↦ (s, dataVec N w)) ⁻¹' (σ.symm ⁻¹' A)) :=
            hvm.comp (measurable_dataVec N)
          have h7 : Measurable fun u ↦ dataVec N (future u) :=
            (measurable_dataVec N).comp measurable_future
          rw [lintegral_const_mul _ h5, lintegral_map h5 measurable_future, ← h3,
            lintegral_map hvm h7]
      _ ≤ 2 * ∫⁻ y, volume ((fun s : ℝ ↦ (s, y)) ⁻¹' (σ.symm ⁻¹' A))
            ∂((2 : ℝ≥0∞) ^ N • volume) := by
          gcongr
      _ = ((2 : ℝ≥0∞) ^ (N + 1) • volume) A := by
          have h6 := (hσm.symm σ).measure_preimage hA.nullMeasurableSet
          rw [Measure.volume_eq_prod] at h6
          rw [lintegral_smul_measure, ← Measure.prod_apply_symm hB, h6, smul_apply, pow_succ]
          simp only [smul_eq_mul]
          ring

theorem exists_hasEntropy (N : ℕ) : ∃ f, HasEntropy (dataVec N) f law := by
  obtain ⟨f, h1, h2⟩ := exists_isDensityOf_of_le (measurable_dataVec N) (by finiteness)
    (map_dataVec_le N) (K := Set.Icc (fun _ ↦ -(1 / 2)) fun _ ↦ 1 / 2) measurableSet_Icc
    isCompact_Icc.measure_ne_top
    (ae_of_all _ fun u ↦ ⟨fun t ↦ (abs_le.1 (abs_data_le _)).1,
      fun t ↦ (abs_le.1 (abs_data_le _)).2⟩)
  exact ⟨f, measurable_dataVec N, h1, h2⟩

theorem exists_isDensityOf_data :
    ∃ p, IsDensityOf p data law volume ∧ Integrable fun y ↦ negMulLog (p y) := by
  refine exists_isDensityOf_of_le measurable_data (C := 2) (by finiteness) ?_
    (K := Set.Icc (-(1 / 2)) (1 / 2)) measurableSet_Icc isCompact_Icc.measure_ne_top
    (ae_of_all _ fun u ↦ abs_le.1 (abs_data_le _))
  have h1 := volume_preserving_funUnique (Fin 1) ℝ
  have h2 := Measure.map_mono (map_dataVec_le 1) h1.measurable
  have h3 : (volume : Measure (Fin 1 → ℝ)).map (MeasurableEquiv.funUnique (Fin 1) ℝ) = volume :=
    h1.map_eq
  rw [Measure.map_smul _ h1.measurable.aemeasurable, h3,
    Measure.map_map h1.measurable (measurable_dataVec 1), pow_one] at h2
  exact h2

theorem unif_Iio {a : ℝ} (h1 : a ≤ 1 / 2) : unif (Set.Iio a) = ENNReal.ofReal (a + 1 / 2) := by
  rw [unif, Measure.restrict_apply measurableSet_Iio,
    show Set.Iio a ∩ Set.Icc (-(1 / 2)) (1 / 2) = Set.Ico (-(1 / 2)) a by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · exact fun h ↦ ⟨h.2.1, h.1⟩
      · exact fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩, Real.volume_Ico]
  ring_nf

theorem unif_Ioi {a : ℝ} (h1 : -(1 / 2) ≤ a) : unif (Set.Ioi a) = ENNReal.ofReal (1 / 2 - a) := by
  rw [unif, Measure.restrict_apply measurableSet_Ioi,
    show Set.Ioi a ∩ Set.Icc (-(1 / 2)) (1 / 2) = Set.Ioc a (1 / 2) by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · exact fun h ↦ ⟨h.1, h.2.2⟩
      · exact fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩, Real.volume_Ioc]

theorem law_inter {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {i j : ℤ}
    (h : i ≠ j) :
    law {u | u i ∈ A ∧ u j ∈ B} = unif A * unif B := by
  have h1 : ∀ k {A : Set ℝ}, MeasurableSet A → unif A = law ((fun u ↦ u k) ⁻¹' A) := fun k A hA ↦ by
    rw [← map_eval k, Measure.map_apply (measurable_pi_apply k) hA]
  rw [h1 i hA, h1 j hB]
  exact (iIndepFun_eval.indepFun h).measure_inter_preimage_eq_mul A B hA hB

theorem data_eq (u : ℤ → ℝ) :
    data u = data (sampleShift (sampleShift u)) / 4 - clip (u 2) / 4 - clip (u 1) / 2 := by
  have h1 := data_shift u
  have h2 := data_shift (sampleShift u)
  rw [show sampleShift u 1 = u 2 from rfl] at h2
  linarith

theorem clip_lt {y a : ℝ} (h1 : -(1 / 2) < a) (h : y < a) : clip y < a :=
  max_lt h1 ((min_le_left _ _).trans_lt h)

theorem lt_clip {y a : ℝ} (h1 : a < 1 / 2) (h : a < y) : a < clip y :=
  (lt_min h h1).trans_le (le_max_right _ _)

theorem lt_of_clip_lt {y a : ℝ} (h1 : a ≤ 1 / 2) (h : clip y < a) : y < a := by
  by_contra h2
  exact absurd ((le_min (not_lt.1 h2) h1).trans (le_max_right _ _)) (not_le.2 h)

/-- The data are not uniform on `[-1/2, 1/2]`: the probability of `data > 7/16` is at most `1/32`.
-/
theorem law_data_le : law (data ⁻¹' Set.Ioi (7 / 16)) ≤ ENNReal.ofReal (1 / 32) := by
  have h1 := law_inter (A := Set.Iio (-(3 / 8))) (B := Set.Iio (-(1 / 4))) measurableSet_Iio
    measurableSet_Iio (show (1 : ℤ) ≠ 2 by norm_num)
  rw [unif_Iio (by norm_num), unif_Iio (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at h1
  norm_num at h1 ⊢
  rw [← h1]
  refine measure_mono fun u hu ↦ ?_
  have h2 : 7 / 16 < data u := hu
  rw [data_eq] at h2
  have h3 := abs_le.1 (abs_data_le (sampleShift (sampleShift u)))
  have h4 := abs_le.1 (abs_clip_le (u 1))
  have h5 := abs_le.1 (abs_clip_le (u 2))
  exact ⟨lt_of_clip_lt (by norm_num) (by linarith), lt_of_clip_lt (by norm_num) (by linarith)⟩

/-- The entropy of the data is negative, hence smaller than that of the uniform noise. -/
theorem diffEntropy_data_neg {p : ℝ → ℝ} (hp : IsDensityOf p data law volume)
    (hpi : Integrable fun y ↦ negMulLog (p y)) : diffEntropy p < 0 := by
  set I : Set ℝ := Set.Icc (-(1 / 2)) (1 / 2) with hI
  set g : ℝ → ℝ := I.indicator fun _ ↦ 1 with hg
  have hvol : volume I = 1 := by rw [hI, Real.volume_Icc]; norm_num
  have hIm : MeasurableSet I := measurableSet_Icc
  have hgd : IsProbDensity g volume := by
    refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
      (integrable_indicator_iff hIm).2 (integrableOn_const (by rw [hvol]; simp)), ?_⟩
    rw [hg, integral_indicator_const _ hIm, measureReal_def, hvol]
    simp
  have hlog : ∀ x, log (g x) = 0 := fun x ↦ by
    by_cases hx : x ∈ I <;> simp [hg, hx]
  have h0 : ∀ᵐ x, g x = 0 → p x = 0 := by
    have h1 : ∫⁻ x in Iᶜ, ENNReal.ofReal (p x) = 0 := by
      rw [← withDensity_apply _ hIm.compl, ← hp.map_eq, Measure.map_apply measurable_data hIm.compl]
      refine measure_mono_null (t := ∅) (fun u hu ↦ hu (abs_le.1 (abs_data_le u))) measure_empty
    have h2 := (ae_restrict_iff' hIm.compl).1
      ((lintegral_eq_zero_iff' hp.aemeasurable.ennreal_ofReal.restrict).1 h1)
    filter_upwards [h2] with x hx hgx
    have hxI : x ∉ I := fun h ↦ by simp [hg, h] at hgx
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hx hxI)) (hp.nonneg x)
  have hpd := hp.isProbDensity measurable_data
  have hi : Integrable fun x ↦ p x * log (g x) := by simp [hlog]
  have h1 := diffEntropy_le_neg_integral_mul_log hpd hgd h0 hpi hi
  have h2 := diffEntropy_eq_neg_integral_mul_log_iff hpd hgd h0 hpi hi
  simp only [hlog, mul_zero, integral_zero, neg_zero] at h1 h2
  refine lt_of_le_of_ne h1 fun h3 ↦ ?_
  have h4 : law.map data = unif := by
    rw [hp.map_eq, withDensity_congr_ae ((h2.1 h3).mono fun x hx ↦ congrArg ENNReal.ofReal hx),
      unif]
    rw [show (fun x ↦ ENNReal.ofReal (g x)) = I.indicator 1 from funext fun x ↦ by
      by_cases hx : x ∈ I <;> simp [hg, hx], withDensity_indicator_one hIm]
  have h5 := law_data_le
  rw [← Measure.map_apply measurable_data measurableSet_Ioi, h4, unif_Ioi (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  norm_num at h5

/-! ### The measure of independence -/

/-- The data as a process. -/
noncomputable def process (u : ℤ → ℝ) (t : ℕ) : ℝ :=
  data (sampleShift^[t] u)

theorem measurable_process (t : ℕ) : Measurable fun u ↦ process u t :=
  measurable_data.comp (measurable_sampleShift.iterate t)

/-- A bounded variable has a finite entropy at each precision. -/
theorem finiteLawEntropy_of_abs_le {z : (ℤ → ℝ) → ℝ} (hz : Measurable z) (h : ∀ u, |z u| ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) : FiniteLawEntropy (law.map fun u ↦ round (z u / ε)) :=
  finiteLawEntropy_round_of_bounded (hz.div_const ε) (C := 1 / 2 / ε) (ae_of_all _ fun u ↦ by
    rw [abs_div, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (h u) hε.le)

/-- The lower bound for the measure of independence of two successive data. -/
noncomputable def gap : ℝ :=
  -log (1 - 1 / 65536)

theorem gap_pos : 0 < gap :=
  neg_pos.2 (log_neg (by norm_num) (by norm_num))

theorem mul_round_bounds {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    y - ε / 2 ≤ ε * round (y / ε) ∧ ε * round (y / ε) ≤ y + ε / 2 := by
  have h1 := abs_le.1 (abs_sub_round (y / ε))
  have h2 : ε * (y / ε) = y := mul_div_cancel₀ y hε.ne'
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hε.le,
    mul_le_mul_of_nonneg_left h1.2 hε.le]

/-- Two successive data depend on each other: `x₀ > 13/64` and `x₁ < -13/64` do not occur together.
For all small precisions this bounds their measure of independence from below. -/
theorem gap_le_dependence {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 32) :
    gap ≤ truncatedDependence ε (dataVec 2) law := by
  have hm := measurable_dataVec 2
  have := isProbabilityMeasure_map_truncate_comp (P := law) hm ε
  set P := law.map fun u ↦ truncate ε (dataVec 2 u) with hP
  have hmarg : ∀ i : Fin 2, P.map (fun l ↦ l i) = law.map fun u ↦ round (dataVec 2 u i / ε) :=
    marginal_map_truncate hm ε
  have hfin : ∀ i : Fin 2, FiniteLawEntropy (P.map fun l ↦ l i) := fun i ↦ by
    rw [hmarg]
    exact finiteLawEntropy_of_abs_le ((measurable_pi_apply i).comp hm) (fun u ↦ abs_data_le _) hε
  let B : Fin 2 → Set ℤ := ![{l | 3 / 16 < ε * l}, {l | ε * l < -(3 / 16)}]
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ (B i).to_countable.measurableSet
  have hr : ∀ i : Fin 2, Measurable fun u ↦ round (dataVec 2 u i / ε) := fun i ↦
    (measurable_round_div ε).comp ((measurable_pi_apply i).comp hm)
  have hE : P (Set.univ.pi B) = 0 := by
    rw [hP, Measure.map_apply (measurable_truncate_comp hm ε) (MeasurableSet.univ_pi hBm)]
    refine measure_mono_null (t := ∅) (fun u hu ↦ ?_) measure_empty
    have h0 : 3 / 16 < ε * (round (data u / ε) : ℤ) := hu 0 trivial
    have h1 : ε * (round (data (sampleShift u) / ε) : ℤ) < -(3 / 16) := hu 1 trivial
    have h2 := (mul_round_bounds hε (data u)).2
    have h3 := (mul_round_bounds hε (data (sampleShift u))).1
    have h4 := (abs_le.1 (abs_clip_le (u 1))).1
    rw [data_shift] at h1 h3
    linarith
  refine neg_log_le_dependence hfin hE (by norm_num) ?_
  rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  have h0 : ENNReal.ofReal (1 / 256) ≤ (P.map fun l ↦ l 0) (B 0) := by
    have h1 := law_inter (A := Set.Iio (-(7 / 16))) (B := Set.Iio (-(7 / 16))) measurableSet_Iio
      measurableSet_Iio (show (1 : ℤ) ≠ 2 by norm_num)
    rw [unif_Iio (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at h1
    rw [show (1 / 256 : ℝ) = (-(7 / 16) + 1 / 2) * (-(7 / 16) + 1 / 2) by norm_num, ← h1, hmarg,
      Measure.map_apply (hr 0) (hBm 0)]
    refine measure_mono fun u hu ↦ ?_
    change 3 / 16 < ε * (round (data u / ε) : ℤ)
    have h2 := (mul_round_bounds hε (data u)).1
    have h3 := clip_lt (by norm_num) hu.1
    have h4 := clip_lt (by norm_num) hu.2
    have h5 := (abs_le.1 (abs_data_le (sampleShift (sampleShift u)))).1
    have h6 := data_eq u
    linarith
  have h1 : ENNReal.ofReal (1 / 256) ≤ (P.map fun l ↦ l 1) (B 1) := by
    have h1 := law_inter (A := Set.Ioi (7 / 16)) (B := Set.Ioi (7 / 16)) measurableSet_Ioi
      measurableSet_Ioi (show (2 : ℤ) ≠ 3 by norm_num)
    rw [unif_Ioi (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at h1
    rw [show (1 / 256 : ℝ) = (1 / 2 - 7 / 16) * (1 / 2 - 7 / 16) by norm_num, ← h1, hmarg,
      Measure.map_apply (hr 1) (hBm 1)]
    refine measure_mono fun u hu ↦ ?_
    change ε * (round (data (sampleShift u) / ε) : ℤ) < -(3 / 16)
    have h2 := (mul_round_bounds hε (data (sampleShift u))).2
    have h3 : 7 / 16 < clip (sampleShift u 1) := lt_clip (by norm_num) hu.1
    have h4 : 7 / 16 < clip (sampleShift u 2) := lt_clip (by norm_num) hu.2
    have h5 := (abs_le.1 (abs_data_le (sampleShift (sampleShift (sampleShift u))))).2
    have h6 := data_eq (sampleShift u)
    linarith
  have hp : ∀ i, IsProbabilityMeasure (P.map fun l ↦ l i) :=
      fun i ↦ isProbabilityMeasure_marginal P i
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h0
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_ofReal (by norm_num)] at h2 h3
  calc (1 / 65536 : ℝ) = 1 / 256 * (1 / 256) := by norm_num
    _ ≤ _ := mul_le_mul h2 h3 (by norm_num) ENNReal.toReal_nonneg

/-- The measure of independence per value of the data stays away from zero. -/
theorem eventually_gap_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 32) :
    ∀ᶠ N : ℕ in atTop, gap / 4 ≤ truncatedDependence ε (dataVec N) law / N := by
  have hfin : ∀ t, FiniteLawEntropy (law.map fun u ↦ round (process u t / ε)) := fun t ↦
    finiteLawEntropy_of_abs_le (measurable_process t) (fun u ↦ abs_data_le _) hε
  have hst : ∀ u k, process u (0 + k) = data (sampleShift^[k] u) := fun u k ↦ by
    rw [zero_add, process]
  have hsm := ergodic_shift.toMeasurePreserving
  have hblock : ∀ N, blockEntropy ε process law 0 N = truncatedEntropy ε (dataVec N) law :=
    fun N ↦ by simp only [blockEntropy, zero_add]; rfl
  have hR : ∀ N, truncatedDependence ε (dataVec N) law =
      ∑ t ∈ range N, truncatedEntropy₁ ε (fun u ↦ process u t) law -
        truncatedEntropy ε (dataVec N) law := fun N ↦ by
    rw [(truncatedDependence_eq (measurable_dataVec N) fun i ↦ hfin i).2,
      ← Fin.sum_univ_eq_sum_range fun t ↦ truncatedEntropy₁ ε (fun u ↦ process u t) law]
    rfl
  have hH : ∀ t, truncatedEntropy₁ ε (fun u ↦ process u t) law = truncatedEntropy₁ ε data law :=
    fun t ↦ by
      have h2 : Measurable fun u ↦ round (data u / ε) :=
          (measurable_round_div ε).comp measurable_data
      rw [truncatedEntropy₁, show (fun u ↦ round (process u t / ε)) =
        (fun u ↦ round (data u / ε)) ∘ sampleShift^[t] from rfl,
        ← Measure.map_map h2 (hsm.iterate t).measurable, (hsm.iterate t).map_eq, truncatedEntropy₁]
  simp only [hH, sum_const, card_range, nsmul_eq_mul] at hR
  have h1 := eventually_blockEntropy_div_le hsm hst measurable_process hfin two_ne_zero
    (show 0 < gap / 4 by linarith [gap_pos])
  have h2 := gap_le_dependence hε hε'
  filter_upwards [h1, eventually_gt_atTop 0] with N h3 hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hblock, hblock] at h3
  rw [hR, sub_div, mul_div_cancel_left₀ _ hN'.ne']
  rw [hR] at h2
  push_cast at h2 h3
  linarith

/-! ### The two models -/

/-- The linear model (4.1) with one coefficient: `x_t + a x_{t-1} = e_t`. -/
noncomputable def model (a : ℝ) : DynamicModel 1 0 :=
  DynamicModel.linear fun _ ↦ a

theorem noise_zero (a : ℝ) (x : ℕ → ℝ) : (model a).noise x 0 = x 0 := by
  rw [model, DynamicModel.noise_linear, residual]
  simp [lag]

theorem noise_succ (a : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    (model a).noise x (t + 1) = x (t + 1) + a * x t := by
  rw [model, DynamicModel.noise_linear, residual]
  simp [lag]

theorem noise_model_zero (x : ℕ → ℝ) (t : ℕ) : (model 0).noise x t = x t := by
  cases t
  · exact noise_zero _ _
  · rw [noise_succ, zero_mul, add_zero]

/-- The noise of the model `x_t = 2 x_{t-1} + e_t` is, from the second value on, the independent
uniform sequence. -/
theorem noise_model_neg_two (u : ℤ → ℝ) (t : ℕ) :
    (model (-2)).noise (process u) (t + 1) = clip (u (t + 1)) := by
  have h : sampleShift^[t] u 1 = u (t + 1) := by rw [iterate_sampleShift, add_comm]
  rw [noise_succ, process, process, Function.iterate_succ_apply', data_shift, h]
  ring

theorem abs_noise_le (u : ℤ → ℝ) (t : ℕ) : |(model (-2)).noise (process u) t| ≤ 1 / 2 := by
  cases t
  · rw [noise_zero]; exact abs_data_le _
  · rw [noise_model_neg_two]; exact abs_clip_le _

theorem measurable_noise (a : ℝ) (t : ℕ) : Measurable fun u ↦ (model a).noise (process u) t :=
  ((DynamicModel.volumePreserving_linear _).measurable_noise t).comp
    (Measurable.of_eval measurable_process)

/-- The measure of independence of the noise of the second model is bounded: only its first value
depends on the others. -/
theorem dependence_noise_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    truncatedDependence ε (fun u (t : Fin (N + 1)) ↦ (model (-2)).noise (process u) t) law ≤
      truncatedEntropy₁ ε data law := by
  set e : (ℤ → ℝ) → ℕ → ℝ := fun u ↦ (model (-2)).noise (process u) with he
  have hem : ∀ t, Measurable fun u ↦ e u t := measurable_noise (-2)
  have hfin : ∀ t, FiniteLawEntropy (law.map fun u ↦ round (e u t / ε)) := fun t ↦
    finiteLawEntropy_of_abs_le (hem t) (fun u ↦ abs_noise_le u t) hε
  have hm1 : Measurable fun u (t : Fin (N + 1)) ↦ e u t := Measurable.of_eval fun t ↦ hem t
  have hm2 : Measurable fun u (t : Fin N) ↦ e u (t + 1) := Measurable.of_eval fun t ↦ hem _
  obtain ⟨h1, h2⟩ := truncatedDependence_eq (P := law) hm1 fun i ↦ hfin i
  obtain ⟨h3, h4⟩ := truncatedDependence_eq (P := law) hm2 fun i ↦ hfin _
  have hp1 := isProbabilityMeasure_map_truncate_comp (P := law) hm1 ε
  have hp2 := isProbabilityMeasure_map_truncate_comp (P := law) hm2 ε
  have h5 : truncatedDependence ε (fun u (t : Fin N) ↦ e u (t + 1)) law = 0 := by
    have h6 : iIndepFun (fun (t : Fin N) u ↦ round (e u (t + 1) / ε)) law := by
      have h7 := (iIndepFun_eval.precomp (g := fun t : Fin N ↦ ((t : ℕ) : ℤ) + 1) fun i j hij ↦
        Fin.ext (by simpa using hij)).comp (fun _ y ↦ round (clip y / ε)) fun _ ↦
          (measurable_round_div ε).comp continuous_clip.measurable
      refine h7.congr fun t ↦ ae_of_all _ fun u ↦ ?_
      simp only [he, noise_model_neg_two, Function.comp_apply]
    have h8 := (iIndepFun_iff_map_fun_eq_pi_map
      fun t : Fin N ↦ ((measurable_round_div ε).comp (hem (t + 1))).aemeasurable).1 h6
    refine (dependence_nonneg_and_eq_zero_iff fun i ↦ ?_).2.2 ?_
    · rw [marginal_map_truncate hm2]; exact hfin _
    · refine h8.trans ?_
      congr 1
      funext i
      exact (marginal_map_truncate hm2 ε i).symm
  have h6 := (lawEntropy_map_le (fun (l : Fin (N + 1) → ℤ) (t : Fin N) ↦ l t.succ) h1).2
  rw [Measure.map_map (measurable_of_countable _) (measurable_truncate_comp hm1 ε)] at h6
  have h7 : truncatedEntropy ε (fun u (t : Fin N) ↦ e u (t + 1)) law ≤
      truncatedEntropy ε (fun u (t : Fin (N + 1)) ↦ e u t) law := h6
  have h8 : truncatedEntropy₁ ε (fun u ↦ e u 0) law = truncatedEntropy₁ ε data law := by
    simp only [he, noise_zero]
    rfl
  rw [h2, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, h8]
  linarith

end UnstableModel

open UnstableModel

/-- **The least length need not give the most independent noise in the limit `N = ∞`**
(`rem:limit-counterexample`). There are stationary ergodic data `x_t = ξ(T^t ω)`, bounded and with
joint densities of finite entropy, and two linear models (4.1) with one coefficient, `x_t = e_t` and
`x_t = 2 x_{t-1} + e_t`, with the following property. For all small `ε`, almost surely for all large
`N`, the length (3.3) is smaller for the first model, each model being used with the density of its
stationary noise and with any second terms `ℓ₁` and `ℓ₂` that are small compared with `N`. But the
measure of independence `(1/N) R_ε(e₁, …, e_N)` is smaller for the second one, by at least a number
`c > 0` that does not depend on `ε` and `N`. -/
theorem minimizing_parameter_fixed_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : Ω → Ω) (ξ : Ω → ℝ)
      (f : ∀ N, (Fin N → ℝ) → ℝ) (p₁ p₂ : ℝ → ℝ), IsProbabilityMeasure P ∧ Ergodic T P ∧
      Measurable ξ ∧ (∀ ω, |ξ ω| ≤ 1 / 2) ∧
      (∀ N, HasEntropy (fun ω (t : Fin N) ↦ ξ (T^[t] ω)) (f N) P) ∧
      let e₁ := fun ω ↦ (DynamicModel.linear (n := 1) (m := 0) fun _ ↦ 0).noise fun t ↦ ξ (T^[t] ω)
      let e₂ := fun ω ↦ (DynamicModel.linear (n := 1) (m := 0) fun _ ↦ -2).noise fun t ↦ ξ (T^[t] ω)
      IsDensityOf p₁ (fun ω ↦ e₁ ω 1) P volume ∧ Integrable (fun y ↦ negMulLog (p₁ y)) ∧
      IsDensityOf p₂ (fun ω ↦ e₂ ω 1) P volume ∧ Integrable (fun y ↦ negMulLog (p₂ y)) ∧
      ∃ c > 0, ∀ ℓ₁ ℓ₂ : ℕ → ℝ, Tendsto (fun N : ℕ ↦ ℓ₁ N / N) atTop (𝓝 0) →
        Tendsto (fun N : ℕ ↦ ℓ₂ N / N) atTop (𝓝 0) →
          ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
            extNoiseLength N ε p₁ (e₁ ω) + ℓ₁ N < extNoiseLength N ε p₂ (e₂ ω) + ℓ₂ N ∧
              truncatedDependence ε (fun ω (t : Fin N) ↦ e₂ ω t) P / N + c ≤
                truncatedDependence ε (fun ω (t : Fin N) ↦ e₁ ω t) P / N := by
  choose f hf using exists_hasEntropy
  obtain ⟨p₁, hp₁, hpi₁⟩ := exists_isDensityOf_data
  have hvol : volume (Set.Icc (-(1 / 2)) (1 / 2) : Set ℝ) = 1 := by rw [Real.volume_Icc]; norm_num
  have he₁ : ∀ u t, (model 0).noise (process u) t = process u t := fun u t ↦ noise_model_zero _ t
  have hlaw₁ : law.map (fun u ↦ (model 0).noise (process u) 1) = law.map data := by
    simp only [he₁]
    rw [show (fun u ↦ process u 1) = data ∘ sampleShift from rfl,
      ← Measure.map_map measurable_data measurable_sampleShift,
      ergodic_shift.toMeasurePreserving.map_eq]
  have hu : pdf.IsUniform (fun u ↦ (model (-2)).noise (process u) 1)
      (Set.Icc (-(1 / 2)) (1 / 2)) law
      volume := by
    have h1 : ∀ u, (model (-2)).noise (process u) 1 = clip (u 1) := fun u ↦ by
      simpa using noise_model_neg_two u 0
    simp only [pdf.IsUniform, h1, ProbabilityTheory.cond, hvol, inv_one, one_smul]
    refine ⟨(continuous_clip.measurable.comp (measurable_pi_apply 1)).aemeasurable, ?_⟩
    rw [show (fun u : ℤ → ℝ ↦ clip (u 1)) = clip ∘ fun u ↦ u 1 from rfl,
      ← Measure.map_map continuous_clip.measurable (measurable_pi_apply 1), map_eval, map_clip]
    rfl
  obtain ⟨hp₂, hpi₂, hh₂⟩ := isDensityOf_of_isUniform hu measurableSet_Icc (by rw [hvol]; simp)
    (by rw [hvol]; simp)
  set p₂ := (Set.Icc (-(1 / 2)) (1 / 2) : Set ℝ).indicator
    fun _ : ℝ ↦ ((volume (Set.Icc (-(1 / 2)) (1 / 2) : Set ℝ)).toReal)⁻¹ with hp₂'
  rw [hvol, ENNReal.toReal_one, log_one] at hh₂
  have hp₁' : IsDensityOf p₁ (fun u ↦ (model 0).noise (process u) 1) law volume :=
    ⟨hp₁.nonneg, hp₁.aemeasurable, hlaw₁.trans hp₁.map_eq⟩
  have hneg := diffEntropy_data_neg hp₁ hpi₁
  refine ⟨ℤ → ℝ, inferInstance, law, sampleShift, data, f, p₁, p₂, inferInstance, ergodic_shift,
    measurable_data, abs_data_le, hf, hp₁', hpi₁, hp₂, hpi₂, gap / 8, by linarith [gap_pos],
    fun ℓ₁ ℓ₂ hℓ₁ hℓ₂ ↦ ?_⟩
  have hpos₁ : ∀ᵐ u ∂law, ∀ t, 0 < p₁ ((model 0).noise (process u) t) := ae_all_iff.2 fun t ↦ by
    simp only [he₁]
    exact (ergodic_shift.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae
      (hp₁.ae_pos measurable_data)
  have hpos₂ : ∀ u t, 0 < p₂ ((model (-2)).noise (process u) t) := fun u t ↦ by
    rw [hp₂', Set.indicator_of_mem (abs_le.1 (abs_noise_le u t)), hvol]
    simp
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num)] with ε hε
  have hS : ∀ a : ℝ, ∀ p : ℝ → ℝ, IsDensityOf p (fun u ↦ (model a).noise (process u) 1) law volume →
      Integrable (fun y ↦ negMulLog (p y)) → ∀ᵐ u ∂law, Tendsto (fun N : ℕ ↦
        (∑ t ∈ range N, -log (ε * p ((model a).noise (process u) t))) / N) atTop
          (𝓝 (diffEntropy p - log ε)) := fun a p hp hpi ↦
    ae_tendsto_average_neg_log_self ergodic_shift (measurable_noise a 1) hp hpi
      (e := fun u ↦ (model a).noise (process u)) (t₀ := 1)
      (fun u k ↦ noise_iterate (T := sampleShift) (ξ := data) (M := model a) u k) hε.1
  have hD : ∀ᶠ N : ℕ in atTop,
      truncatedDependence ε (fun u (t : Fin N) ↦ (model (-2)).noise (process u) t) law / N ≤
        gap / 8 := by
    have h1 : Tendsto (fun N : ℕ ↦ truncatedEntropy₁ ε data law / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < gap / 8 by linarith [gap_pos])),
      eventually_gt_atTop 0] with N h1 hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact (div_le_div_of_nonneg_right (dependence_noise_le hε.1 N) (Nat.cast_nonneg _)).trans h1.le
  filter_upwards [hS 0 p₁ hp₁' hpi₁, hS (-2) p₂ hp₂ hpi₂, hpos₁] with u h1 h2 hu
  have h3 := (h1.add hℓ₁).sub (h2.add hℓ₂)
  filter_upwards [h3.eventually (gt_mem_nhds (show _ < (0 : ℝ) by linarith)), hD,
    eventually_gap_le hε.1 hε.2, eventually_gt_atTop 0] with N h4 h5 h6 hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · rw [← add_div, ← add_div, ← sub_div, div_lt_iff₀ hN', zero_mul, sub_neg] at h4
    change extNoiseLength N ε p₁ ((model 0).noise (process u)) + ℓ₁ N <
      extNoiseLength N ε p₂ ((model (-2)).noise (process u)) + ℓ₂ N
    rw [extNoiseLength_of_pos hε.1 fun t _ ↦ hu t, extNoiseLength_of_pos hε.1 fun t _ ↦ hpos₂ u t]
    exact_mod_cast h4
  · have h7 : (fun u (t : Fin N) ↦ (model 0).noise (process u) t) = dataVec N :=
      funext fun u ↦ funext fun t ↦ he₁ u t
    change truncatedDependence ε (fun u (t : Fin N) ↦ (model (-2)).noise (process u) t) law / N +
      gap / 8 ≤ truncatedDependence ε (fun u (t : Fin N) ↦ (model 0).noise (process u) t) law / N
    rw [h7]
    linarith

end Rissanen1978
