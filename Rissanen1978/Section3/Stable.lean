module

public import Rissanen1978.Basic.InformationTheory.UniformLaw
public import Rissanen1978.Section3.FixedPrecision
public import InformationTheory.Ensembles.OutputDensity
public import Mathlib.Analysis.Complex.JensenFormula

/-! # The limit of many observations for stable autoregressive models

For the linear models (4.1) with `m = 0` the stationary noise is the output of a filter applied to
the data. By Shannon's theorem on the entropy behind a filter, the entropy per value of the noise
exceeds that of the data by the mean of `log |1 + a₁ z + ⋯ + aₙ zⁿ|` over the unit circle. When the
polynomial has no zero in the open unit disc, as for a stable model, this mean is zero. The model
with the least length is then at most as dependent as this model, in the limit of many observations
at a fixed small precision (`minimizing_parameter_fixed`), if the density of this model is positive
at the first values of its noise. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory Finset

namespace Rissanen1978

/-- The nearest integer to a square integrable variable has a finite entropy. -/
theorem finiteLawEntropy_round_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Ω → ℝ} (hz : Measurable z) (h : Integrable (fun ω ↦ z ω ^ 2) P) :
    FiniteLawEntropy (P.map fun ω ↦ round (z ω)) := by
  have hm : Measurable fun ω ↦ round (z ω) := by
    have := (measurable_round_div 1).comp hz
    simp only [Function.comp_def, div_one] at this
    exact this
  have hP : IsProbabilityMeasure (P.map fun ω ↦ round (z ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  set ν := P.map fun ω ↦ round (z ω) with hν
  have h1 : Integrable (fun k : ℤ ↦ (k : ℝ) ^ 2) ν := by
    rw [hν, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable hm.aemeasurable]
    refine Integrable.mono' ((h.const_mul 2).add (integrable_const (1 / 2 : ℝ)))
      ((measurable_of_countable fun k : ℤ ↦ (k : ℝ) ^ 2).comp hm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have h2 := abs_le.1 (abs_sub_round (z ω))
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (z ω + (z ω - round (z ω))),
      mul_nonneg (sub_nonneg.2 h2.1) (sub_nonneg.2 h2.2)]
  have h2 := (integrable_iff_summable_measureReal fun k ↦ measure_ne_top ν _).1 h1
  have h3 : Summable fun k : ℤ ↦ 1 / (1 + (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (((summable_one_div_int_pow (p := 2)).2 one_lt_two).add
        (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0)
          fun k hk ↦ by simpa using hk))
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      simp only [hk, ite_false, add_zero]
      exact one_div_le_one_div_of_le this (by linarith)
  refine Summable.of_nonneg_of_le (fun k ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one)
    (fun k ↦ ?_) (h2.add h3)
  have h4 := negMulLog_add_mul_log_le (a := ν.real {k}) (b := 1 / (1 + (k : ℝ) ^ 2))
    measureReal_nonneg (by positivity) fun h ↦ absurd h (by positivity)
  have h5 : -log (1 / (1 + (k : ℝ) ^ 2)) ≤ (k : ℝ) ^ 2 := by
    rw [one_div, log_inv, neg_neg]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + (k : ℝ) ^ 2 by positivity)]
  have h6 := mul_le_mul_of_nonneg_left h5 (measureReal_nonneg (μ := ν) (s := {k}))
  linarith [measureReal_nonneg (μ := ν) (s := {k})]

section Filter

variable {n : ℕ} (a : Fin n → ℝ)

/-- The polynomial `1 + a₁ z + ⋯ + aₙ zⁿ` of the model `x_t + a₁ x_{t-1} + ⋯ + aₙ x_{t-n} = e_t`. -/
noncomputable def arPolynomial (z : ℂ) : ℂ :=
  1 + ∑ i : Fin n, (a i : ℂ) * z ^ ((i : ℕ) + 1)

/-- The impulse response `1, a₁, …, aₙ` of the filter that computes the noise from the data. -/
noncomputable def arResponse (j : ℤ) : ℝ :=
  (if j = 0 then 1 else 0) + ∑ i : Fin n, if j = (i : ℕ) + 1 then a i else 0

theorem hasSum_arResponse {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (F : ℤ → E) :
    HasSum (fun j ↦ algebraMap ℝ E (arResponse a j) * F j)
      (F 0 + ∑ i : Fin n, algebraMap ℝ E (a i) * F ((i : ℕ) + 1)) := by
  have h1 : ∀ (k : ℤ) (b : ℝ), HasSum (fun j ↦ algebraMap ℝ E (if j = k then b else 0) * F j)
      (algebraMap ℝ E b * F k) := fun k b ↦ by
    have h2 := hasSum_ite_eq k (algebraMap ℝ E b * F k)
    refine (congrArg (HasSum · _) (funext fun j ↦ ?_)).mpr h2
    split_ifs with h
    · rw [h]
    · rw [map_zero, zero_mul]
  have h3 := (h1 0 1).add (hasSum_sum (s := univ) fun (i : Fin n) _ ↦ h1 ((i : ℕ) + 1) (a i))
  rw [map_one, one_mul] at h3
  refine (congrArg (HasSum · _) (funext fun j ↦ ?_)).mpr h3
  rw [arResponse, map_add, map_sum, add_mul, Finset.sum_mul]

theorem summable_arResponse : Summable (arResponse a) := by
  simpa using (hasSum_arResponse a fun _ ↦ (1 : ℝ)).summable

theorem freqResponse_arResponse (ν : ℝ) :
    freqResponse (arResponse a) ν = arPolynomial a (circleMap 0 1 (-(2 * π * ν))) := by
  have h := (hasSum_arResponse a fun j : ℤ ↦ Complex.exp (-(2 * π * Complex.I * j * ν))).tsum_eq
  rw [freqResponse]
  refine h.trans ?_
  rw [arPolynomial]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring

theorem analyticOnNhd_arPolynomial (s : Set ℂ) : AnalyticOnNhd ℂ (arPolynomial a) s := fun z _ ↦ by
  unfold arPolynomial
  fun_prop

/-- For a polynomial without zeros in the open unit disc, the mean of the logarithm of the frequency
response is zero. This is Jensen's formula: a zero on the unit circle contributes `log 1 = 0`. -/
theorem integral_log_freqResponse (h : ∀ z : ℂ, ‖z‖ < 1 → arPolynomial a z ≠ 0) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖freqResponse (arResponse a) ν‖ = 0 := by
  have h0 : arPolynomial a 0 = 1 := by simp [arPolynomial]
  have hA := analyticOnNhd_arPolynomial a (Metric.closedBall 0 |1|)
  have h1 : circleAverage (fun z ↦ log ‖arPolynomial a z‖) 0 1 = 0 := by
    rw [hA.circleAverage_log_norm (by rw [h0]; exact one_ne_zero), h0, norm_one, log_one, add_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun u ↦ ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
    · by_cases hz : arPolynomial a u = 0
      · have h1 : ‖u‖ = 1 := le_antisymm (by simpa using hu) (not_lt.1 fun h2 ↦ h u h2 hz)
        simp [h1]
      · have h1 : (MeromorphicOn.divisor (arPolynomial a) (Metric.closedBall 0 |1|)) u = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu,
            (hA u hu).analyticOrderAt_eq_zero.2 hz]
          simp
        rw [h1]
        simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  rw [circleAverage_def, smul_eq_zero] at h1
  have h2 := h1.resolve_left (inv_ne_zero two_pi_pos.ne')
  set g : ℝ → ℝ := fun θ ↦ log ‖arPolynomial a (circleMap 0 1 θ)‖ with hg
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    rw [hg]; simp only [periodic_circleMap 0 1 θ]
  have h3 := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, h2, show -π + 2 * π = π by ring] at h3
  have h4 := intervalIntegral.integral_comp_mul_left (a := -1 / 2) (b := 1 / 2) g
    (neg_ne_zero.2 two_pi_pos.ne')
  rw [show -(2 * π) * (-1 / 2) = π by ring, show -(2 * π) * (1 / 2) = -π by ring,
    intervalIntegral.integral_symm (-π) π, h3, neg_zero, smul_zero] at h4
  rw [← h4]
  refine intervalIntegral.integral_congr fun ν _ ↦ ?_
  simp only [hg, freqResponse_arResponse, neg_mul]

theorem intervalIntegrable_log_freqResponse :
    IntervalIntegrable (fun ν ↦ log ‖freqResponse (arResponse a) ν‖) volume (-1 / 2) (1 / 2) := by
  have hf : MeromorphicOn (fun ν : ℝ ↦ freqResponse (arResponse a) ν)
      (Set.uIcc (-1 / 2) (1 / 2)) := by
    intro ν _
    refine AnalyticAt.meromorphicAt ?_
    simp only [freqResponse_arResponse, arPolynomial, circleMap]
    have h1 : AnalyticAt ℝ (fun ν : ℝ ↦ Complex.exp (((-(2 * π * ν) : ℝ) : ℂ) * Complex.I)) ν := by
      have h2 : AnalyticAt ℝ (fun ν : ℝ ↦ -(2 * π * ν)) ν := by fun_prop
      exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
        (((Complex.ofRealCLM.analyticAt _).comp h2).mul analyticAt_const)
    refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ?_)
    exact (analyticAt_const.add (analyticAt_const.mul h1)).pow _
  exact hf.intervalIntegrable_log_norm

/-- The frequency response vanishes at countably many points at most. -/
theorem ae_freqResponse_ne_zero : ∀ᵐ ν : ℝ, freqResponse (arResponse a) ν ≠ 0 := by
  let p : Polynomial ℂ := 1 + ∑ i : Fin n, Polynomial.C (a i : ℂ) * Polynomial.X ^ ((i : ℕ) + 1)
  have hp : ∀ z, p.eval z = arPolynomial a z := fun z ↦ by
    simp [p, arPolynomial, Polynomial.eval_finsetSum]
  have hp0 : p ≠ 0 := fun h ↦ by
    have := hp 0
    rw [h] at this
    simp [arPolynomial] at this
  have hfin : {z : ℂ | arPolynomial a z = 0}.Countable :=
    (p.rootSet_finite ℂ).countable.mono fun z hz ↦ by
      rw [Polynomial.mem_rootSet]
      exact ⟨hp0, by simpa [← hp] using hz⟩
  have h1 := (hfin.preimage_circleMap 0 one_ne_zero).preimage
    (f := fun ν : ℝ ↦ -(2 * π * ν)) (fun x y h ↦ by
      have := two_pi_pos.ne'
      simpa [this, pi_ne_zero] using h)
  rw [ae_iff]
  refine measure_mono_null (fun ν hν ↦ ?_) (h1.measure_zero volume)
  simpa [freqResponse_arResponse] using hν

/-- The noise of the model is, from the time `n` on, the output of the filter applied to the data.
-/
theorem noise_eq_filterSeq (x : ℤ → ℝ) (t : ℕ) :
    (DynamicModel.linear (n := n) (m := 0) (Sum.elim a Fin.elim0)).noise (fun s ↦ x s) (n + t) =
      filterSeq (arResponse a) (fun k x ↦ x k) ((n : ℤ) + t) x := by
  have h := (hasSum_arResponse a fun j : ℤ ↦ x ((n : ℤ) + t - j)).tsum_eq
  rw [filterSeq]
  refine Eq.trans ?_ h.symm
  rw [DynamicModel.noise_linear, residual]
  simp only [univ_eq_empty, sum_empty, sub_zero, Sum.elim_inl, Algebra.algebraMap_self,
    RingHom.id_apply]
  have h1 : ∀ i : Fin n, lag (fun s : ℕ ↦ x s) (n + t) i = x ((n : ℤ) + t - ((i : ℕ) + 1)) :=
    fun i ↦ by
      have hi := i.2
      rw [lag, ite_eq_left (by omega)]
      congr 1
      omega
  simp only [h1, Nat.cast_add]

end Filter

/-- The entropy of the stationary noise of an autoregressive model whose polynomial has no zero in
the open unit disc: some blocks of it have an entropy per value that is not larger than that of the
data, up to `η`. This is Shannon's theorem on the entropy behind a filter. -/
theorem exists_block_entropy_le {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving sampleShift μ μ) (h₂ : Integrable (fun x : ℤ → ℝ ↦ x 0 ^ 2) μ)
    {f : ∀ N, (Fin N → ℝ) → ℝ} (hf : ∀ N, HasEntropy (fun (x : ℤ → ℝ) (t : Fin N) ↦ x t) (f N) μ)
    {H : ℝ} (hH : Tendsto (fun N : ℕ ↦ diffEntropy (f N) / N) atTop (𝓝 H)) {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ z : ℂ, ‖z‖ < 1 → arPolynomial a z ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ k ≠ 0, ∃ g : (Fin k → ℝ) → ℝ,
      HasEntropy (fun x (i : Fin k) ↦
        (DynamicModel.linear (n := n) (m := 0) (Sum.elim a Fin.elim0)).noise
        (fun s ↦ x s) (n + i)) g μ ∧
        ∀ᶠ N : ℕ in atTop, diffEntropy g / k ≤ diffEntropy (f N) / N + 0 + η := by
  set X : ℤ → (ℤ → ℝ) → ℝ := fun k x ↦ x k with hX
  have hXm : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hlaw : sampleLaw X μ = μ := Measure.map_id
  have hstat : IsStationarySequence X μ := by rwa [IsStationarySequence, hlaw]
  have hsum := summable_arResponse a
  have hR := memLp_freqResponse hsum
  have hZ : IsFilterOutput (fun j ↦ (impulseResponse (freqResponse (arResponse a)) j).re) X
      (filterSeq (arResponse a) X) μ := by
    have h1 : (fun j ↦ (impulseResponse (freqResponse (arResponse a)) j).re) = arResponse a := by
      ext j
      rw [impulseResponse_freqResponse hsum, Complex.ofReal_re]
    rw [h1]
    exact isFilterOutput_filterSeq hXm hstat h₂ hsum
  obtain ⟨q, hq, hqi, hqH⟩ := HasDiffEntropyRate.exists_of_isFilterOutput (p := f) hH hXm hstat h₂
    (fun N ↦ ⟨(hf N).isDensityOf.nonneg, (hf N).isDensityOf.aemeasurable,
      (hf N).isDensityOf.map_eq⟩)
    (fun N ↦ (hf N).integrable) hR (freqResponse_neg _)
    (intervalIntegrable_log_freqResponse a) (ae_restrict_of_ae (ae_freqResponse_ne_zero a)) hZ
  rw [integral_log_freqResponse a ha, add_zero] at hqH
  have h1 : ∀ᶠ k : ℕ in atTop, diffEntropy (q k) / k < H + η / 2 :=
    Tendsto.eventually hqH (gt_mem_nhds (by linarith))
  obtain ⟨k, hk, hk0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  refine ⟨k, hk0.ne', q k, ⟨?_, ⟨(hq k).1, (hq k).2.1, ?_⟩, hqi k⟩, ?_⟩
  · refine Measurable.of_eval fun i ↦ ?_
    exact ((DynamicModel.volumePreserving_linear _).measurable_noise _).comp
      (Measurable.of_eval fun s ↦ measurable_pi_apply _)
  · have h2 : (fun x (i : Fin k) ↦
      (DynamicModel.linear (n := n) (m := 0) (Sum.elim a Fin.elim0)).noise
        (fun s ↦ x s) (n + i)) =
        sampleBlock (filterSeq (arResponse a) X) k ∘ sampleShift^[n] := by
      funext x i
      rw [noise_eq_filterSeq, Function.comp_apply, sampleBlock, filterSeq, filterSeq]
      refine tsum_congr fun j ↦ ?_
      rw [hX]
      simp only [iterate_sampleShift]
      congr 2
      ring
    have h3 : Measurable (sampleBlock (filterSeq (arResponse a) X) k) := by
      refine Measurable.of_eval fun i ↦ ?_
      have h4 : ∀ x, sampleBlock (filterSeq (arResponse a) X) k x i =
          x (i : ℕ) + ∑ l : Fin n, a l * x (((i : ℕ) : ℤ) - ((l : ℕ) + 1)) := fun x ↦ by
        have h := (hasSum_arResponse a fun j : ℤ ↦ x (((i : ℕ) : ℤ) - j)).tsum_eq
        rw [sub_zero] at h
        exact h
      simp only [h4]
      fun_prop
    rw [h2, ← Measure.map_map h3 (hμ.iterate n).measurable, (hμ.iterate n).map_eq]
    exact (hq k).2.2
  · filter_upwards [hH.eventually (lt_mem_nhds (show H - η / 2 < H by linarith))] with N hN
    linarith

/-- **The minimizing parameters in the limit, for linear models** (`rem:limit-minimizer`). Let the
data be a stationary ergodic sequence with a finite second moment, whose first `N` values have a
density `f N` with an entropy `h(f N)` such that `h(f N) / N` has a finite limit. Let `θ` range over
finitely many models (4.1) with `m = 0`, each used with the density `p θ` of its stationary noise,
which has a finite entropy, and let the second term `ℓ` of the length be small compared with `N`.
Then, for every `η > 0` and all small `ε`, almost surely for all large `N` a model with the least
length (3.3) has a measure of independence `(1/N) R_ε(e₁, …, e_N)` at most that of `θ'` plus `η`,
for each model `θ'` with two properties. The polynomial `1 + a₁ z + ⋯ + aₙ zⁿ` has no zero in the
open unit disc: this holds for the stable models, which have no zero in the closed disc, and also
for models such as `x_t = x_{t-1} + e_t`. And the density of `θ'` is positive at the first `n`
values of its noise for the data at hand, as a normal density always is.

The print has no condition on the models. A zero in the open disc can make the claim false:
`minimizing_parameter_fixed_counterexample`. The first `n` values of the noise have another
distribution than the later ones, by the initial conditions `x_i = 0`. When the density vanishes at
one of them, the length of `θ'` is infinite for all large `N`, however independent its noise is.

Departure from the paper: the paper passes from one `N` to the limit without an argument. For a
fixed precision this needs that the stationary noise of `θ'` has no more entropy per value than the
data, which Shannon's theorem on the entropy behind a filter gives when there is no zero in the open
disc. -/
theorem minimizing_parameter_stable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]
    (hμ : Ergodic sampleShift μ) (h₂ : Integrable (fun x : ℤ → ℝ ↦ x 0 ^ 2) μ)
    {f : ∀ N, (Fin N → ℝ) → ℝ} (hf : ∀ N, HasEntropy (fun (x : ℤ → ℝ) (t : Fin N) ↦ x t) (f N) μ)
    {H : ℝ} (hH : Tendsto (fun N : ℕ ↦ diffEntropy (f N) / N) atTop (𝓝 H)) {Θ : Type*} [Finite Θ]
    {n : Θ → ℕ} (a : ∀ θ, Fin (n θ) → ℝ) {e : Θ → (ℤ → ℝ) → ℕ → ℝ}
    (he : ∀ θ x, e θ x = residual (m := 0) (Sum.elim (a θ) Fin.elim0) fun s ↦ x s) {p : Θ → ℝ → ℝ}
    (hp : ∀ θ, IsDensityOf (p θ) (fun x ↦ e θ x (n θ)) μ volume)
    (hpi : ∀ θ, Integrable fun y ↦ negMulLog (p θ y)) {ℓ : Θ → ℕ → ℝ}
    (hℓ : ∀ θ, Tendsto (fun N : ℕ ↦ ℓ θ N / N) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ x ∂μ, ∀ᶠ N : ℕ in atTop, ∀ θ,
      (∀ θ', extNoiseLength N ε (p θ) (e θ x) + ℓ θ N ≤
        extNoiseLength N ε (p θ') (e θ' x) + ℓ θ' N) →
      ∀ θ', (∀ z : ℂ, ‖z‖ < 1 → arPolynomial (a θ') z ≠ 0) →
        (∀ t < n θ', 0 < p θ' (e θ' x t)) →
        truncatedDependence ε (fun x (t : Fin N) ↦ e θ x t) μ / N ≤
          truncatedDependence ε (fun x (t : Fin N) ↦ e θ' x t) μ / N + η := by
  have : Countable Θ := Finite.to_countable
  set M : ∀ θ, DynamicModel (n θ) 0 :=
      fun θ ↦ DynamicModel.linear (Sum.elim (a θ) Fin.elim0) with hM
  have hv : ∀ θ, (M θ).VolumePreserving := fun θ ↦ DynamicModel.volumePreserving_linear _
  have hshift : ∀ x : ℤ → ℝ, (fun s : ℕ ↦ sampleShift^[s] x 0) = fun s : ℕ ↦ x s := fun x ↦ by
    funext s
    rw [iterate_sampleShift, zero_add]
  have he' : ∀ θ x, e θ x = (M θ).noise fun s ↦ sampleShift^[s] x 0 := fun θ x ↦ by
    rw [he, hM, DynamicModel.noise_linear, hshift]
  have hsq : ∀ t : ℕ, Integrable (fun x : ℤ → ℝ ↦ x t ^ 2) μ := fun t ↦ by
    have h1 := (hμ.toMeasurePreserving.iterate t).integrable_comp_of_integrable h₂
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, iterate_sampleShift, zero_add]
  have hem : ∀ θ t, Measurable fun x ↦ e θ x t := fun θ t ↦ by
    simp only [he']
    exact ((hv θ).measurable_noise t).comp (Measurable.of_eval fun s ↦
      (measurable_pi_apply 0).comp (hμ.measurable.iterate s))
  have hL2 : ∀ θ t, MemLp (fun x ↦ e θ x t) 2 μ := fun θ t ↦ by
    have h1 : ∀ s : ℕ, MemLp (fun x : ℤ → ℝ ↦ x s) 2 μ := fun s ↦
      (memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).2 (hsq s)
    have h2 : ∀ x, e θ x t = x t + ∑ i, a θ i * lag (fun s : ℕ ↦ x s) t i := fun x ↦ by
      rw [he, residual]
      simp only [univ_eq_empty, sum_empty, sub_zero, Sum.elim_inl]
    simp only [h2]
    refine (h1 t).add (memLp_finsetSum _ fun i _ ↦ ?_)
    unfold lag
    split_ifs
    · exact (h1 _).const_mul _
    · simp
  have hfin : ∀ θ t, FiniteLawEntropy (μ.map fun x ↦ round (e θ x t)) := fun θ t ↦
    finiteLawEntropy_round_of_sq (hem θ t)
      ((memLp_two_iff_integrable_sq (hem θ t).aestronglyMeasurable).1 (hL2 θ t))
  have key : ∀ θ', (∀ z : ℂ, ‖z‖ < 1 → arPolynomial (a θ') z ≠ 0) →
      ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ x ∂μ, ∀ᶠ N : ℕ in atTop, ∀ θ,
        extNoiseLength N ε (p θ) (e θ x) + ℓ θ N ≤ extNoiseLength N ε (p θ') (e θ' x) + ℓ θ' N →
          (∀ t < n θ', 0 < p θ' (e θ' x t)) →
          truncatedDependence ε (fun x (t : Fin N) ↦ e θ x t) μ / N ≤
            truncatedDependence ε (fun x (t : Fin N) ↦ e θ' x t) μ / N + 0 + η := fun θ' hθ' ↦ by
    simp only [he'] at hp hfin ⊢
    refine minimizing_parameter_fixed (ξ := fun x : ℤ → ℝ ↦ x 0) (M := M) hμ (measurable_pi_apply 0)
      hv (f := f) (fun N ↦ ?_) hp hpi hfin hℓ (fun η hη ↦ ?_) hη
    · have h1 := hf N
      refine ⟨?_, ?_, h1.integrable⟩
      · have := h1.measurable
        simpa only [iterate_sampleShift, zero_add] using this
      · simpa only [iterate_sampleShift, zero_add] using h1.isDensityOf
    · have h1 := exists_block_entropy_le hμ.toMeasurePreserving h₂ hf hH hθ' hη
      simp only [hshift]
      exact h1
  filter_upwards [eventually_all.2 fun θ' ↦ eventually_imp_distrib_left.2 (key θ')] with ε hε
  filter_upwards [ae_all_iff.2 fun θ' ↦ eventually_imp_distrib_left.2 (hε θ')] with x hx
  filter_upwards [eventually_all.2 fun θ' ↦ eventually_imp_distrib_left.2 (hx θ')]
    with N hN θ hθ θ' h1 h2
  simpa only [add_zero] using hN θ' h1 θ (hθ θ') h2

end Rissanen1978
