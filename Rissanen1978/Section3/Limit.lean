module

public import Rissanen1978.Section3.Truncation
public import InformationTheory.Ensembles.ErgodicTheorem

/-! # The limit of many observations

The first term of the length (3.3), divided by `N`, is an average of the numbers `-log ε p(e_t)`. For a
stationary ergodic noise it converges almost surely to `h(p) - log ε`, which the entropy `H_ε(e₁)` of
one truncated value approaches as `ε → 0`. Among finitely many models that preserve volumes, a model
minimizing the length (3.3) therefore minimizes, in the limit of many observations, the measure of
independence `(1/N) R_ε(e₁, …, e_N)` for small `ε`. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory Finset

namespace Rissanen1978

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The averages of a sequence and of the same sequence without its first terms have the same
limit. -/
theorem tendsto_average_of_shift {a b : ℕ → ℝ} {t₀ : ℕ} (h : ∀ k, a (t₀ + k) = b k) {L : ℝ}
    (hb : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, b k) / N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, a t) / N) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat t₀]
  have h1 : Tendsto (fun N : ℕ ↦ ((N + t₀ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat t₀)
  have h2 : Tendsto (fun N : ℕ ↦ (∑ t ∈ range t₀, a t) / ((N + t₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + t₀ : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun N : ℕ ↦ 1 - (t₀ : ℝ) / ((N + t₀ : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : ((N + t₀ : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have h5 := h2.add (hb.mul h3)
  rw [zero_add, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [add_comm N t₀, sum_range_add, sum_congr rfl fun k _ ↦ h k]
  field_simp

section Ergodic

variable [IsProbabilityMeasure P] {T : Ω → Ω}

/-- The ergodic theorem for a sequence `e_t = z(T^{t - t₀} ω)`, `t ≥ t₀`, which is stationary and
ergodic from the time `t₀` on. -/
theorem ae_tendsto_average (hT : Ergodic T P) {z : Ω → ℝ} {t₀ : ℕ} {e : Ω → ℕ → ℝ}
    (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {F : ℝ → ℝ} (hF : Integrable (fun ω ↦ F (z ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, F (e ω t)) / N) atTop
      (𝓝 (∫ ω, F (z ω) ∂P)) := by
  filter_upwards [tendsto_birkhoffAverage_of_ergodic hT hF] with ω hω
  refine tendsto_average_of_shift (t₀ := t₀) (b := fun k ↦ F (z (T^[k] ω)))
    (fun k ↦ by rw [he]) (hω.congr fun N ↦ ?_)
  rw [div_eq_inv_mul]

/-- **The first term of the length (3.3) in the limit** (`rem:limit`). Let the noise be stationary and
ergodic, at least from some time on, with values of density `p`, and let the model use this density.
Then almost surely `(1/N) L(e/θ) = -(1/N) ∑ log ε p(e_t)` tends to `h(p) - log ε` as `N → ∞`. The
entropy `H_ε(e₁)` of a truncated value, which is the mean of the entropies `H_ε(e_t)`, exceeds this
limit by an amount that tends to zero as `ε → 0`. -/
theorem noiseLength_limit (hT : Ergodic T P) {z : Ω → ℝ} (hz : Measurable z) {p : ℝ → ℝ}
    (hp : IsDensityOf p z P volume) (hpi : Integrable fun x ↦ negMulLog (p x))
    (hfin : FiniteLawEntropy (P.map fun ω ↦ round (z ω))) {t₀ : ℕ} {e : Ω → ℕ → ℝ}
    (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) :
    (∀ ε > 0, (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (ε * p (e ω t))) / N) atTop
        (𝓝 (diffEntropy p - log ε))) ∧
      0 ≤ truncatedEntropy₁ ε z P - (diffEntropy p - log ε)) ∧
      Tendsto (fun ε ↦ truncatedEntropy₁ ε z P - (diffEntropy p - log ε)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun ε hε ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 := hp.integrable_neg_log hz hpi
    have h2 := hp.ae_pos hz
    have h3 : (fun ω ↦ -log (p (z ω)) - log ε) =ᵐ[P] fun ω ↦ -log (ε * p (z ω)) := by
      filter_upwards [h2] with ω hω
      rw [log_mul hε.ne' hω.ne']
      ring
    have h4 : Integrable (fun ω ↦ -log (ε * p (z ω))) P :=
      (h1.sub (integrable_const (log ε))).congr h3
    have h5 := ae_tendsto_average (F := fun y ↦ -log (ε * p y)) hT he h4
    rwa [← integral_congr_ae h3, integral_sub h1 (integrable_const _), ← hp.diffEntropy_eq hz,
      integral_const, probReal_univ, one_smul] at h5
  · linarith [hp.diffEntropy_le_truncatedEntropy₁ hz hfin hpi hε]
  · have h1 := (hp.tendsto_truncatedEntropy₁ hz hfin hpi).sub_const (diffEntropy p)
    rw [sub_self] at h1
    exact h1.congr fun ε ↦ by ring

/-- With another density `q` in the model than the density `p` of the noise, the first term of the
length (3.3) tends to `-∫ p log q - log ε`. By Gibbs' inequality this is larger than `h(p) - log ε`, unless
`p = q` almost everywhere. -/
theorem noiseLength_limit_wrongModel (hT : Ergodic T P) {z : Ω → ℝ} (hz : Measurable z)
    {p q : ℝ → ℝ} (hp : IsDensityOf p z P volume) (hpi : Integrable fun x ↦ negMulLog (p x))
    (hq : IsProbDensity q volume) (hq0 : ∀ x, 0 < q x) (hqi : Integrable fun x ↦ p x * log (q x))
    {t₀ : ℕ} {e : Ω → ℕ → ℝ} (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {ε : ℝ} (hε : 0 < ε) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (ε * q (e ω t))) / N) atTop
        (𝓝 (-(∫ x, p x * log (q x)) - log ε))) ∧
      diffEntropy p - log ε ≤ -(∫ x, p x * log (q x)) - log ε ∧
      (diffEntropy p - log ε = -(∫ x, p x * log (q x)) - log ε ↔ p =ᵐ[volume] q) := by
  have hp1 := hp.isProbDensity hz
  have hqm : AEMeasurable (fun x ↦ log (q x)) :=
    measurable_log.comp_aemeasurable hq.2.1.aestronglyMeasurable.aemeasurable
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Integrable (fun ω ↦ log (q (z ω))) P := (hp.integrable_comp_iff hz hqm).2 hqi
    have h3 : ∀ ω, -log (q (z ω)) - log ε = -log (ε * q (z ω)) := fun ω ↦ by
      rw [log_mul hε.ne' (hq0 _).ne']
      ring
    have h4 : Integrable (fun ω ↦ -log (ε * q (z ω))) P := by
      simp only [← h3]
      exact h1.neg.sub (integrable_const (log ε))
    have h5 := ae_tendsto_average (F := fun y ↦ -log (ε * q y)) hT he h4
    simp only [← h3] at h5 ⊢
    have h6 : Integrable (fun ω ↦ -log (q (z ω))) P := h1.neg
    rwa [integral_sub h6 (integrable_const _), integral_neg, hp.integral_comp hz hqm,
      integral_const, probReal_univ, one_smul] at h5
  · linarith [diffEntropy_le_neg_integral_mul_log hp1 hq
      (ae_of_all _ fun x h ↦ absurd h (hq0 x).ne') hpi hqi]
  · rw [sub_left_inj]
    exact diffEntropy_eq_neg_integral_mul_log_iff hp1 hq
      (ae_of_all _ fun x h ↦ absurd h (hq0 x).ne') hpi hqi

end Ergodic

/-! ### The minimizing model -/

section Minimizing

variable [IsProbabilityMeasure P] {Θ : Type*} {n m : Θ → ℕ} {M : ∀ θ, DynamicModel (n θ) (m θ)}
  {x : Ω → ℕ → ℝ} {f : ∀ N, (Fin N → ℝ) → ℝ} {p : Θ → ℕ → ℝ → ℝ}

/-- The noise of the first `N` data in a model that preserves volumes, and the limit of its measure of
independence as the precision increases. -/
theorem tendsto_truncatedDependence_noise {θ : Θ} (hM : (M θ).VolumePreserving) {N : ℕ}
    (hx : IsRegular (fun ω (t : Fin N) ↦ x ω t) (f N) P)
    (hp : ∀ t, IsDensityOf (p θ t) (fun ω ↦ (M θ).noise (x ω) t) P volume)
    (hpi : ∀ t, Integrable fun y ↦ negMulLog (p θ t y))
    (hfin : ∀ t, FiniteLawEntropy (P.map fun ω ↦ round ((M θ).noise (x ω) t))) :
    Tendsto (fun δ ↦ truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P) (𝓝[>] 0)
      (𝓝 (∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N))) := by
  have h1 : ∀ ω, hM.noiseMeasurableEquiv N (fun t : Fin N ↦ x ω t) =
      fun t : Fin N ↦ (M θ).noise (x ω) t := fun ω ↦
    funext fun t ↦ (M θ).noiseEquiv_apply N (x ω) t
  obtain ⟨h2, h3⟩ := hx.comp (φ := hM.noiseMeasurableEquiv N) (hM.measurePreserving_noiseEquiv N)
    fun i ↦ by simpa only [h1] using hfin i
  simp only [h1] at h2
  have h4 := (tendsto_truncatedDependence h2 (g₁ := fun t ↦ p θ t) (fun t ↦ hp t) fun t ↦ hpi t).2
  rwa [h3, Fin.sum_univ_eq_sum_range fun t ↦ diffEntropy (p θ t) volume] at h4

/-- **The minimizing parameters in the limit** (`rem:limit-minimizer`). Let `θ` range over finitely
many models that preserve volumes, `e^θ` being the noise of the data `x` in the model `θ`. Let the
first term of the length (3.3) divided by `N` be approximated almost surely, as `N → ∞`, by the mean
of the entropies `h(e_t^θ) - log ε` of the truncated values. Then almost surely, for every `η > 0` and
all large `N`, a model minimizing the length `L(x, θ) = L(e/θ) + L(θ)` minimizes the measure of
independence `(1/N) R_δ(e₁, …, e_N)` up to `η`, for all small precisions `δ`. -/
theorem minimizing_parameter_limit [Finite Θ] (hM : ∀ θ, (M θ).VolumePreserving)
    (hx : ∀ N, IsRegular (fun ω (t : Fin N) ↦ x ω t) (f N) P)
    (hp : ∀ θ t, IsDensityOf (p θ t) (fun ω ↦ (M θ).noise (x ω) t) P volume)
    (hpi : ∀ θ t, Integrable fun y ↦ negMulLog (p θ t y))
    (hfin : ∀ θ t, FiniteLawEntropy (P.map fun ω ↦ round ((M θ).noise (x ω) t)))
    {q : Θ → ℝ → ℝ} {ε : ℝ} (ℓ : Θ → ℝ)
    (happrox : ∀ θ, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ t ∈ range N, -log (ε * q θ ((M θ).noise (x ω) t))) / N -
        (∑ t ∈ range N, (diffEntropy (p θ t) - log ε)) / N) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ θ,
      (∀ θ', ∑ t ∈ range N, -log (ε * q θ ((M θ).noise (x ω) t)) + ℓ θ ≤
        ∑ t ∈ range N, -log (ε * q θ' ((M θ').noise (x ω) t)) + ℓ θ') →
      ∀ θ', truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P / N ≤
        truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ').noise (x ω) t) P / N + η := by
  have : Countable Θ := Finite.to_countable
  filter_upwards [ae_all_iff.2 happrox] with ω hω η hη
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ θ,
      |(∑ t ∈ range N, -log (ε * q θ ((M θ).noise (x ω) t))) / N -
        (∑ t ∈ range N, (diffEntropy (p θ t) - log ε)) / N + ℓ θ / N| < η / 4 := by
    rw [eventually_all]
    intro θ
    have h2 := ((hω θ).add (tendsto_const_div_atTop_nhds_zero_nat (ℓ θ))).abs
    rw [add_zero, abs_zero] at h2
    exact h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ θ,
      |truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P / N -
        (∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N)) / N| < η / 4 := by
    rw [eventually_all]
    intro θ
    have h4 := ((tendsto_truncatedDependence_noise (hM θ) (hx N) (hp θ) (hpi θ) (hfin θ)).div_const
      (N : ℝ)).sub_const ((∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N)) / N)
    rw [sub_self] at h4
    have h5 := h4.abs
    rw [abs_zero] at h5
    exact h5.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h3] with δ hδ θ hθ θ'
  have h6 := div_le_div_of_nonneg_right (hθ θ') hNpos.le
  have h7 : ∀ θ, (∑ t ∈ range N, (diffEntropy (p θ t) - log ε)) / N =
      (∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N)) / N +
        (diffEntropy (f N) / N - log ε) := fun θ ↦ by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have a1 := abs_lt.1 (hN θ)
  have a2 := abs_lt.1 (hN θ')
  have a3 := abs_lt.1 (hδ θ)
  have a4 := abs_lt.1 (hδ θ')
  rw [h7] at a1 a2
  rw [add_div, add_div] at h6
  linarith

omit [IsProbabilityMeasure P] in
/-- Two densities of the same law have the same entropy. -/
theorem diffEntropy_eq_of_map_eq {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [IsFiniteMeasure P] {y z : Ω → E} {g h : E → ℝ} (hg : IsDensityOf g y P ν)
    (hh : IsDensityOf h z P ν) (hyz : P.map y = P.map z) : diffEntropy g ν = diffEntropy h ν := by
  have h1 : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[ν] fun x ↦ ENNReal.ofReal (h x) := by
    refine (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable.ennreal_ofReal
      hh.aemeasurable.ennreal_ofReal).1 ?_
    rw [← hg.map_eq, ← hh.map_eq, hyz]
  refine integral_congr_ae ?_
  filter_upwards [h1] with x hx
  rw [ENNReal.ofReal_eq_ofReal_iff (hg.nonneg x) (hh.nonneg x)] at hx
  simp only [hx]

/-- The approximation that `minimizing_parameter_limit` requires holds for a stationary ergodic process
of data `x_t = ξ(T^t ω)` and the models `x_t = f(x_{t-1}, …, x_{t-n}, e_t)` that preserve volumes,
among them the autoregressive ones (4.1) with `m = 0`, when the density used in the model is the one
of the noise: from the time `n` on, the noise is stationary and ergodic too. -/
theorem noiseLength_approx_of_stationary {T : Ω → Ω} (hT : Ergodic T P) {ξ : Ω → ℝ}
    (hξ : Measurable ξ) {n : ℕ} {M : DynamicModel n 0} (hM : M.VolumePreserving)
    {p : ℕ → ℝ → ℝ}
    (hp : ∀ t, IsDensityOf (p t) (fun ω ↦ M.noise (fun s ↦ ξ (T^[s] ω)) t) P volume)
    (hpi : ∀ t, Integrable fun y ↦ negMulLog (p t y))
    (hfin : ∀ t, FiniteLawEntropy (P.map fun ω ↦ round (M.noise (fun s ↦ ξ (T^[s] ω)) t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ t ∈ range N, -log (ε * p n (M.noise (fun s ↦ ξ (T^[s] ω)) t))) / N -
        (∑ t ∈ range N, (diffEntropy (p t) - log ε)) / N) atTop (𝓝 0) := by
  set z : Ω → ℝ := fun ω ↦ M.noise (fun s ↦ ξ (T^[s] ω)) n with hz
  have hTm : ∀ k, Measurable T^[k] := fun k ↦ hT.measurable.iterate k
  have hzm : Measurable z := (hM.measurable_noise n).comp
    (Measurable.of_eval fun s ↦ hξ.comp (hTm s))
  have he : ∀ ω k, M.noise (fun s ↦ ξ (T^[s] ω)) (n + k) = z (T^[k] ω) := fun ω k ↦ by
    simp only [hz, DynamicModel.noise_eq]
    have h1 : ∀ s, T^[s] (T^[k] ω) = T^[s + k] ω := fun s ↦ (Function.iterate_add_apply T s k ω).symm
    simp only [h1]
    congr 3
    · funext i
      have h2 : (i : ℕ) < n := i.2
      simp only [lag, h2, show (i : ℕ) < n + k by omega, ite_true]
      congr 3
      omega
    · exact Subsingleton.elim _ _
  have h1 : ∀ k, diffEntropy (p (n + k)) = diffEntropy (p n) := fun k ↦ by
    refine diffEntropy_eq_of_map_eq (hp _) (hp n) ?_
    simp only [he]
    rw [show (fun ω ↦ z (T^[k] ω)) = z ∘ T^[k] from rfl, ← Measure.map_map hzm (hTm k),
      (hT.toMeasurePreserving.iterate k).map_eq]
  have h2 : Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, (diffEntropy (p t) - log ε)) / N) atTop
      (𝓝 (diffEntropy (p n) - log ε)) := by
    refine tendsto_average_of_shift (t₀ := n) (b := fun _ ↦ diffEntropy (p n) - log ε)
      (fun k ↦ by rw [h1]) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  filter_upwards [((noiseLength_limit hT hzm (hp n) (hpi n) (hfin n) he).1 ε hε).1] with ω hω
  have h3 := hω.sub h2
  rwa [sub_self] at h3

end Minimizing

end Rissanen1978
