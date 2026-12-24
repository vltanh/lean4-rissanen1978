module

public import Rissanen1978.Section3.Length
public import Rissanen1978.Section3.Truncation
public import InformationTheory.Ensembles.ErgodicTheorem

/-! # The limit of many observations

The first term of the length (3.3), divided by `N`, is an average of the numbers `-log ε p(e_t)`.
For a stationary ergodic noise it converges almost surely to `h(p) - log ε`, which the entropy
`H_ε(e_t)` of one truncated value approaches as `ε → 0`. Take finitely many models that preserve
volumes, and assume that the first term of the length of each is approximated by these entropies.
Then a model minimizing the length (3.3) minimizes, for many observations `N`, the measure of
independence `(1/N) R_δ(e₁, …, e_N)` up to a small number, when the precision `δ` is below a bound
that depends on `N`. The approximation is proved here for stationary ergodic data and models with
`m = 0`, each used with the density of its stationary noise. `Rissanen1978.Section3.FixedPrecision`
treats the other order, in which `N → ∞` for a fixed precision. -/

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
theorem ae_tendsto_average (hT : Ergodic T P) {E : Type*} {z : Ω → E} {t₀ : ℕ} {e : Ω → ℕ → E}
    (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {F : E → ℝ} (hF : Integrable (fun ω ↦ F (z ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, F (e ω t)) / N) atTop
      (𝓝 (∫ ω, F (z ω) ∂P)) := by
  filter_upwards [tendsto_birkhoffAverage_of_ergodic hT hF] with ω hω
  refine tendsto_average_of_shift (t₀ := t₀) (b := fun k ↦ F (z (T^[k] ω)))
    (fun k ↦ by rw [he]) (hω.congr fun N ↦ ?_)
  rw [div_eq_inv_mul]

/-- For a noise of density `p`, stationary and ergodic from some time on, the averages of the
numbers `-log c q(e_t)` tend almost surely to `-∫ p log q - log c`. -/
theorem ae_tendsto_average_neg_log (hT : Ergodic T P) {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {z : Ω → E} (hz : Measurable z) {p q : E → ℝ} (hp : IsDensityOf p z P ν)
    (hq : AEMeasurable q ν)
    (hq0 : ∀ᵐ ω ∂P, 0 < q (z ω)) (hqi : Integrable (fun x ↦ p x * log (q x)) ν) {t₀ : ℕ}
    {e : Ω → ℕ → E} (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (c * q (e ω t))) / N) atTop
      (𝓝 (-(∫ x, p x * log (q x) ∂ν) - log c)) := by
  have hqm : AEMeasurable (fun x ↦ log (q x)) ν := measurable_log.comp_aemeasurable hq
  have h1 : Integrable (fun ω ↦ log (q (z ω))) P := (hp.integrable_comp_iff hz hqm).2 hqi
  have h3 : (fun ω ↦ -log (q (z ω)) - log c) =ᵐ[P] fun ω ↦ -log (c * q (z ω)) := by
    filter_upwards [hq0] with ω hω
    rw [log_mul hc.ne' hω.ne']
    ring
  have h4 : Integrable (fun ω ↦ -log (c * q (z ω))) P :=
    (h1.neg.sub (integrable_const (log c))).congr h3
  have h5 := ae_tendsto_average (F := fun y ↦ -log (c * q y)) hT he h4
  have h6 : Integrable (fun ω ↦ -log (q (z ω))) P := h1.neg
  rwa [← integral_congr_ae h3, integral_sub h6 (integrable_const _), integral_neg,
    hp.integral_comp hz hqm, integral_const, probReal_univ, one_smul] at h5

/-- When the model uses the density `p` of the noise, the limit is `h(p) - log c`. -/
theorem ae_tendsto_average_neg_log_self (hT : Ergodic T P) {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {z : Ω → E} (hz : Measurable z) {p : E → ℝ} (hp : IsDensityOf p z P ν)
    (hpi : Integrable (fun x ↦ negMulLog (p x)) ν) {t₀ : ℕ} {e : Ω → ℕ → E}
    (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (c * p (e ω t))) / N) atTop
      (𝓝 (diffEntropy p ν - log c)) := by
  have h1 : ∀ x, p x * log (p x) = -negMulLog (p x) := fun x ↦ by rw [negMulLog]; ring
  have h2 := ae_tendsto_average_neg_log hT hz hp hp.aemeasurable (hp.ae_pos hz)
    (by simp only [h1]; exact hpi.neg) he hc
  simp only [h1, integral_neg, neg_neg] at h2
  exact h2

/-- **The first term of the length (3.3) in the limit** (`rem:limit`). Let the noise be stationary
and ergodic, at least from some time on, with values of density `p`, and let the model use this
density. Then almost surely `(1/N) L(e/θ) = -(1/N) ∑ log ε p(e_t)` tends to `h(p) - log ε` as
`N → ∞`. The entropy `H_ε(e_t)` of a truncated value, the same for all `t ≥ t₀`, exceeds this limit
by an amount that tends to zero as `ε → 0`. Almost surely `p(e_t) > 0` for all `t ≥ t₀`. A value
`p(e_t) = 0` at an earlier time makes the length infinite, and counts as `0` here (`log 0 = 0`). -/
theorem noiseLength_limit (hT : Ergodic T P) {z : Ω → ℝ} (hz : Measurable z) {p : ℝ → ℝ}
    (hp : IsDensityOf p z P volume) (hpi : Integrable fun x ↦ negMulLog (p x))
    (hfin : FiniteLawEntropy (P.map fun ω ↦ round (z ω))) {t₀ : ℕ} {e : Ω → ℕ → ℝ}
    (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) :
    (∀ ε > 0, (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (ε * p (e ω t))) / N) atTop
        (𝓝 (diffEntropy p - log ε))) ∧
      0 ≤ truncatedEntropy₁ ε z P - (diffEntropy p - log ε)) ∧
      Tendsto (fun ε ↦ truncatedEntropy₁ ε z P - (diffEntropy p - log ε)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun ε hε ↦ ⟨ae_tendsto_average_neg_log_self hT hz hp hpi he hε, ?_⟩, ?_⟩
  · linarith [hp.diffEntropy_le_truncatedEntropy₁ hz hfin hpi hε]
  · have h1 := (hp.tendsto_truncatedEntropy₁ hz hfin hpi).sub_const (diffEntropy p)
    rw [sub_self] at h1
    exact h1.congr fun ε ↦ by ring

/-- With another density `q` in the model than the density `p` of the noise, the first term of the
length (3.3) tends to `-∫ p log q - log ε`. By Gibbs' inequality this is larger than `h(p) - log ε`,
unless `p = q` almost everywhere. -/
theorem noiseLength_limit_wrongModel (hT : Ergodic T P) {z : Ω → ℝ} (hz : Measurable z)
    {p q : ℝ → ℝ} (hp : IsDensityOf p z P volume) (hpi : Integrable fun x ↦ negMulLog (p x))
    (hq : IsProbDensity q volume) (hq0 : ∀ x, 0 < q x) (hqi : Integrable fun x ↦ p x * log (q x))
    {t₀ : ℕ} {e : Ω → ℕ → ℝ} (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) {ε : ℝ} (hε : 0 < ε) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (ε * q (e ω t))) / N) atTop
        (𝓝 (-(∫ x, p x * log (q x)) - log ε))) ∧
      diffEntropy p - log ε ≤ -(∫ x, p x * log (q x)) - log ε ∧
      (diffEntropy p - log ε = -(∫ x, p x * log (q x)) - log ε ↔ p =ᵐ[volume] q) := by
  have hp1 := hp.isProbDensity hz
  refine ⟨ae_tendsto_average_neg_log hT hz hp hq.2.1.aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun _ ↦ hq0 _) hqi he hε, ?_, ?_⟩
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

/-- The noise of the first `N` data in a model that preserves volumes, and the limit of its measure
of independence as the precision increases. -/
theorem tendsto_truncatedDependence_noise {θ : Θ} (hM : (M θ).VolumePreserving) {N : ℕ}
    (hx : HasEntropy (fun ω (t : Fin N) ↦ x ω t) (f N) P)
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

omit [MeasurableSpace Ω] in
/-- The comparison behind the limit of many observations, for finitely many models `θ`. Let `L θ N`
be the first term of the length, which can be infinite, `ℓ θ N` the second one, which is small
compared with `N`, and `R θ N δ` a measure that tends to `D θ N` as `δ → 0`. Let `L θ N` be, for
large `N`, at least `D θ N + N c N`, up to an error that is small compared with `N`, and let the
model `θ₀ θ`, with the same measure as `θ`, have a finite length `A θ N` that attains this
approximately. Then a model whose length is at most that of all the models `θ₀ θ'` has the least
measure, up to `η`. -/
theorem eventually_minimizer_le {Θ : Type*} [Finite Θ] {L : Θ → ℕ → EReal} {A D ℓ : Θ → ℕ → ℝ}
    {c : ℕ → ℝ} {R : Θ → ℕ → ℝ → ℝ} {θ₀ : Θ → Θ}
    (hR : ∀ θ N, Tendsto (R θ N) (𝓝[>] 0) (𝓝 (D θ N)))
    (hℓ : ∀ θ, Tendsto (fun N : ℕ ↦ ℓ θ N / N) atTop (𝓝 0))
    (hlow : ∀ θ, ∀ η > 0, ∀ᶠ N : ℕ in atTop, ((D θ N + N * c N - N * η : ℝ) : EReal) ≤ L θ N)
    (hθ₀ : ∀ θ N, R (θ₀ θ) N = R θ N) (hA : ∀ θ N, L (θ₀ θ) N = A θ N)
    (hA' : ∀ θ, Tendsto (fun N : ℕ ↦ A θ N / N - (D (θ₀ θ) N / N + c N)) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ θ,
      (∀ θ', L θ N + ℓ θ N ≤ L (θ₀ θ') N + ℓ (θ₀ θ') N) →
        ∀ θ', R θ N δ / N ≤ R θ' N δ / N + η := by
  intro η hη
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ θ, |ℓ θ N / N| < η / 6 := by
    rw [eventually_all]
    intro θ
    have h2 := (hℓ θ).abs
    rw [abs_zero] at h2
    exact h2.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ N : ℕ in atTop, ∀ θ, ((D θ N + N * c N - N * (η / 6) : ℝ) : EReal) ≤ L θ N := by
    rw [eventually_all]
    exact fun θ ↦ hlow θ _ (by positivity)
  have h3 : ∀ᶠ N : ℕ in atTop, ∀ θ, A θ N / N - (D (θ₀ θ) N / N + c N) < η / 6 := by
    rw [eventually_all]
    exact fun θ ↦ (hA' θ).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with N h1 h2 h3 hN0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ θ, |R θ N δ / N - D θ N / N| < η / 6 := by
    rw [eventually_all]
    intro θ
    have h5 := (((hR θ N).div_const (N : ℝ)).sub_const (D θ N / N)).abs
    rw [sub_self, abs_zero] at h5
    exact h5.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h4] with δ hδ θ hθ θ'
  have h5 : D θ N + N * c N - N * (η / 6) + ℓ θ N ≤ A θ' N + ℓ (θ₀ θ') N := by
    have h6 := (add_le_add_left (h2 θ) (ℓ θ N : EReal)).trans (hθ θ')
    rw [hA] at h6
    exact_mod_cast h6
  have h6 := div_le_div_of_nonneg_right h5 hNpos.le
  rw [add_div, add_div, sub_div, add_div, mul_div_cancel_left₀ _ hNpos.ne',
    mul_div_cancel_left₀ _ hNpos.ne'] at h6
  have a1 := abs_lt.1 (h1 θ)
  have a2 := abs_lt.1 (h1 (θ₀ θ'))
  have a3 := abs_lt.1 (hδ θ)
  have a4 := abs_lt.1 (hδ (θ₀ θ'))
  rw [hθ₀ θ' N] at a4
  linarith [h3 θ']

/-- **The minimizing parameters in the limit** (`rem:limit-minimizer`). Let `θ` range over finitely
many models that preserve volumes, `e^θ` being the noise of the data `x` in the model `θ`, and `q θ`
the density that the model uses for it. Let the data have joint densities of finite entropy, let the
values `e_t^θ` of the noise have densities of finite entropy `h(e_t^θ)`, and let them, rounded to
integers, have finite entropies. Almost surely, as `N → ∞`, let the first term of the length (3.3)
divided by `N` be at least the mean of the numbers `h(e_t^θ) - log ε`, which are the entropies of
the truncated values for small `ε`, up to an error that tends to zero. For each model let some model
with the same noise, and a density that is positive at its values, attain this mean in the limit:
the length is minimized over the parameters of the density too. Let the second term `ℓ` be small
compared with `N`. Then almost surely, for every `η > 0` and all large `N`, a model minimizing the
length `L(x, θ) = L(e/θ) + L(θ)` minimizes the measure of independence `(1/N) R_δ(e₁, …, e_N)` up to
`η`, for all precisions `δ` below a bound that depends on `N`.

The print fixes the small precision and then lets `N → ∞`. In that order the claim is false for some
linear models (`minimizing_parameter_fixed_counterexample`). Among finitely many autoregressive
models it holds in the comparison with the stable ones whose density is positive at the first values
of the noise (`minimizing_parameter_stable`). -/
theorem minimizing_parameter_limit [Finite Θ] (hM : ∀ θ, (M θ).VolumePreserving)
    (hx : ∀ N, HasEntropy (fun ω (t : Fin N) ↦ x ω t) (f N) P)
    (hp : ∀ θ t, IsDensityOf (p θ t) (fun ω ↦ (M θ).noise (x ω) t) P volume)
    (hpi : ∀ θ t, Integrable fun y ↦ negMulLog (p θ t y))
    (hfin : ∀ θ t, FiniteLawEntropy (P.map fun ω ↦ round ((M θ).noise (x ω) t)))
    {q : Θ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {ℓ : Θ → ℕ → ℝ}
    (hℓ : ∀ θ, Tendsto (fun N : ℕ ↦ ℓ θ N / N) atTop (𝓝 0))
    (hlow : ∀ θ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop,
      ((∑ t ∈ range N, (diffEntropy (p θ t) - log ε) - N * η : ℝ) : EReal) ≤
        extNoiseLength N ε (q θ) ((M θ).noise (x ω)))
    (hex : ∀ θ, ∃ θ₀, (∀ ω t, (M θ₀).noise (x ω) t = (M θ).noise (x ω) t) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 < q θ₀ ((M θ₀).noise (x ω) t)) ∧ ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        (∑ t ∈ range N, -log (ε * q θ₀ ((M θ₀).noise (x ω) t))) / N -
          (∑ t ∈ range N, (diffEntropy (p θ₀ t) - log ε)) / N) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ θ,
      (∀ θ', extNoiseLength N ε (q θ) ((M θ).noise (x ω)) + ℓ θ N ≤
        extNoiseLength N ε (q θ') ((M θ').noise (x ω)) + ℓ θ' N) →
      ∀ θ', truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P / N ≤
        truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ').noise (x ω) t) P / N + η := by
  have : Countable Θ := Finite.to_countable
  choose θ₀ hθ₀ hpos hθ₀' using hex
  have hmean : ∀ θ, ∀ N : ℕ, 0 < N → ∑ t ∈ range N, (diffEntropy (p θ t) - log ε) =
      ∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N) +
        N * (diffEntropy (f N) / N - log ε) := fun θ N hN ↦ by
    have : (N : ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  filter_upwards [ae_all_iff.2 hlow, ae_all_iff.2 hθ₀', ae_all_iff.2 hpos] with ω h1 h2 h0 η hη
  have key := eventually_minimizer_le (θ₀ := θ₀)
    (L := fun θ N ↦ extNoiseLength N ε (q θ) ((M θ).noise (x ω)))
    (D := fun θ N ↦ ∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N))
    (c := fun N ↦ diffEntropy (f N) / N - log ε)
    (R := fun θ N δ ↦ truncatedDependence δ (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P)
    (fun θ N ↦ tendsto_truncatedDependence_noise (hM θ) (hx N) (hp θ) (hpi θ) (hfin θ)) hℓ
    (fun θ η hη ↦ ?_) (fun θ N ↦ by simp only [hθ₀ θ])
    (fun θ N ↦ extNoiseLength_of_pos hε fun t _ ↦ h0 θ t) (fun θ ↦ (h2 θ).congr' ?_) η hη
  · filter_upwards [key] with N hN
    filter_upwards [hN] with δ hδ θ hθ
    exact hδ θ fun θ' ↦ hθ (θ₀ θ')
  · filter_upwards [h1 θ η hη, eventually_gt_atTop 0] with N h3 hN
    rwa [hmean θ N hN] at h3
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hmean (θ₀ θ) N hN, add_div, mul_div_cancel_left₀ _ (by positivity)]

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

section Stationary

variable {T : Ω → Ω} (hT : Ergodic T P) {ξ : Ω → ℝ} (hξ : Measurable ξ) {n : ℕ}
  {M : DynamicModel n 0} (hM : M.VolumePreserving)

omit [MeasurableSpace Ω] in
/-- For the data `x_t = ξ(T^t ω)` the noise of a model `x_t = f(x_{t-1}, …, x_{t-n}, e_t)` is, from
the time `n` on, of the same form. -/
theorem noise_iterate (ω : Ω) (k : ℕ) :
    M.noise (fun s ↦ ξ (T^[s] ω)) (n + k) = M.noise (fun s ↦ ξ (T^[s] (T^[k] ω))) n := by
  rw [DynamicModel.noise_eq, DynamicModel.noise_eq]
  have h1 : ∀ s, T^[s] (T^[k] ω) = T^[s + k] ω := fun s ↦ (Function.iterate_add_apply T s k ω).symm
  simp only [h1]
  congr 3
  · funext i
    have h2 : (i : ℕ) < n := i.2
    simp only [lag, h2, show (i : ℕ) < n + k by omega, ite_true]
    congr 3
    omega
  · exact Subsingleton.elim _ _

include hξ hT hM

omit [IsProbabilityMeasure P] in
theorem measurable_noise_iterate : Measurable fun ω ↦ M.noise (fun s ↦ ξ (T^[s] ω)) n :=
  (hM.measurable_noise n).comp (Measurable.of_eval fun s ↦ hξ.comp (hT.measurable.iterate s))

variable {p : ℕ → ℝ → ℝ}
  (hp : ∀ t, IsDensityOf (p t) (fun ω ↦ M.noise (fun s ↦ ξ (T^[s] ω)) t) P volume)
include hp

/-- The mean of the entropies of the noise tends to the entropy of its stationary law. -/
theorem tendsto_mean_diffEntropy (ε : ℝ) :
    Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, (diffEntropy (p t) - log ε)) / N) atTop
      (𝓝 (diffEntropy (p n) - log ε)) := by
  have hzm := measurable_noise_iterate hT hξ hM
  have h1 : ∀ k, diffEntropy (p (n + k)) = diffEntropy (p n) := fun k ↦ by
    refine diffEntropy_eq_of_map_eq (hp _) (hp n) ?_
    simp only [noise_iterate]
    have hk := hT.toMeasurePreserving.iterate k
    rw [show (fun ω ↦ M.noise (fun s ↦ ξ (T^[s] (T^[k] ω))) n) =
      (fun ω ↦ M.noise (fun s ↦ ξ (T^[s] ω)) n) ∘ T^[k] from rfl,
      ← Measure.map_map hzm hk.measurable,
      hk.map_eq]
  refine tendsto_average_of_shift (t₀ := n) (b := fun _ ↦ diffEntropy (p n) - log ε)
    (fun k ↦ by rw [h1]) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

variable (hpi : Integrable fun y ↦ negMulLog (p n y))
include hpi

/-- The approximation of the mean that `minimizing_parameter_limit` requires of some models holds
for a stationary ergodic process of data `x_t = ξ(T^t ω)` and the models `x_t = f(x_{t-1}, …,
x_{t-n}, e_t)` that preserve volumes, among them the autoregressive ones (4.1) with `m = 0`, when
the density used in the model is the one of the noise: from the time `n` on, the noise is stationary
and ergodic too. That this density is positive at the first `n` values of the noise, which the
theorem requires in addition, is a condition on the model. -/
theorem noiseLength_approx_of_stationary {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ t ∈ range N, -log (ε * p n (M.noise (fun s ↦ ξ (T^[s] ω)) t))) / N -
        (∑ t ∈ range N, (diffEntropy (p t) - log ε)) / N) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_average_neg_log_self hT (measurable_noise_iterate hT hξ hM) (hp n) hpi
    noise_iterate hε] with ω hω
  have h3 := hω.sub (tendsto_mean_diffEntropy hT hξ hM hp ε)
  rwa [sub_self] at h3

/-- The lower bound that `minimizing_parameter_limit` requires holds, for the same data and models,
whatever positive density `q` the model uses for which `p log q` is integrable: the first term of
the length divided by `N` exceeds the mean of the entropies, in the limit, by
`-∫ p log q - h(p) ≥ 0`, with `p` the density of the noise. -/
theorem noiseLength_lower_of_stationary {q : ℝ → ℝ} (hq : IsProbDensity q volume)
    (hq0 : ∀ x, 0 < q x)
    (hqi : Integrable fun x ↦ p n x * log (q x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop,
      ((∑ t ∈ range N, (diffEntropy (p t) - log ε) - N * η : ℝ) : EReal) ≤
        extNoiseLength N ε q (M.noise fun s ↦ ξ (T^[s] ω)) := by
  obtain ⟨h1, h2, -⟩ := noiseLength_limit_wrongModel hT (measurable_noise_iterate hT hξ hM) (hp n)
    hpi hq hq0 hqi noise_iterate hε
  filter_upwards [h1] with ω hω η hη
  have h3 := hω.sub (tendsto_mean_diffEntropy hT hξ hM hp ε)
  filter_upwards [h3.eventually (lt_mem_nhds (show -η < _ by linarith)), eventually_gt_atTop 0]
    with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [← sub_div, lt_div_iff₀ hN'] at hN
  rw [extNoiseLength_of_pos hε fun t _ ↦ hq0 _, EReal.coe_le_coe_iff]
  linarith

end Stationary

end Minimizing

end Rissanen1978
