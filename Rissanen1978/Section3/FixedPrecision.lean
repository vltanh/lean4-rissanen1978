module

public import Rissanen1978.Section3.Blocks
public import Rissanen1978.Section3.Limit

/-! # The limit of many observations at a fixed precision

The paper lets `N → ∞` for one small precision `ε`, which serves for the length (3.3) and for the
measure of independence `(1/N) R_ε(e₁, …, e_N)`. In this order of the limits the model with the
least length need not be the most independent one, even among linear models
(`Rissanen1978.Section3.UnstableModel`). The reason is that the correspondence between `x₁, …, x_N`
and `e₁, …, e_N` preserves volumes for each `N`, while the stationary noise can still have more
entropy per value than the data. The model with the least length is at most as dependent as any
other model, up to this excess of the other model, if the density of the other model is positive at
the first values of its noise. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory Finset

namespace Rissanen1978

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For a process that is stationary from the time `t₀` on, the mean of the entropies of the
truncated values tends to the entropy of one of them. -/
theorem tendsto_mean_truncatedEntropy₁ {T : Ω → Ω} (hT : MeasurePreserving T P P) {e : Ω → ℕ → ℝ}
    (he : ∀ t, Measurable fun ω ↦ e ω t) {t₀ : ℕ} {z : Ω → ℝ}
    (hst : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) (ε : ℝ) :
    Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, truncatedEntropy₁ ε (fun ω ↦ e ω t) P) / N) atTop
      (𝓝 (truncatedEntropy₁ ε (fun ω ↦ e ω t₀) P)) := by
  have h0 : ∀ ω, z ω = e ω t₀ := fun ω ↦ (hst ω 0).symm
  have h1 : ∀ k, truncatedEntropy₁ ε (fun ω ↦ e ω (t₀ + k)) P =
      truncatedEntropy₁ ε (fun ω ↦ e ω t₀) P := fun k ↦ by
    simp only [truncatedEntropy₁, hst, h0]
    have h2 : Measurable fun ω ↦ round (e ω t₀ / ε) := (measurable_round_div ε).comp (he t₀)
    rw [show (fun ω ↦ round (e (T^[k] ω) t₀ / ε)) = (fun ω ↦ round (e ω t₀ / ε)) ∘ T^[k] from rfl,
      ← Measure.map_map h2 (hT.iterate k).measurable, (hT.iterate k).map_eq]
  refine tendsto_average_of_shift (t₀ := t₀) (b := fun _ ↦ truncatedEntropy₁ ε (fun ω ↦ e ω t₀) P)
    h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

variable [IsProbabilityMeasure P] {T : Ω → Ω} {ξ : Ω → ℝ}

/-- **The minimizing parameters in the limit, at a fixed precision** (`rem:limit-minimizer`). Let
the data `x_t = ξ(T^t ω)` be stationary and ergodic, let `θ` range over finitely many models `x_t =
f(x_{t-1}, …, x_{t-n}, e_t)` that preserve volumes, each used with the density `p θ` of its
stationary noise, and let the second term `ℓ` of the length be small compared with `N`. Let the data
have joint densities of finite entropy, let the densities `p θ` have finite entropies, and let the
values of the noise, rounded to integers, have finite entropies. Let `θ'` be one of the models, and
let the entropy per value of its stationary noise exceed that of the data by at most `c`: for every
`η > 0`, some block of `k` values of the noise has an entropy at most `k (h(x₁, …, x_N) / N + c +
η)` for all large `N`. Then, for every `η > 0` and all small `ε`, almost surely for all large `N`
each model `θ` with a length (3.3) at most that of `θ'` has a measure of independence `(1/N) R_ε(e₁,
…, e_N)` at most that of `θ'` plus `c + η`, provided that the density of `θ'` is positive at the
first `n` values of its noise for the data at hand.

With `c = 0` this is the claim of the print for the comparison with `θ'`. The constant cannot be
left out: `minimizing_parameter_fixed_counterexample`. The first `n` values of the noise have
another distribution than the later ones, by the initial conditions `x_i = 0`. When the density of
`θ'` vanishes at one of them, the length of `θ'` is infinite for all large `N`, however independent
its noise is. -/
theorem minimizing_parameter_fixed {Θ : Type*} [Finite Θ] {n : Θ → ℕ}
    {M : ∀ θ, DynamicModel (n θ) 0} (hT : Ergodic T P) (hξ : Measurable ξ)
    (hM : ∀ θ, (M θ).VolumePreserving) {f : ∀ N, (Fin N → ℝ) → ℝ}
    (hx : ∀ N, HasEntropy (fun ω (t : Fin N) ↦ ξ (T^[t] ω)) (f N) P) {p : Θ → ℝ → ℝ}
    (hp : ∀ θ, IsDensityOf (p θ) (fun ω ↦ (M θ).noise (fun s ↦ ξ (T^[s] ω)) (n θ)) P volume)
    (hpi : ∀ θ, Integrable fun y ↦ negMulLog (p θ y))
    (hfin : ∀ θ t, FiniteLawEntropy (P.map fun ω ↦ round ((M θ).noise (fun s ↦ ξ (T^[s] ω)) t)))
    {ℓ : Θ → ℕ → ℝ} (hℓ : ∀ θ, Tendsto (fun N : ℕ ↦ ℓ θ N / N) atTop (𝓝 0)) {θ' : Θ} {c : ℝ}
    (hc : ∀ η > 0, ∃ k ≠ 0, ∃ g : (Fin k → ℝ) → ℝ,
      HasEntropy (fun ω (i : Fin k) ↦ (M θ').noise (fun s ↦ ξ (T^[s] ω)) (n θ' + i)) g P ∧
        ∀ᶠ N : ℕ in atTop, diffEntropy g / k ≤ diffEntropy (f N) / N + c + η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ θ,
      extNoiseLength N ε (p θ) ((M θ).noise fun s ↦ ξ (T^[s] ω)) + ℓ θ N ≤
          extNoiseLength N ε (p θ') ((M θ').noise fun s ↦ ξ (T^[s] ω)) + ℓ θ' N →
        (∀ t < n θ', 0 < p θ' ((M θ').noise (fun s ↦ ξ (T^[s] ω)) t)) →
        truncatedDependence ε (fun ω (t : Fin N) ↦ (M θ).noise (fun s ↦ ξ (T^[s] ω)) t) P / N ≤
          truncatedDependence ε (fun ω (t : Fin N) ↦ (M θ').noise (fun s ↦ ξ (T^[s] ω)) t) P / N +
            c + η := by
  have : Countable Θ := Finite.to_countable
  set e : Θ → Ω → ℕ → ℝ := fun θ ω t ↦ (M θ).noise (fun s ↦ ξ (T^[s] ω)) t with he
  have hem : ∀ θ t, Measurable fun ω ↦ e θ ω t := fun θ t ↦
    ((hM θ).measurable_noise t).comp (Measurable.of_eval fun s ↦ hξ.comp (hT.measurable.iterate s))
  have hst : ∀ θ ω k, e θ ω (n θ + k) = (fun ω ↦ e θ ω (n θ)) (T^[k] ω) := fun θ ω k ↦
    noise_iterate ω k
  have hr : ∀ θ N, ∃ g : (Fin N → ℝ) → ℝ, IsRegular (fun ω (t : Fin N) ↦ e θ ω t) g P ∧
      diffEntropy g = diffEntropy (f N) := fun θ N ↦ by
    have h1 : ∀ ω, (hM θ).noiseMeasurableEquiv N (fun t : Fin N ↦ ξ (T^[t] ω)) =
        fun t : Fin N ↦ e θ ω t := fun ω ↦
      funext fun t ↦ (M θ).noiseEquiv_apply N (fun s ↦ ξ (T^[s] ω)) t
    have h2 := (hx N).comp (φ := (hM θ).noiseMeasurableEquiv N)
      ((hM θ).measurePreserving_noiseEquiv N) fun i ↦ by simpa only [h1] using hfin θ i
    simp only [h1] at h2
    exact ⟨_, h2⟩
  have hfε : ∀ θ, ∀ ε > 0, ∀ t, FiniteLawEntropy (P.map fun ω ↦ round (e θ ω t / ε)) :=
    fun θ ε hε t ↦ by
      obtain ⟨g, hg, -⟩ := hr θ (t + 1)
      exact hg.finite₁ hε (Fin.last t)
  obtain ⟨k, hk, g, hg, hgN⟩ := hc (η / 12) (by positivity)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hgr : IsRegular (fun ω (i : Fin k) ↦ e θ' ω (n θ' + i)) g P := ⟨hg, fun i ↦ hfin θ' _⟩
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ, truncatedEntropy₁ ε (fun ω ↦ e θ ω (n θ)) P + log ε <
      diffEntropy (p θ) + η / 12 := by
    rw [eventually_all]
    exact fun θ ↦ ((hp θ).tendsto_truncatedEntropy₁ (hem θ _) (hfin θ _) (hpi θ)).eventually
      (gt_mem_nhds (by linarith))
  have E2 := hgr.tendsto.eventually
      (gt_mem_nhds (show diffEntropy g < diffEntropy g + k * (η / 12) by
    linarith [mul_pos hk' (show 0 < η / 12 by positivity)]))
  filter_upwards [E1, E2, self_mem_nhdsWithin] with ε E1 E2 hε
  have hε : 0 < ε := hε
  have hS : ∀ᵐ ω ∂P, ∀ θ, Tendsto (fun N : ℕ ↦ (∑ t ∈ range N, -log (ε * p θ (e θ ω t))) / N) atTop
      (𝓝 (diffEntropy (p θ) - log ε)) := ae_all_iff.2 fun θ ↦
    ((noiseLength_limit hT (hem θ _) (hp θ) (hpi θ) (hfin θ _) (hst θ)).1 ε hε).1
  have hpos' : ∀ᵐ ω ∂P, ∀ k, 0 < p θ' (e θ' ω (n θ' + k)) := ae_all_iff.2 fun k ↦ by
    simp only [hst θ']
    exact (hT.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae ((hp θ').ae_pos (hem θ' _))
  filter_upwards [hS, hpos'] with ω hS hpos'
  have hmean : ∀ θ, Tendsto
      (fun N : ℕ ↦ (∑ t ∈ range N, truncatedEntropy₁ ε (fun ω ↦ e θ ω t) P) / N) atTop
      (𝓝 (truncatedEntropy₁ ε (fun ω ↦ e θ ω (n θ)) P)) := fun θ ↦
    tendsto_mean_truncatedEntropy₁ (z := fun ω ↦ e θ ω (n θ)) hT.toMeasurePreserving (hem θ)
      (hst θ) ε
  have close : ∀ {a : Θ → ℕ → ℝ} {L : Θ → ℝ}, (∀ θ, Tendsto (a θ) atTop (𝓝 (L θ))) →
      ∀ᶠ N in atTop, ∀ θ, |a θ N - L θ| < η / 12 := fun {a L} h ↦ by
    rw [eventually_all]
    intro θ
    have h1 := ((h θ).sub_const (L θ)).abs
    rw [sub_self, abs_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [close hS, close hmean, close hℓ, hgN, eventually_gt_atTop 0,
    eventually_blockEntropy_div_le (z := fun ω ↦ e θ' ω (n θ')) hT.toMeasurePreserving (hst θ')
      (hem θ') (hfε θ' ε hε) hk (show 0 < η / 12 by positivity)] with N N1 N2 N3 N4 hN N5 θ hθ hpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : ∀ t < N, 0 < p θ' (e θ' ω t) := fun t _ ↦ by
    rcases lt_or_ge t (n θ') with ht | ht
    · exact hpos t ht
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hpos' k
  have h1 := div_le_div_of_nonneg_right (sum_le_of_extNoiseLength_le hε h0 hθ) hNpos.le
  rw [add_div, add_div] at h1
  obtain ⟨g₁, hg₁, hg₁'⟩ := hr θ N
  obtain ⟨g₂, hg₂, hg₂'⟩ := hr θ' N
  have hsum : ∀ θ, ∑ i : Fin N, truncatedEntropy₁ ε (fun ω ↦ e θ ω i) P =
      ∑ t ∈ range N, truncatedEntropy₁ ε (fun ω ↦ e θ ω t) P := fun θ ↦
    Fin.sum_univ_eq_sum_range (fun t ↦ truncatedEntropy₁ ε (fun ω ↦ e θ ω t) P) N
  rw [hg₁.truncatedDependence_eq hε, hg₂.truncatedDependence_eq hε, hsum, hsum, sub_div, sub_div]
  have h2 := div_le_div_of_nonneg_right (hg₁.diffEntropy_le hε) hNpos.le
  rw [hg₁', add_div, Fintype.card_fin, mul_div_cancel_left₀ _ hNpos.ne'] at h2
  have h3 : blockEntropy ε (e θ') P 0 N = truncatedEntropy ε (fun ω (t : Fin N) ↦ e θ' ω t) P := by
    simp only [blockEntropy, zero_add]
  rw [h3] at N5
  have h4 : blockEntropy ε (e θ') P (n θ') k / k ≤ diffEntropy g / k + η / 12 - log ε := by
    rw [div_le_iff₀ hk']
    have h5 : (diffEntropy g / k + η / 12 - log ε) * k =
        diffEntropy g + k * (η / 12) - k * log ε := by field_simp
    rw [h5]
    rw [Fintype.card_fin] at E2
    exact (lt_sub_iff_add_lt.2 E2).le
  have a1 := abs_lt.1 (N1 θ)
  have a2 := abs_lt.1 (N1 θ')
  have a3 := abs_lt.1 (N2 θ)
  have a4 := abs_lt.1 (N2 θ')
  have a5 := abs_lt.1 (N3 θ)
  have a6 := abs_lt.1 (N3 θ')
  have a7 := ((noiseLength_limit hT (hem θ' _) (hp θ') (hpi θ') (hfin θ' _) (hst θ')).1 ε hε).2
  linarith [E1 θ]

end Rissanen1978
