module

public import Rissanen1978.Section3.Limit

/-! # Vector processes

The discussion of the measure of independence is for scalar processes, and the paper adds that the
arguments are valid for vector processes as well (p. 469). Here the values `e₁, …, e_N` are vectors,
and each component is truncated to `±ε/2`. The measure `R_ε(e₁, …, e_N)` compares the joint
distribution of the truncated vectors with the product of the distributions of the single vectors:
the components of one vector may depend on each other. The components of all the vectors are the
values of one function on `ι × κ`, with `ι` the times and `κ` the components, so that Rényi's
theorem and (3.6) (`equation3_6`) apply to them as they are. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory Finset

namespace Rissanen1978

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] {P : Measure Ω}

/-- The measure `R_ε(e₁, …, e_N)` of (3.5) for vectors `e_i`, with the components `e (i, k)`
truncated to `±ε/2`. -/
noncomputable def vectorDependence (ε : ℝ) (e : Ω → ι × κ → ℝ) (P : Measure Ω) : ℝ :=
  dependence (P.map fun ω i ↦ truncate ε fun k ↦ e ω (i, k))

variable [IsProbabilityMeasure P] {e : Ω → ι × κ → ℝ}

/-- **Equation (3.5)** for vectors (`rem:vector`):
`R_ε(e₁, …, e_N) = ∑ᵢ H_ε(eᵢ) - H_ε(e₁, …, e_N) ≥ 0`, with equality only when the truncated vectors
are independent. -/
theorem vectorDependence_eq (he : Measurable e) {ε : ℝ}
    (h : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (e ω i / ε))) :
    vectorDependence ε e P =
        ∑ i, truncatedEntropy ε (fun ω k ↦ e ω (i, k)) P - truncatedEntropy ε e P ∧
      0 ≤ vectorDependence ε e P ∧
      (vectorDependence ε e P = 0 ↔ P.map (fun ω i ↦ truncate ε fun k ↦ e ω (i, k)) =
        Measure.pi fun i ↦ P.map fun ω ↦ truncate ε fun k ↦ e ω (i, k)) := by
  have hb : ∀ i, Measurable fun ω k ↦ e ω (i, k) := fun i ↦ by fun_prop
  have hm : Measurable fun ω i ↦ truncate ε fun k ↦ e ω (i, k) :=
    Measurable.of_eval fun i ↦ measurable_truncate_comp (hb i) ε
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 inferInstance
  have h1 : ∀ i, (P.map fun ω i ↦ truncate ε fun k ↦ e ω (i, k)).map (fun l ↦ l i) =
      P.map fun ω ↦ truncate ε fun k ↦ e ω (i, k) := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) hm]
    rfl
  have h2 : ∀ i, FiniteLawEntropy
      ((P.map fun ω i ↦ truncate ε fun k ↦ e ω (i, k)).map fun l ↦ l i) := fun i ↦ by
    rw [h1]
    exact (truncatedDependence_eq (hb i) fun k ↦ h (i, k)).1
  have h3 : P.map (fun ω i ↦ truncate ε fun k ↦ e ω (i, k)) =
      (P.map fun ω ↦ truncate ε (e ω)).map (MeasurableEquiv.curry ι κ ℤ) := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_truncate_comp he ε)]
    rfl
  have h4 := dependence_nonneg_and_eq_zero_iff h2
  simp only [h1] at h4
  refine ⟨?_, h4⟩
  rw [vectorDependence, (equation3_5 h2).2.2]
  simp only [h1]
  rw [h3, (lawEntropy_map_equiv _ _).1]
  rfl

theorem IsRegular.vectorDependence_eq {f : (ι × κ → ℝ) → ℝ} (h : IsRegular e f P) {ε : ℝ}
    (hε : 0 < ε) : vectorDependence ε e P =
      ∑ i, truncatedEntropy ε (fun ω k ↦ e ω (i, k)) P - truncatedEntropy ε e P :=
  (Rissanen1978.vectorDependence_eq h.measurable (h.finite₁ hε)).1

/-- **The minimization of `R_ε`** for vectors (`rem:vector`), as in `minimization`: among models
that preserve volumes, for all small `ε` each model whose sum `∑ᵢ H_ε(eᵢ)` is at most that of `θ'`
has a measure `R_ε` that is at most that of `θ'`, up to `η`. -/
theorem minimization_vector {Θ : Type*} {x : Ω → ι × κ → ℝ} {f : (ι × κ → ℝ) → ℝ}
    (hx : HasEntropy x f P) {φ : Θ → (ι × κ → ℝ) ≃ᵐ (ι × κ → ℝ)} (hφ : ∀ θ, MeasurePreserving (φ θ))
    (h : ∀ θ i, FiniteLawEntropy (P.map fun ω ↦ round (φ θ (x ω) i))) (θ' : Θ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ θ,
      ∑ i, truncatedEntropy ε (fun ω k ↦ φ θ (x ω) (i, k)) P ≤
          ∑ i, truncatedEntropy ε (fun ω k ↦ φ θ' (x ω) (i, k)) P →
        vectorDependence ε (fun ω ↦ φ θ (x ω)) P ≤
          vectorDependence ε (fun ω ↦ φ θ' (x ω)) P + η := by
  have hr := fun θ ↦ hx.comp (hφ θ) (h θ)
  filter_upwards [(hr θ').1.tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    self_mem_nhdsWithin] with ε h2 hε θ h3
  have h4 := (hr θ).1.diffEntropy_le hε
  rw [(hr θ).1.vectorDependence_eq hε, (hr θ').1.vectorDependence_eq hε]
  rw [(hr θ).2] at h4
  rw [(hr θ').2] at h2
  linarith

/-- As `ε → 0`, the measure `R_ε(e₁, …, e_N)` of vectors with densities tends to
`∑ᵢ h(eᵢ) - h(e₁, …, e_N)`. -/
theorem tendsto_vectorDependence {g : (ι × κ → ℝ) → ℝ} (he : IsRegular e g P)
    {g₁ : ι → (κ → ℝ) → ℝ} (hg : ∀ i, IsDensityOf (g₁ i) (fun ω k ↦ e ω (i, k)) P volume)
    (hgi : ∀ i, Integrable fun x ↦ negMulLog (g₁ i x)) :
    Tendsto (fun ε ↦ vectorDependence ε e P) (𝓝[>] 0)
      (𝓝 (∑ i, diffEntropy (g₁ i) - diffEntropy g)) := by
  have hb : ∀ i, IsRegular (fun ω k ↦ e ω (i, k)) (g₁ i) P := fun i ↦
    ⟨⟨by have := he.measurable; fun_prop, hg i, hgi i⟩, fun k ↦ he.finite (i, k)⟩
  refine ((tendsto_finsetSum Finset.univ fun i _ ↦ (hb i).tendsto).sub he.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [he.vectorDependence_eq hε, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  push_cast
  ring

omit [Fintype ι] in
/-- **The first term of the length (3.3) in the limit** for vectors with `q` components
(`rem:vector`), as in `noiseLength_limit`: `-(1/N) ∑ log ε^q p(e_t)` tends almost surely to
`h(p) - q log ε`, which `H_ε(e_t)` exceeds by an amount that tends to zero as `ε → 0`. As there, a
value `p(e_t) = 0` before the time `t₀` counts as `0`. -/
theorem noiseLength_limit_vector {T : Ω → Ω} (hT : Ergodic T P) {z : Ω → κ → ℝ} {p : (κ → ℝ) → ℝ}
    (hz : IsRegular z p P) {t₀ : ℕ} {e : Ω → ℕ → κ → ℝ} (he : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω)) :
    (∀ ε > 0, (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        (∑ t ∈ range N, -log (ε ^ Fintype.card κ * p (e ω t))) / N) atTop
          (𝓝 (diffEntropy p - Fintype.card κ * log ε))) ∧
      0 ≤ truncatedEntropy ε z P - (diffEntropy p - Fintype.card κ * log ε)) ∧
      Tendsto (fun ε ↦ truncatedEntropy ε z P - (diffEntropy p - Fintype.card κ * log ε)) (𝓝[>] 0)
        (𝓝 0) := by
  refine ⟨fun ε hε ↦ ⟨?_, by linarith [hz.diffEntropy_le hε]⟩, ?_⟩
  · have h1 := ae_tendsto_average_neg_log_self hT hz.measurable hz.isDensityOf hz.integrable he
      (pow_pos hε (Fintype.card κ))
    rwa [log_pow] at h1
  · have h1 := hz.tendsto.sub_const (diffEntropy p)
    rw [sub_self] at h1
    exact h1.congr fun ε ↦ by ring

omit [Fintype ι] in
/-- **The minimizing parameters in the limit** for vectors with `q` components (`rem:vector`), as in
`minimizing_parameter_limit`. Here `φ θ N` is the correspondence between the first `N` vectors of
the data and of the noise `e^θ` in the model `θ`, which preserves volumes, and the precision `δ` is
below a bound that depends on `N`. -/
theorem minimizing_parameter_limit_vector {Θ : Type*} [Finite Θ] {x : Ω → ℕ → κ → ℝ}
    {f : ∀ N, (Fin N × κ → ℝ) → ℝ}
    (hx : ∀ N, HasEntropy (fun ω (i : Fin N × κ) ↦ x ω i.1 i.2) (f N) P)
    {φ : ∀ (_ : Θ) (N : ℕ), (Fin N × κ → ℝ) ≃ᵐ (Fin N × κ → ℝ)}
    (hφ : ∀ θ N, MeasurePreserving (φ θ N)) {e : Θ → Ω → ℕ → κ → ℝ}
    (he : ∀ θ N ω (i : Fin N × κ), φ θ N (fun j ↦ x ω j.1 j.2) i = e θ ω i.1 i.2)
    {p : Θ → ℕ → (κ → ℝ) → ℝ} (hp : ∀ θ t, IsDensityOf (p θ t) (fun ω ↦ e θ ω t) P volume)
    (hpi : ∀ θ t, Integrable fun y ↦ negMulLog (p θ t y))
    (hfin : ∀ θ t k, FiniteLawEntropy (P.map fun ω ↦ round (e θ ω t k)))
    {q : Θ → (κ → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε) {ℓ : Θ → ℕ → ℝ}
    (hℓ : ∀ θ, Tendsto (fun N : ℕ ↦ ℓ θ N / N) atTop (𝓝 0))
    (hlow : ∀ θ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop,
      ((∑ t ∈ range N, (diffEntropy (p θ t) - Fintype.card κ * log ε) - N * η : ℝ) : EReal) ≤
        extNoiseLength N (ε ^ Fintype.card κ) (q θ) (e θ ω))
    (hex : ∀ θ, ∃ θ₀, (∀ ω t, e θ₀ ω t = e θ ω t) ∧ (∀ᵐ ω ∂P, ∀ t, 0 < q θ₀ (e θ₀ ω t)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ t ∈ range N, -log (ε ^ Fintype.card κ * q θ₀ (e θ₀ ω t))) / N -
        (∑ t ∈ range N, (diffEntropy (p θ₀ t) - Fintype.card κ * log ε)) / N) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ θ,
      (∀ θ', extNoiseLength N (ε ^ Fintype.card κ) (q θ) (e θ ω) + ℓ θ N ≤
        extNoiseLength N (ε ^ Fintype.card κ) (q θ') (e θ' ω) + ℓ θ' N) →
      ∀ θ', vectorDependence δ (fun ω (i : Fin N × κ) ↦ e θ ω i.1 i.2) P / N ≤
        vectorDependence δ (fun ω (i : Fin N × κ) ↦ e θ' ω i.1 i.2) P / N + η := by
  have : Countable Θ := Finite.to_countable
  choose θ₀ hθ₀ hpos hθ₀' using hex
  have hmean : ∀ θ, ∀ N : ℕ, 0 < N →
      ∑ t ∈ range N, (diffEntropy (p θ t) - Fintype.card κ * log ε) =
        ∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N) +
          N * (diffEntropy (f N) / N - Fintype.card κ * log ε) := fun θ N hN ↦ by
    have : (N : ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have hR : ∀ θ N, Tendsto (fun δ ↦ vectorDependence δ (fun ω (i : Fin N × κ) ↦ e θ ω i.1 i.2) P)
      (𝓝[>] 0) (𝓝 (∑ t ∈ range N, diffEntropy (p θ t) - diffEntropy (f N))) := fun θ N ↦ by
    have h1 : ∀ ω, φ θ N (fun j ↦ x ω j.1 j.2) = fun i : Fin N × κ ↦ e θ ω i.1 i.2 :=
      fun ω ↦ funext (he θ N ω)
    obtain ⟨h2, h3⟩ := (hx N).comp (hφ θ N) fun i ↦ by simpa only [h1] using hfin θ i.1 i.2
    simp only [h1] at h2
    have h4 := tendsto_vectorDependence h2 (g₁ := fun t ↦ p θ t) (fun t ↦ hp θ t) fun t ↦ hpi θ t
    rwa [h3, Fin.sum_univ_eq_sum_range fun t ↦ diffEntropy (p θ t) volume] at h4
  filter_upwards [ae_all_iff.2 hlow, ae_all_iff.2 hθ₀', ae_all_iff.2 hpos] with ω h1 h2 h0 η hη
  have key := eventually_minimizer_le (θ₀ := θ₀)
    (L := fun θ N ↦ extNoiseLength N (ε ^ Fintype.card κ) (q θ) (e θ ω))
    (c := fun N ↦ diffEntropy (f N) / N - Fintype.card κ * log ε)
    (R := fun θ N δ ↦ vectorDependence δ (fun ω (i : Fin N × κ) ↦ e θ ω i.1 i.2) P)
    hR hℓ (fun θ η hη ↦ ?_) (fun θ N ↦ by simp only [hθ₀ θ])
    (fun θ N ↦ extNoiseLength_of_pos (pow_pos hε _) fun t _ ↦ h0 θ t)
    (fun θ ↦ (h2 θ).congr' ?_) η hη
  · filter_upwards [key] with N hN
    filter_upwards [hN] with δ hδ θ hθ
    exact hδ θ fun θ' ↦ hθ (θ₀ θ')
  · filter_upwards [h1 θ η hη, eventually_gt_atTop 0] with N h3 hN
    rwa [hmean θ N hN] at h3
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hmean (θ₀ θ) N hN, add_div, mul_div_cancel_left₀ _ (by positivity)]

end Rissanen1978
