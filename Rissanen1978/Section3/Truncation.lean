module

public import Rissanen1978.Section3.Independence
public import Rissanen1978.Section3.Model
public import Rissanen1978.Basic.InformationTheory.Truncation

/-! # Truncated variables and the choice of the model

For the variables `e₁, …, e_N` truncated to `±ε/2`, `R_ε(e₁, …, e_N) = ∑ᵢ H_ε(eᵢ) - H_ε(e₁, …, e_N)`.
The ratio (3.6) of the entropy of the truncated noise and that of the truncated data tends to one as
`ε → 0`. For the models that preserve volumes, the entropies of the truncated noise of two models
agree up to a term that tends to zero, so that `R_ε` and the sum `∑ᵢ H_ε(eᵢ)` are minimized by the
same parameters up to such a term. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory

namespace Rissanen1978

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- The measure `R_ε(e₁, …, e_N)` of (3.5) for the variables truncated to `±ε/2`. -/
noncomputable def truncatedDependence (ε : ℝ) (e : Ω → ι → ℝ) (P : Measure Ω) : ℝ :=
  dependence (P.map fun ω ↦ truncate ε (e ω))

omit [Fintype ι] in
theorem measurable_truncate_comp {e : Ω → ι → ℝ} (he : Measurable e) (ε : ℝ) :
    Measurable fun ω ↦ truncate ε (e ω) :=
  (measurable_truncate ε).comp he

omit [Fintype ι] in
theorem marginal_map_truncate {e : Ω → ι → ℝ} (he : Measurable e) (ε : ℝ) (i : ι) :
    ((P.map fun ω ↦ truncate ε (e ω)).map fun l ↦ l i) = P.map fun ω ↦ round (e ω i / ε) := by
  rw [Measure.map_map (measurable_pi_apply i) (measurable_truncate_comp he ε)]
  rfl

variable [IsProbabilityMeasure P]

omit [Fintype ι] in
theorem isProbabilityMeasure_map_truncate_comp {e : Ω → ι → ℝ} (he : Measurable e) (ε : ℝ) :
    IsProbabilityMeasure (P.map fun ω ↦ truncate ε (e ω)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_truncate_comp he ε).aemeasurable).2 inferInstance

/-- Equation (3.5) for the truncated variables: `R_ε(e₁, …, e_N) = ∑ᵢ H_ε(eᵢ) - H_ε(e₁, …, e_N)`. -/
theorem truncatedDependence_eq {e : Ω → ι → ℝ} (he : Measurable e) {ε : ℝ}
    (h : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (e ω i / ε))) :
    FiniteLawEntropy (P.map fun ω ↦ truncate ε (e ω)) ∧
      truncatedDependence ε e P =
        ∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P - truncatedEntropy ε e P := by
  have := isProbabilityMeasure_map_truncate_comp (P := P) he ε
  have h1 := equation3_5 (P := P.map fun ω ↦ truncate ε (e ω)) fun i ↦ by
    rw [marginal_map_truncate he]; exact h i
  refine ⟨h1.1, ?_⟩
  rw [truncatedDependence, h1.2.2]
  simp only [marginal_map_truncate he]
  rfl

/-- A random vector with a density whose components have integer parts of finite entropy: then all
the entropies of (3.5) are finite, for every precision. -/
structure IsRegular (e : Ω → ι → ℝ) (f : (ι → ℝ) → ℝ) (P : Measure Ω) : Prop where
  measurable : Measurable e
  isDensityOf : IsDensityOf f e P volume
  integrable : Integrable fun x ↦ negMulLog (f x)
  finite : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (e ω i))

namespace IsRegular

variable {e : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} (h : IsRegular e f P)
include h

theorem finite₁ {ε : ℝ} (hε : 0 < ε) (i : ι) :
    FiniteLawEntropy (P.map fun ω ↦ round (e ω i / ε)) := by
  obtain ⟨g, hg⟩ := h.isDensityOf.exists_marginal h.measurable i
  exact hg.finiteLawEntropy_round ((measurable_pi_apply i).comp h.measurable) (h.finite i) hε

theorem truncatedDependence_eq {ε : ℝ} (hε : 0 < ε) :
    truncatedDependence ε e P =
      ∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P - truncatedEntropy ε e P :=
  (Rissanen1978.truncatedDependence_eq h.measurable (h.finite₁ hε)).2

theorem tendsto : Tendsto (fun ε ↦ truncatedEntropy ε e P + Fintype.card ι * log ε) (𝓝[>] 0)
    (𝓝 (diffEntropy f)) :=
  h.isDensityOf.tendsto_truncatedEntropy h.measurable
    (Rissanen1978.truncatedDependence_eq h.measurable (h.finite₁ one_pos)).1 h.integrable

/-- The entropy of the truncated variables grows like `N log (1/ε)`. -/
theorem tendsto_div : Tendsto (fun ε ↦ truncatedEntropy ε e P / -log ε) (𝓝[>] 0)
    (𝓝 (Fintype.card ι)) := by
  have hlog : Tendsto (fun ε ↦ -log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have h1 := (h.tendsto.div_atTop hlog).add_const (Fintype.card ι : ℝ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with ε hε
  have : log ε ≠ 0 := by linarith
  field_simp
  ring

end IsRegular

/-- **Equation (3.6)** (`eq:3.6`). Let the noise `(e₁, …, e_N)` and the data `(x₁, …, x_N)` have
densities. The ratio `ρ_ε = H_ε(e₁, …, e_N) / H_μ(x₁, …, x_N)` of the entropies of the truncated
variables goes to one as `ε` goes to zero, when `μ = ε`, and hence when `μ` is determined for each `ε`
so that the ratio is as near to one as possible, or only as near as for `μ = ε`. -/
theorem equation3_6 [Nonempty ι] {e x : Ω → ι → ℝ} {g f : (ι → ℝ) → ℝ} (he : IsRegular e g P)
    (hx : IsRegular x f P) :
    Tendsto (fun ε ↦ truncatedEntropy ε e P / truncatedEntropy ε x P) (𝓝[>] 0) (𝓝 1) ∧
      ∀ μ : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, |truncatedEntropy ε e P / truncatedEntropy (μ ε) x P - 1| ≤
          |truncatedEntropy ε e P / truncatedEntropy ε x P - 1|) →
        Tendsto (fun ε ↦ truncatedEntropy ε e P / truncatedEntropy (μ ε) x P) (𝓝[>] 0) (𝓝 1) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlog : Tendsto (fun ε ↦ -log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun ε ↦ truncatedEntropy ε e P / truncatedEntropy ε x P) (𝓝[>] 0) (𝓝 1) := by
    have h2 := he.tendsto_div.div hx.tendsto_div hN
    rw [div_self hN] at h2
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with ε hε
    exact div_div_div_cancel_right₀ hε.ne' _ _
  refine ⟨h1, fun μ hμ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hμ h1

/-- The relation between (3.5) and (3.6) (`rem:ratio`):
`R_ε(e₁, …, e_N) / H_μ(x₁, …, x_N) = ∑ᵢ H_ε(eᵢ) / H_μ(x₁, …, x_N) - ρ_ε`. -/
theorem truncatedDependence_div {e x : Ω → ι → ℝ} {g : (ι → ℝ) → ℝ} (he : IsRegular e g P) {ε : ℝ}
    (hε : 0 < ε) (μ : ℝ) :
    truncatedDependence ε e P / truncatedEntropy μ x P =
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P) / truncatedEntropy μ x P -
        truncatedEntropy ε e P / truncatedEntropy μ x P := by
  rw [he.truncatedDependence_eq hε, sub_div]

omit [Fintype ι] in
theorem truncate_smul {c : ℝ} (hc : c ≠ 0) (ε : ℝ) (x : ι → ℝ) :
    truncate ε (c • x) = truncate (ε / c) x := by
  funext i
  simp only [truncate, Pi.smul_apply, smul_eq_mul]
  congr 1
  field_simp

omit [IsProbabilityMeasure P] in
/-- A change of scale of the variables is a change of the precision. -/
theorem truncated_smul {c : ℝ} (hc : c ≠ 0) (ε : ℝ) (x : Ω → ι → ℝ) :
    truncatedEntropy ε (fun ω ↦ c • x ω) P = truncatedEntropy (ε / c) x P ∧
      (∀ i, truncatedEntropy₁ ε (fun ω ↦ (c • x ω) i) P =
        truncatedEntropy₁ (ε / c) (fun ω ↦ x ω i) P) ∧
      truncatedDependence ε (fun ω ↦ c • x ω) P = truncatedDependence (ε / c) x P := by
  refine ⟨by simp only [truncatedEntropy, truncate_smul hc], fun i ↦ ?_,
    by simp only [truncatedDependence, truncate_smul hc]⟩
  have h : ∀ ω, round ((c • x ω) i / ε) = round (x ω i / (ε / c)) := fun ω ↦
    congrFun (truncate_smul hc ε (x ω)) i
  simp only [truncatedEntropy₁, h]

/-! ### The minimizing parameters -/

section Minimization

variable {e e' : Ω → ι → ℝ} {g g' : (ι → ℝ) → ℝ}

/-- For two noise vectors whose densities have the same entropy, the difference of the values of
`R_ε` and that of the sums `∑ᵢ H_ε(eᵢ)` agree up to a term that tends to zero. -/
theorem tendsto_dependence_sub_sum (he : IsRegular e g P) (he' : IsRegular e' g' P)
    (h : diffEntropy g = diffEntropy g') :
    Tendsto (fun ε ↦ (truncatedDependence ε e P - truncatedDependence ε e' P) -
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P - ∑ i, truncatedEntropy₁ ε (fun ω ↦ e' ω i) P))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := he'.tendsto.sub he.tendsto
  rw [h, sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [he.truncatedDependence_eq hε, he'.truncatedDependence_eq hε]
  ring

omit [IsProbabilityMeasure P] in
/-- The noise of the data in a model that preserves volumes. -/
theorem IsRegular.comp {x : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} (hx : IsRegular x f P)
    {φ : (ι → ℝ) ≃ᵐ (ι → ℝ)} (hφ : MeasurePreserving φ)
    (h : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (φ (x ω) i))) :
    IsRegular (fun ω ↦ φ (x ω)) (fun y ↦ f (φ.symm y)) P ∧
      diffEntropy (fun y ↦ f (φ.symm y)) = diffEntropy f :=
  ⟨⟨φ.measurable.comp hx.measurable, hx.isDensityOf.comp_measurePreserving hx.measurable hφ,
    hφ.symm.integrable_comp_emb φ.symm.measurableEmbedding |>.2 hx.integrable, h⟩,
    hφ.symm.integral_comp' fun x ↦ negMulLog (f x)⟩

/-- **The minimization of `R_ε`** (`rem:min`). Let `θ` range over models that preserve volumes, `φ θ`
being the correspondence between the data and the noise, and let `e^θ = φ θ (x)`. Then for small `ε`
the function `θ ↦ R_ε(e^θ)` is, up to a constant and a term that tends to zero, the sum
`θ ↦ ∑ᵢ H_ε(eᵢ^θ)`; and among finitely many models, for every `η > 0`, all small `ε` have the property
that a model minimizing the sum minimizes `R_ε` up to `η`, and conversely.

The print concludes this for all invertible models. For those it is false:
`minimization_counterexample`. -/
theorem minimization {Θ : Type*} {x : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} (hx : IsRegular x f P)
    {φ : Θ → (ι → ℝ) ≃ᵐ (ι → ℝ)} (hφ : ∀ θ, MeasurePreserving (φ θ))
    (h : ∀ θ i, FiniteLawEntropy (P.map fun ω ↦ round (φ θ (x ω) i))) :
    (∀ θ θ', Tendsto (fun ε ↦
      (truncatedDependence ε (fun ω ↦ φ θ (x ω)) P -
        truncatedDependence ε (fun ω ↦ φ θ' (x ω)) P) -
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ (x ω) i) P -
        ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ' (x ω) i) P)) (𝓝[>] 0) (𝓝 0)) ∧
    (Finite Θ → ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ θ,
      ((∀ θ', ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ (x ω) i) P ≤
          ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ' (x ω) i) P) →
        ∀ θ', truncatedDependence ε (fun ω ↦ φ θ (x ω)) P ≤
          truncatedDependence ε (fun ω ↦ φ θ' (x ω)) P + η) ∧
      ((∀ θ', truncatedDependence ε (fun ω ↦ φ θ (x ω)) P ≤
          truncatedDependence ε (fun ω ↦ φ θ' (x ω)) P) →
        ∀ θ', ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ (x ω) i) P ≤
          ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ' (x ω) i) P + η)) := by
  have h1 : ∀ θ θ', Tendsto (fun ε ↦
      (truncatedDependence ε (fun ω ↦ φ θ (x ω)) P -
        truncatedDependence ε (fun ω ↦ φ θ' (x ω)) P) -
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ (x ω) i) P -
        ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ' (x ω) i) P)) (𝓝[>] 0) (𝓝 0) := fun θ θ' ↦
    tendsto_dependence_sub_sum (hx.comp (hφ θ) (h θ)).1 (hx.comp (hφ θ') (h θ')).1
      ((hx.comp (hφ θ) (h θ)).2.trans (hx.comp (hφ θ') (h θ')).2.symm)
  refine ⟨h1, fun hΘ η hη ↦ ?_⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ θ', |(truncatedDependence ε (fun ω ↦ φ θ (x ω)) P -
      truncatedDependence ε (fun ω ↦ φ θ' (x ω)) P) -
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ (x ω) i) P -
        ∑ i, truncatedEntropy₁ ε (fun ω ↦ φ θ' (x ω) i) P)| < η := by
    rw [eventually_all]
    intro θ
    rw [eventually_all]
    intro θ'
    have h3 := (h1 θ θ').abs
    rw [abs_zero] at h3
    exact h3.eventually (gt_mem_nhds hη)
  filter_upwards [h2] with ε h3 θ
  refine ⟨fun h4 θ' ↦ ?_, fun h4 θ' ↦ ?_⟩ <;>
  · have h5 := abs_lt.1 (h3 θ θ')
    linarith [h4 θ']

/-- The minimization of `R_ε` over finitely many models (3.2) that preserve volumes, such as the linear
ones (4.1), with the noise `e^θ` that the model `θ` assigns to the data `x₁, …, x_N`. -/
theorem minimization_models {Θ : Type*} [Finite Θ] {N : ℕ} {x : Ω → ℕ → ℝ} {f : (Fin N → ℝ) → ℝ}
    (hx : IsRegular (fun ω (t : Fin N) ↦ x ω t) f P) {n m : Θ → ℕ}
    {M : ∀ θ, DynamicModel (n θ) (m θ)} (hM : ∀ θ, (M θ).VolumePreserving)
    (h : ∀ θ (t : Fin N), FiniteLawEntropy (P.map fun ω ↦ round ((M θ).noise (x ω) t))) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ θ,
      (∀ θ', ∑ t : Fin N, truncatedEntropy₁ ε (fun ω ↦ (M θ).noise (x ω) t) P ≤
          ∑ t : Fin N, truncatedEntropy₁ ε (fun ω ↦ (M θ').noise (x ω) t) P) →
        ∀ θ', truncatedDependence ε (fun ω (t : Fin N) ↦ (M θ).noise (x ω) t) P ≤
          truncatedDependence ε (fun ω (t : Fin N) ↦ (M θ').noise (x ω) t) P + η := by
  have h1 : ∀ θ ω, (hM θ).noiseMeasurableEquiv N (fun t : Fin N ↦ x ω t) =
      fun t : Fin N ↦ (M θ).noise (x ω) t := fun θ ω ↦
    funext fun t ↦ (M θ).noiseEquiv_apply N (x ω) t
  have h2 := (minimization hx (φ := fun θ ↦ (hM θ).noiseMeasurableEquiv N)
    (fun θ ↦ (hM θ).measurePreserving_noiseEquiv N)
    (fun θ t ↦ by simpa only [h1] using h θ t)).2 inferInstance η hη
  simp only [h1] at h2
  exact h2.mono fun ε h3 θ ↦ (h3 θ).1

/-- For a model that preserves volumes, `R_ε(e₁, …, e_N)` tends to
`∑ᵢ h(eᵢ) - h(x₁, …, x_N)` as `ε → 0`, where `h` denotes the entropy of a density. -/
theorem tendsto_truncatedDependence {e : Ω → ι → ℝ} {g : (ι → ℝ) → ℝ} (he : IsRegular e g P)
    {g₁ : ι → ℝ → ℝ} (hg : ∀ i, IsDensityOf (g₁ i) (fun ω ↦ e ω i) P volume)
    (hgi : ∀ i, Integrable fun x ↦ negMulLog (g₁ i x)) :
    Tendsto (fun ε ↦ ∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P + Fintype.card ι * log ε) (𝓝[>] 0)
        (𝓝 (∑ i, diffEntropy (g₁ i))) ∧
      Tendsto (fun ε ↦ truncatedDependence ε e P) (𝓝[>] 0)
        (𝓝 (∑ i, diffEntropy (g₁ i) - diffEntropy g)) := by
  have h1 : Tendsto (fun ε ↦ ∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P + Fintype.card ι * log ε)
      (𝓝[>] 0) (𝓝 (∑ i, diffEntropy (g₁ i))) := by
    have h2 := tendsto_finsetSum Finset.univ fun i _ ↦ (hg i).tendsto_truncatedEntropy₁
      ((measurable_pi_apply i).comp he.measurable) (he.finite i) (hgi i)
    refine h2.congr fun ε ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨h1, (h1.sub he.tendsto).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [he.truncatedDependence_eq hε]
  ring

end Minimization

end Rissanen1978
