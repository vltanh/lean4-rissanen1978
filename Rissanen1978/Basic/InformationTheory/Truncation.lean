module

public import Rissanen1978.Basic.InformationTheory.Quantization
public import InformationTheory.Ensembles.Density

/-! # The entropy of truncated random variables

Rényi's theorem (`InformationTheory.tendsto_lawEntropy_truncate`) for random vectors and for real
random variables with a density.

## Main definitions

* `InformationTheory.truncatedEntropy ε e P`: the entropy `H_ε(e₁, …, e_N)` of the random variables
  `e₁, …, e_N` rounded to the nearest multiples of `ε`.
* `InformationTheory.truncatedEntropy₁ ε z P`: the same for one variable.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Transport -/

/-- A transformation that preserves the measures carries a density to a density. -/
theorem IsDensityOf.comp_measurePreserving {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {ν : Measure E} {ν' : Measure F} {Y : Ω → E} {p : E → ℝ} (h : IsDensityOf p Y P ν)
    (hY : Measurable Y) {φ : E ≃ᵐ F} (hφ : MeasurePreserving φ ν ν') :
    IsDensityOf (fun y ↦ p (φ.symm y)) (fun ω ↦ φ (Y ω)) P ν' := by
  refine ⟨fun _ ↦ h.nonneg _,
    h.aemeasurable.comp_quasiMeasurePreserving hφ.symm.quasiMeasurePreserving, ?_⟩
  rw [show (fun ω ↦ φ (Y ω)) = φ ∘ Y from rfl, ← Measure.map_map φ.measurable hY, h.map_eq]
  ext s hs
  rw [Measure.map_apply φ.measurable hs, withDensity_apply _ (φ.measurable hs),
    withDensity_apply _ hs, ← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding]
  simp

theorem lawEntropy_map_equiv {K K' : Type*} [MeasurableSpace K] [MeasurableSpace K']
    (φ : K ≃ᵐ K') (μ : Measure K) :
    lawEntropy (μ.map φ) = lawEntropy μ ∧ (FiniteLawEntropy (μ.map φ) ↔ FiniteLawEntropy μ) := by
  have h : ∀ k, (μ.map φ).real {φ k} = μ.real {k} := fun k ↦ by
    rw [measureReal_def, φ.map_apply, measureReal_def]
    congr 2
    ext l
    simp
  constructor
  · rw [lawEntropy, ← φ.toEquiv.tsum_eq]
    exact tsum_congr fun k ↦ congrArg negMulLog (h k)
  · rw [FiniteLawEntropy, ← φ.toEquiv.summable_iff]
    exact summable_congr fun k ↦ congrArg negMulLog (h k)

/-! ### Vectors -/

section Vector

variable {ι : Type*} [Fintype ι] {e : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ}

/-- The entropy `H_ε(e₁, …, e_N)` of the variables `e₁, …, e_N` truncated to `±ε/2`, in natural
units. -/
noncomputable def truncatedEntropy (ε : ℝ) (e : Ω → ι → ℝ) (P : Measure Ω) : ℝ :=
  lawEntropy (P.map fun ω ↦ truncate ε (e ω))

theorem IsDensityOf.map_truncate (h : IsDensityOf f e P volume) (he : Measurable e) (ε : ℝ) :
    P.map (fun ω ↦ truncate ε (e ω)) = (densityLaw f).map (truncate ε) := by
  rw [show (fun ω ↦ truncate ε (e ω)) = truncate ε ∘ e from rfl,
    ← Measure.map_map (measurable_truncate ε) he, h.map_eq, densityLaw]

variable [IsProbabilityMeasure P] (h : IsDensityOf f e P volume) (he : Measurable e)
  (h1 : FiniteLawEntropy (P.map fun ω ↦ truncate 1 (e ω)))
include h he h1

theorem IsDensityOf.finiteLawEntropy_truncate {ε : ℝ} (hε : 0 < ε) :
    FiniteLawEntropy (P.map fun ω ↦ truncate ε (e ω)) := by
  rw [h.map_truncate he] at h1 ⊢
  exact InformationTheory.finiteLawEntropy_truncate (h.isProbDensity he) h1 hε

/-- **Rényi's theorem** for a random vector: `H_ε(e₁, …, e_N) + N log ε → h(f)`. -/
theorem IsDensityOf.tendsto_truncatedEntropy (hh : Integrable fun x ↦ negMulLog (f x)) :
    Tendsto (fun ε ↦ truncatedEntropy ε e P + Fintype.card ι * log ε) (𝓝[>] 0)
      (𝓝 (diffEntropy f)) := by
  rw [h.map_truncate he] at h1
  simp only [truncatedEntropy, h.map_truncate he]
  exact tendsto_lawEntropy_truncate (h.isProbDensity he) h1 hh

theorem IsDensityOf.diffEntropy_le_truncatedEntropy (hh : Integrable fun x ↦ negMulLog (f x))
    {ε : ℝ} (hε : 0 < ε) :
    diffEntropy f ≤ truncatedEntropy ε e P + Fintype.card ι * log ε := by
  rw [h.map_truncate he] at h1
  simp only [truncatedEntropy, h.map_truncate he]
  exact diffEntropy_le_lawEntropy_truncate (h.isProbDensity he) h1 hh hε

end Vector

/-! ### One variable -/

section One

variable {z : Ω → ℝ} {g : ℝ → ℝ}

/-- The entropy `H_ε(z)` of one variable truncated to `±ε/2`, in natural units. -/
noncomputable def truncatedEntropy₁ (ε : ℝ) (z : Ω → ℝ) (P : Measure Ω) : ℝ :=
  lawEntropy (P.map fun ω ↦ round (z ω / ε))

theorem measurable_round_div (ε : ℝ) : Measurable fun x : ℝ ↦ round (x / ε) := by
  simp only [round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

theorem map_truncate_unit (hz : Measurable z) (ε : ℝ) :
    P.map (fun ω ↦ truncate ε fun _ : Unit ↦ z ω) =
      (P.map fun ω ↦ round (z ω / ε)).map (MeasurableEquiv.funUnique Unit ℤ).symm := by
  have h : Measurable fun ω ↦ round (z ω / ε) := (measurable_round_div ε).comp hz
  rw [Measure.map_map (MeasurableEquiv.measurable _) h]
  rfl

theorem truncatedEntropy_unit (hz : Measurable z) (ε : ℝ) :
    truncatedEntropy ε (fun ω (_ : Unit) ↦ z ω) P = truncatedEntropy₁ ε z P := by
  rw [truncatedEntropy, map_truncate_unit hz, (lawEntropy_map_equiv _ _).1, truncatedEntropy₁]

theorem finiteLawEntropy_unit (hz : Measurable z) (ε : ℝ) :
    FiniteLawEntropy (P.map fun ω ↦ truncate ε fun _ : Unit ↦ z ω) ↔
      FiniteLawEntropy (P.map fun ω ↦ round (z ω / ε)) := by
  rw [map_truncate_unit hz, (lawEntropy_map_equiv _ _).2]

theorem IsDensityOf.unit (h : IsDensityOf g z P volume) (hz : Measurable z) :
    IsDensityOf (fun x : Unit → ℝ ↦ g (x ())) (fun ω (_ : Unit) ↦ z ω) P volume :=
  h.comp_measurePreserving hz (φ := (MeasurableEquiv.funUnique Unit ℝ).symm)
    (volume_preserving_funUnique Unit ℝ).symm

theorem integral_unit (u : ℝ → ℝ) : ∫ x : Unit → ℝ, u (x ()) = ∫ x, u x :=
  (volume_preserving_funUnique Unit ℝ).integral_comp' u

theorem integrable_unit {u : ℝ → ℝ} :
    Integrable (fun x : Unit → ℝ ↦ u (x ())) ↔ Integrable u :=
  (volume_preserving_funUnique Unit ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding

variable [IsProbabilityMeasure P] (h : IsDensityOf g z P volume) (hz : Measurable z)
  (h1 : FiniteLawEntropy (P.map fun ω ↦ round (z ω)))
include h hz h1

theorem IsDensityOf.finiteLawEntropy_round {ε : ℝ} (hε : 0 < ε) :
    FiniteLawEntropy (P.map fun ω ↦ round (z ω / ε)) := by
  rw [← finiteLawEntropy_unit hz]
  refine (h.unit hz).finiteLawEntropy_truncate (by fun_prop) ?_ hε
  rw [finiteLawEntropy_unit hz]
  simpa using h1

/-- **Rényi's theorem** for one variable: `H_ε(z) + log ε → h(g)`. -/
theorem IsDensityOf.tendsto_truncatedEntropy₁ (hh : Integrable fun x ↦ negMulLog (g x)) :
    Tendsto (fun ε ↦ truncatedEntropy₁ ε z P + log ε) (𝓝[>] 0) (𝓝 (diffEntropy g)) := by
  have h2 := (h.unit hz).tendsto_truncatedEntropy (by fun_prop)
    (by rw [finiteLawEntropy_unit hz]; simpa using h1)
    (integrable_unit (u := fun x ↦ negMulLog (g x)) |>.2 hh)
  simp only [truncatedEntropy_unit hz, Fintype.card_unit, Nat.cast_one, one_mul] at h2
  rwa [diffEntropy, integral_unit fun x ↦ negMulLog (g x)] at h2

theorem IsDensityOf.diffEntropy_le_truncatedEntropy₁ (hh : Integrable fun x ↦ negMulLog (g x))
    {ε : ℝ} (hε : 0 < ε) : diffEntropy g ≤ truncatedEntropy₁ ε z P + log ε := by
  have h2 := (h.unit hz).diffEntropy_le_truncatedEntropy (by fun_prop)
    (by rw [finiteLawEntropy_unit hz]; simpa using h1)
    (integrable_unit (u := fun x ↦ negMulLog (g x)) |>.2 hh) hε
  simp only [truncatedEntropy_unit hz, Fintype.card_unit, Nat.cast_one, one_mul] at h2
  rwa [diffEntropy, integral_unit fun x ↦ negMulLog (g x)] at h2

end One

/-- The components of a random vector with a density have densities. -/
theorem IsDensityOf.exists_marginal {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {e : Ω → ι → ℝ} {f : (ι → ℝ) → ℝ} (h : IsDensityOf f e P volume) (he : Measurable e) (i : ι) :
    ∃ g : ℝ → ℝ, IsDensityOf g (fun ω ↦ e ω i) P volume := by
  have hm : Measurable fun ω ↦ e ω i := (measurable_pi_apply i).comp he
  have hac : P.map (fun ω ↦ e ω i) ≪ volume := by
    rw [show (fun ω ↦ e ω i) = Function.eval i ∘ e from rfl,
      ← Measure.map_map (measurable_pi_apply i) he]
    exact (h.absolutelyContinuous.map (measurable_pi_apply i)).trans
      (Measure.quasiMeasurePreserving_eval (fun _ ↦ volume) i).absolutelyContinuous
  have hp : IsProbabilityMeasure (P.map fun ω ↦ e ω i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨fun x ↦ ((P.map fun ω ↦ e ω i).rnDeriv volume x).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable, ?_⟩
  rw [withDensity_congr_ae (g := (P.map fun ω ↦ e ω i).rnDeriv volume),
    Measure.withDensity_rnDeriv_eq _ _ hac]
  filter_upwards [Measure.rnDeriv_lt_top (P.map fun ω ↦ e ω i) volume] with x hx
  exact ENNReal.ofReal_toReal hx.ne

end InformationTheory
