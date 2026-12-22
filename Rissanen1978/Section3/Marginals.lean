module

public import Rissanen1978.Section3.Independence

/-! # The description of a joint distribution by its marginals

A joint distribution determines its marginal distributions. Conversely the marginal distributions
determine the joint one only with independence, and then the joint distribution is the product. For
the lengths of descriptions this means that a description of a joint distribution is also one of its
marginal distributions, and conversely for independent variables. -/

@[expose] public section

open MeasureTheory

namespace Rissanen1978

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The marginal distributions of a joint distribution. -/
noncomputable def marginals (μ : Measure (∀ i, X i)) (i : ι) : Measure (X i) :=
  μ.map fun x ↦ x i

theorem marginals_pi (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)] :
    marginals (Measure.pi ν) = ν :=
  funext fun i ↦ (measurePreserving_eval ν i).map_eq

instance (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] (i : ι) :
    IsProbabilityMeasure (marginals μ i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance

/-- **Joint and marginal distributions** (`rem:marginals`). A joint distribution that is the only
one with its marginal distributions is their product: the variables are independent. Among the joint
distributions of independent variables, the marginal ones determine the joint one. -/
theorem marginals_determine_joint (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] :
    ((∀ ν : Measure (∀ i, X i), IsProbabilityMeasure ν → marginals ν = marginals μ → ν = μ) →
      μ = Measure.pi (marginals μ)) ∧
      ∀ ν : Measure (∀ i, X i), μ = Measure.pi (marginals μ) → ν = Measure.pi (marginals ν) →
        marginals μ = marginals ν → μ = ν := by
  refine ⟨fun h ↦ ?_, fun ν hμ hν h ↦ by rw [hμ, hν, h]⟩
  exact (h _ inferInstance (marginals_pi _)).symm

/-- The length of the shortest description of `a` by a binary word that the decoder `D` turns into
`a`, and `⊤` if there is none. -/
noncomputable def descriptionLength {A : Type*} (D : List Bool → Option A) (a : A) : ℕ∞ :=
  ⨅ (w : List Bool) (_ : D w = some a), (w.length : ℕ∞)

theorem descriptionLength_map_le {A B : Type*} (D : List Bool → Option A) (F : A → B) (a : A) :
    descriptionLength (fun w ↦ (D w).map F) (F a) ≤ descriptionLength D a :=
  le_iInf₂ fun w hw ↦ iInf₂_le w (by simp only [hw, Option.map_some])

/-- **The description lengths of joint and marginal distributions** (`rem:marginals-length`). Every
way `D` of describing joint distributions gives a way of describing the marginal distributions, with
which the description of the marginal distributions is not longer than that of the joint one. With
independence the converse holds too: every way of describing the marginal distributions gives one of
describing the joint distribution with a description that is not longer. -/
theorem descriptionLength_marginals (μ : Measure (∀ i, X i)) :
    (∀ D : List Bool → Option (Measure (∀ i, X i)),
      descriptionLength (fun w ↦ (D w).map marginals) (marginals μ) ≤ descriptionLength D μ) ∧
      (μ = Measure.pi (marginals μ) → ∀ D : List Bool → Option (∀ i, Measure (X i)),
        descriptionLength (fun w ↦ (D w).map Measure.pi) μ ≤
          descriptionLength D (marginals μ)) := by
  refine ⟨fun D ↦ descriptionLength_map_le D _ μ, fun h D ↦ ?_⟩
  conv_lhs => rw [h]
  exact descriptionLength_map_le D _ (marginals μ)

end Rissanen1978
