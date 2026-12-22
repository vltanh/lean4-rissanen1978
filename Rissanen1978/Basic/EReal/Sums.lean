module

public import Mathlib

/-! # Sums of extended real numbers bounded below

A family `f` of extended real numbers with a summable real lower bound `g` has a sum in `(-∞, ∞]`:
the sum of `g` plus the sum of the nonnegative differences. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace EReal

variable {ι : Type*}

theorem hasSum_coe_ennreal (h : ι → ℝ≥0∞) :
    HasSum (fun i ↦ (h i : EReal)) ((∑' i, h i : ℝ≥0∞) : EReal) := by
  have h1 : HasSum h (∑' i, h i) := CompleteLattice.summable.hasSum
  have h2 := h1.map (⟨⟨((↑) : ℝ≥0∞ → EReal), coe_ennreal_zero⟩, coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal)
    continuous_coe_ennreal_ereal
  exact h2

theorem hasSum_coe {g : ι → ℝ} {a : ℝ} (hg : HasSum g a) :
    HasSum (fun i ↦ (g i : EReal)) (a : EReal) := by
  have h2 := hg.map (⟨⟨((↑) : ℝ → EReal), coe_zero⟩, coe_add⟩ :
      ℝ →+ EReal) continuous_coe_real_ereal
  exact h2

/-- The sum of a family of the form `g + h` with `g` real and summable and `h ≥ 0`. -/
theorem hasSum_coe_add_coe_ennreal {g : ι → ℝ} {a : ℝ} (hg : HasSum g a) (h : ι → ℝ≥0∞) :
    HasSum (fun i ↦ (g i : EReal) + h i) (a + (∑' i, h i : ℝ≥0∞)) := by
  have h1 := hasSum_coe hg
  have h2 := hasSum_coe_ennreal h
  have h3 : Tendsto (fun z : EReal × EReal ↦ z.1 + z.2)
      (𝓝 ((a : EReal), ((∑' i, h i : ℝ≥0∞) : EReal)))
      (𝓝 ((a : EReal) + (∑' i, h i : ℝ≥0∞))) :=
    continuousAt_add (Or.inl (coe_ne_top a)) (Or.inl (coe_ne_bot a))
  have h4 := h3.comp (h1.prodMk_nhds h2)
  refine h4.congr fun s ↦ ?_
  simp [Finset.sum_add_distrib]

/-- The nonnegative difference `f - g` for a real lower bound `g` of `f`. -/
theorem exists_eq_coe_add {f : EReal} {g : ℝ} (h : (g : EReal) ≤ f) :
    ∃ d : ℝ≥0∞, f = g + d := by
  refine ⟨(f - g).toENNReal, ?_⟩
  have h0 : 0 ≤ f - g := by
    rw [sub_nonneg (Or.inr (coe_ne_top g)) (Or.inr (coe_ne_bot g))]
    exact h
  rw [coe_toENNReal h0]
  induction f with
  | bot => simp at h
  | top => simp
  | coe f => norm_cast; ring

end EReal
