module

public import Rissanen1978.Section2.Gibbs

/-! # A distribution of infinite entropy

The equality clause of Theorem 1 fails for countably many numbers when the entropy is infinite: both
sides of (2.1) are then `+∞`, whatever `q` is. The example has `2 ^ 2 ^ k` atoms of mass
`2 ^ (-(2 ^ k + k + 1))` for each `k`. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology
open scoped ENNReal

/-- The masses of the example, on pairs of a level `k` and one of its `2 ^ 2 ^ k` atoms. -/
private noncomputable def heavyMass (i : Σ k : ℕ, Fin (2 ^ 2 ^ k)) : ℝ :=
  1 / 2 ^ (2 ^ i.1 + i.1 + 1)

private theorem heavyMass_pos (i : Σ k : ℕ, Fin (2 ^ 2 ^ k)) : 0 < heavyMass i := by
  rw [heavyMass]; positivity

private theorem hasSum_heavyMass : HasSum heavyMass 1 := by
  have h1 : ∀ k : ℕ, HasSum (fun j : Fin (2 ^ 2 ^ k) ↦ heavyMass ⟨k, j⟩) (1 / 2 / 2 ^ k) :=
      fun k ↦ by
    have h2 := hasSum_fintype fun j : Fin (2 ^ 2 ^ k) ↦ heavyMass ⟨k, j⟩
    convert h2 using 1
    simp only [heavyMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [pow_add, pow_add]
    field_simp
  have h2 : Summable heavyMass := by
    refine (summable_sigma_of_nonneg fun i ↦ (heavyMass_pos i).le).2
      ⟨fun k ↦ (h1 k).summable, ?_⟩
    simp_rw [fun k ↦ (h1 k).tsum_eq]
    exact (hasSum_geometric_two' 1).summable
  have h3 := h2.hasSum.sigma h1
  exact h2.hasSum_iff.2 (h3.unique (hasSum_geometric_two' 1))

private theorem tsum_heavyMass_entropy :
    ∑' i, -((heavyMass i : EReal) * elog (heavyMass i)) = ⊤ := by
  have h1 : ∀ i, -((heavyMass i : EReal) * elog (heavyMass i)) =
      ((ENNReal.ofReal (heavyMass i * ((2 ^ i.1 + i.1 + 1) * log 2)) : ℝ≥0∞) : EReal) := fun i ↦ by
    have h2 : log (heavyMass i) = -((2 ^ i.1 + i.1 + 1) * log 2) := by
      rw [heavyMass, one_div, log_inv, log_pow]
      push_cast
      ring
    have h3 : 0 ≤ heavyMass i * ((2 ^ i.1 + i.1 + 1) * log 2) :=
      mul_nonneg (heavyMass_pos i).le (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
    rw [elog_of_pos (heavyMass_pos i), h2, EReal.coe_ennreal_ofReal, max_eq_left h3]
    norm_cast
    ring
  simp_rw [h1]
  rw [(EReal.hasSum_coe_ennreal _).tsum_eq, EReal.coe_ennreal_eq_top_iff, tsum_sigma']
  refine top_unique ?_
  have h2 : ∑' _ : ℕ, ENNReal.ofReal (log 2 / 2) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by
      have : 0 < log 2 := log_pos (by norm_num)
      simpa using this)
  rw [← h2]
  refine tsum_le_tsum fun k ↦ ?_
  rw [tsum_fintype]
  simp only [heavyMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  push_cast
  rw [pow_add, pow_add]
  have h4 : (2 : ℝ) ^ 2 ^ k * (1 / (2 ^ 2 ^ k * 2 ^ k * 2 ^ 1) * ((2 ^ k + k + 1) * log 2)) =
      (2 ^ k + k + 1) / 2 ^ k * (log 2 / 2) := by field_simp
  rw [h4]
  refine le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).2 ?_)
  have : (0 : ℝ) ≤ k := by positivity
  linarith

/-- The condition of `theorem1_countable` that the entropy is finite is necessary: there are two
different probability distributions `p` and `q` on the natural numbers for which the two sides of
(2.1) are equal, both being `+∞`. -/
theorem theorem1_countable_counterexample :
    ∃ p q : ℕ → ℝ, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ HasSum p 1 ∧ HasSum q 1 ∧
      ∑' i, -((p i : EReal) * elog (p i)) = ∑' i, -((p i : EReal) * elog (q i)) ∧ p ≠ q := by
  have : Infinite (Σ k : ℕ, Fin (2 ^ 2 ^ k)) :=
    Infinite.of_injective (fun k ↦ ⟨k, ⟨0, by positivity⟩⟩) fun a b h ↦ congrArg Sigma.fst h
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Σ k : ℕ, Fin (2 ^ 2 ^ k)) :=
    ⟨(nonempty_denumerable _).some.eqv.symm⟩
  set a : ℕ := e.symm ⟨0, 0⟩ with ha
  set b : ℕ := e.symm ⟨1, 0⟩ with hb
  set p : ℕ → ℝ := heavyMass ∘ e with hp
  set q : ℕ → ℝ := p ∘ Equiv.swap a b with hq
  have hp0 : ∀ i, 0 < p i := fun i ↦ heavyMass_pos _
  have hps : HasSum p 1 := e.hasSum_iff.2 hasSum_heavyMass
  have hqs : HasSum q 1 := (Equiv.swap a b).hasSum_iff.2 hps
  have htop : ∑' i, -((p i : EReal) * elog (p i)) = ⊤ := by
    rw [← tsum_heavyMass_entropy]
    exact e.tsum_eq fun i ↦ -((heavyMass i : EReal) * elog (heavyMass i))
  have hq0 : ∀ i, 0 < q i := fun i ↦ hp0 _
  have h1 := (theorem1_countable (p := p) (q := q) (fun i ↦ (hp0 i).le) (fun i ↦ (hq0 i).le)
    hps.summable hqs.summable (hps.tsum_eq.trans hqs.tsum_eq.symm)).2.1
  rw [htop, top_le_iff] at h1
  refine ⟨p, q, hp0, hq0, hps, hqs, by rw [htop, h1], fun h ↦ ?_⟩
  have h2 := congrFun h a
  simp only [hq, Function.comp_apply, Equiv.swap_apply_left, hp, ha, hb, Equiv.apply_symm_apply,
    heavyMass] at h2
  norm_num at h2

end Rissanen1978
