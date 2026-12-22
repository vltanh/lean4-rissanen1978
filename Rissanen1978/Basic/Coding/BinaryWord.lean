module

public import Mathlib

/-! # Binary words of a given length

`binaryWord k m` is the word of the `k` binary digits of `m < 2 ^ k`, the most significant first. -/

@[expose] public section

namespace InformationTheory

/-- The `k` low binary digits of `m`, the most significant first. -/
def binaryWord (k m : ℕ) : List Bool :=
  List.ofFn fun j : Fin k ↦ m.testBit (k - 1 - j)

@[simp] theorem length_binaryWord (k m : ℕ) : (binaryWord k m).length = k := by
  simp [binaryWord]

/-- A word of `k` digits that is a prefix of a word of `k'` digits is given by the quotient of the
number of the second word by `2 ^ (k' - k)`. -/
theorem eq_div_of_binaryWord_isPrefix {k k' m m' : ℕ} (hm : m < 2 ^ k) (hm' : m' < 2 ^ k')
    (h : binaryWord k m <+: binaryWord k' m') : k ≤ k' ∧ m = m' / 2 ^ (k' - k) := by
  have hk : k ≤ k' := by simpa using h.length_le
  refine ⟨hk, Nat.eq_of_testBit_eq fun j ↦ ?_⟩
  rw [Nat.testBit_div_two_pow]
  by_cases hj : j < k
  · have hk1 : k - 1 - j < (binaryWord k m).length := by rw [length_binaryWord]; lia
    have hg := h.getElem hk1
    simp only [binaryWord, List.getElem_ofFn] at hg
    convert hg using 2 <;> lia
  · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hj))),
      Nat.testBit_lt_two_pow (hm'.trans_le (Nat.pow_le_pow_right two_pos (by lia)))]

/-- The dyadic interval of a word contains the intervals of the words of which it is a prefix. -/
theorem interval_of_binaryWord_isPrefix {k k' m m' : ℕ} (hm : m < 2 ^ k) (hm' : m' < 2 ^ k')
    (h : binaryWord k m <+: binaryWord k' m') :
    (m : ℝ) / 2 ^ k ≤ m' / 2 ^ k' ∧ ((m' : ℝ) + 1) / 2 ^ k' ≤ (m + 1) / 2 ^ k := by
  obtain ⟨hk, rfl⟩ := eq_div_of_binaryWord_isPrefix hm hm' h
  have h2 : (2 : ℝ) ^ k' = 2 ^ k * 2 ^ (k' - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  set d := 2 ^ (k' - k) with hd
  have hd0 : 0 < d := by positivity
  have h3 : ((2 : ℝ) ^ (k' - k)) = (d : ℝ) := by rw [hd]; push_cast; rfl
  have hdm := Nat.div_add_mod m' d
  have hmod := Nat.mod_lt m' hd0
  have h4 : ((m' / d : ℕ) : ℝ) * d ≤ m' := by exact_mod_cast Nat.div_mul_le_self m' d
  have h5 : (m' : ℝ) + 1 ≤ (((m' / d : ℕ) : ℝ) + 1) * d := by
    have : m' + 1 ≤ (m' / d + 1) * d := by nlinarith
    exact_mod_cast this
  have hd1 : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [h2, h3]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) k]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) k]

end InformationTheory
