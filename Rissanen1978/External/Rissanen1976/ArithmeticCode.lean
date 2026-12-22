module

public import InformationTheory.Coding.ShannonCode
public import Rissanen1978.Basic.Coding.BinaryWord
public import Mathlib.InformationTheory.Coding.KraftMcMillan

/-! # Arithmetic coding

J. Rissanen, Generalized Kraft inequality and arithmetic coding, IBM J. Res. Develop. 20 (1976)
198-203, is cited by the paper for two facts: decoding is possible only if the lengths satisfy
`∑ᵢ 2 ^ (-lᵢ) ≤ 1`, and symbols can be given lengths `lᵢ` that are not integers, by a code of the
string that is a sum of suitably shifted terms, one for each symbol, which overlap.

The first is the Kraft-McMillan inequality, which Mathlib has. This file proves the second. Let
`Qᵢ = ∑_{j < i} 2 ^ (-lⱼ)`. The string `x₁ … x_N` is given the number
`C(x) = ∑ₜ 2 ^ (-(l_{x₁} + ⋯ + l_{x_{t-1}})) Q_{xₜ}`, in which the term of the symbol `xₜ` is the
number `Q_{xₜ}` shifted by the length of the string before it. By the inequality, the intervals
`[C(x), C(x) + 2 ^ (-l(x)))` with `l(x) = l_{x₁} + ⋯ + l_{x_N}` of different strings are disjoint
subintervals of `[0, 1)`, and the codeword of `x` is the first `⌈l(x)⌉ + 1` binary digits of a
number of its interval. This argument is that of the Shannon-Fano-Elias code (T. M. Cover and J. A.
Thomas, Elements of Information Theory, Section 5.9) applied to the intervals of the arithmetic
code. -/

@[expose] public section

namespace Rissanen1978.External.Rissanen1976

open Real Finset InformationTheory

variable {n : ℕ}

/-- The length `l(x) = l_{x₁} + ⋯ + l_{x_N}` allotted to the string `x`. -/
def stringLength (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) : ℝ :=
  ∑ t, l (x t)

/-- The number `C(x)`: the sum over `t` of the numbers `Q_{xₜ}`, each shifted by the length
`l_{x₁} + ⋯ + l_{x_{t-1}}` of the string before it. -/
noncomputable def arithmeticValue (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) : ℝ :=
  ∑ t, 2 ^ (-∑ s with s < t, l (x s)) * cumProb (fun i ↦ (2 : ℝ) ^ (-l i)) (x t)

/-- The number of binary digits of the codeword of `x`. -/
noncomputable def arithmeticDigits (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) : ℕ :=
  ⌈stringLength l x⌉₊ + 1

/-- The arithmetic code of the string `x`: the first `⌈l(x)⌉ + 1` binary digits of the least
multiple of `2 ^ (-⌈l(x)⌉ - 1)` that is at least `C(x)`. -/
noncomputable def arithmeticCode (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) : List Bool :=
  binaryWord (arithmeticDigits l x) ⌈arithmeticValue l x * 2 ^ arithmeticDigits l x⌉₊

theorem stringLength_cons (l : Fin n → ℝ) {N : ℕ} (i : Fin n) (x : Fin N → Fin n) :
    stringLength l (Fin.cons i x : Fin (N + 1) → Fin n) = l i + stringLength l x := by
  simp [stringLength, Fin.sum_univ_succ]

theorem arithmeticValue_cons (l : Fin n → ℝ) {N : ℕ} (i : Fin n) (x : Fin N → Fin n) :
    arithmeticValue l (Fin.cons i x : Fin (N + 1) → Fin n) =
      cumProb (fun i ↦ (2 : ℝ) ^ (-l i)) i + 2 ^ (-l i) * arithmeticValue l x := by
  have h : ∀ t : Fin N, ∑ s with s < t.succ, l ((Fin.cons i x : Fin (N + 1) → Fin n) s) =
      l i + ∑ s with s < t, l (x s) := fun t ↦ by
    rw [sum_filter, Fin.sum_univ_succ, sum_filter]
    simp
  rw [arithmeticValue, Fin.sum_univ_succ, arithmeticValue, mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, h, Fin.not_lt_zero, filter_false, sum_empty, neg_zero,
    rpow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [neg_add, rpow_add two_pos, mul_assoc]

theorem cumProb_add_le_sum {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    cumProb p i + p i ≤ ∑ j, p j := by
  rw [cumProb, add_comm, ← sum_insert (by simp)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ hp j

theorem cumProb_add_le_cumProb {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) {i j : Fin n} (hij : i < j) :
    cumProb p i + p i ≤ cumProb p j := by
  rw [cumProb, add_comm, ← sum_insert (by simp), cumProb]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun j _ _ ↦ hp j
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hk
  · exact hij
  · exact hk.trans hij

theorem cumProb_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) : 0 ≤ cumProb p i :=
  sum_nonneg fun j _ ↦ hp j

theorem arithmeticValue_nonneg (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) :
    0 ≤ arithmeticValue l x :=
  sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (cumProb_nonneg (fun i ↦ by positivity) _)

section

variable {l : Fin n → ℝ} (hl : ∑ i, (2 : ℝ) ^ (-l i) ≤ 1)
include hl

theorem length_nonneg (i : Fin n) : 0 ≤ l i := by
  have h1 : (2 : ℝ) ^ (-l i) ≤ 1 :=
    (single_le_sum (f := fun i ↦ (2 : ℝ) ^ (-l i)) (fun j _ ↦ by positivity) (mem_univ i)).trans hl
  by_contra h
  exact absurd h1 (not_le.2 (one_lt_rpow one_lt_two (by linarith)))

theorem stringLength_nonneg {N : ℕ} (x : Fin N → Fin n) : 0 ≤ stringLength l x :=
  sum_nonneg fun t _ ↦ length_nonneg hl (x t)

/-- The interval of a string lies in `[0, 1]`. -/
theorem arithmeticValue_add_le_one {N : ℕ} (x : Fin N → Fin n) :
    arithmeticValue l x + 2 ^ (-stringLength l x) ≤ 1 := by
  induction N with
  | zero => simp [arithmeticValue, stringLength]
  | succ N ih =>
    obtain ⟨i, w, rfl⟩ : ∃ i w, x = (Fin.cons i w : Fin (N + 1) → Fin n) :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [arithmeticValue_cons, stringLength_cons, neg_add, rpow_add two_pos]
    have h1 := cumProb_add_le_sum (p := fun i ↦ (2 : ℝ) ^ (-l i)) (fun i ↦ by positivity) i
    have h2 := mul_le_mul_of_nonneg_left (ih w) (rpow_nonneg zero_le_two (-l i))
    simp only at h1
    linarith

/-- The intervals of two different strings of the same length are disjoint. -/
theorem arithmeticValue_disjoint {N : ℕ} {x y : Fin N → Fin n} (hxy : x ≠ y) :
    arithmeticValue l x + 2 ^ (-stringLength l x) ≤ arithmeticValue l y ∨
      arithmeticValue l y + 2 ^ (-stringLength l y) ≤ arithmeticValue l x := by
  induction N with
  | zero => exact absurd (Subsingleton.elim x y) hxy
  | succ N ih =>
    obtain ⟨i, w, rfl⟩ : ∃ i w, x = (Fin.cons i w : Fin (N + 1) → Fin n) :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    obtain ⟨j, v, rfl⟩ : ∃ i w, y = (Fin.cons i w : Fin (N + 1) → Fin n) :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    simp only [arithmeticValue_cons, stringLength_cons, neg_add, rpow_add two_pos]
    have key : ∀ {i j : Fin n} (w v : Fin N → Fin n), i < j →
        cumProb (fun i ↦ (2 : ℝ) ^ (-l i)) i + 2 ^ (-l i) * arithmeticValue l w +
          2 ^ (-l i) * 2 ^ (-stringLength l w) ≤
        cumProb (fun i ↦ (2 : ℝ) ^ (-l i)) j + 2 ^ (-l j) * arithmeticValue l v := by
      intro i j w v hij
      have h1 := cumProb_add_le_cumProb (p := fun i ↦ (2 : ℝ) ^ (-l i)) (fun i ↦ by positivity) hij
      have h2 := mul_le_mul_of_nonneg_left (arithmeticValue_add_le_one hl w)
        (rpow_nonneg zero_le_two (-l i))
      have h3 := mul_nonneg (rpow_nonneg zero_le_two (-l j)) (arithmeticValue_nonneg l v)
      linarith
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl (key w v hij)
    · have hwv : w ≠ v := fun h ↦ hxy (by rw [h])
      have hpos : (0 : ℝ) < 2 ^ (-l i) := by positivity
      rcases ih hwv with h | h
      · left; nlinarith
      · right; nlinarith
    · exact Or.inr (key v w hij)

omit hl in
/-- The dyadic interval of the codeword lies in the interval of the string. -/
theorem arithmeticCode_interval (l : Fin n → ℝ) {N : ℕ} (x : Fin N → Fin n) :
    arithmeticValue l x ≤ (⌈arithmeticValue l x * 2 ^ arithmeticDigits l x⌉₊ : ℝ) /
        2 ^ arithmeticDigits l x ∧
      ((⌈arithmeticValue l x * 2 ^ arithmeticDigits l x⌉₊ : ℝ) + 1) / 2 ^ arithmeticDigits l x <
        arithmeticValue l x + 2 ^ (-stringLength l x) := by
  set k := arithmeticDigits l x with hk
  set V := arithmeticValue l x with hV
  have hV0 : 0 ≤ V := arithmeticValue_nonneg l x
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨by rw [le_div_iff₀ h2]; exact Nat.le_ceil _, ?_⟩
  have h3 := Nat.ceil_lt_add_one (a := V * 2 ^ k) (by positivity)
  have h4 : 2 / (2 : ℝ) ^ k ≤ 2 ^ (-stringLength l x) := by
    have h5 : stringLength l x ≤ (⌈stringLength l x⌉₊ : ℝ) := Nat.le_ceil _
    have h6 : 2 / (2 : ℝ) ^ k = 2 ^ (-(⌈stringLength l x⌉₊ : ℝ)) := by
      rw [hk, arithmeticDigits, pow_succ, rpow_neg two_pos.le, rpow_natCast]
      field_simp
    rw [h6]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc ((⌈V * 2 ^ k⌉₊ : ℝ) + 1) / 2 ^ k < (V * 2 ^ k + 1 + 1) / 2 ^ k := by gcongr
    _ = V + 2 / 2 ^ k := by field_simp; ring
    _ ≤ _ := by linarith

theorem arithmeticCode_lt {N : ℕ} (x : Fin N → Fin n) :
    ⌈arithmeticValue l x * 2 ^ arithmeticDigits l x⌉₊ < 2 ^ arithmeticDigits l x := by
  have h1 := (arithmeticCode_interval l x).2.trans_le (arithmeticValue_add_le_one hl x)
  rw [div_lt_one (by positivity)] at h1
  have h2 : ((⌈arithmeticValue l x * 2 ^ arithmeticDigits l x⌉₊ + 1 : ℕ) : ℝ) <
      ((2 ^ arithmeticDigits l x : ℕ) : ℝ) := by push_cast; exact h1
  have h3 := Nat.cast_lt.1 h2
  lia

/-- **Arithmetic coding.** For lengths `lᵢ`, not necessarily integers, with `∑ᵢ 2 ^ (-lᵢ) ≤ 1`, the
arithmetic code of the strings of `N` symbols is one-to-one and prefix-free, and the codeword of `x`
has at least `l(x) = l_{x₁} + ⋯ + l_{x_N}` and fewer than `l(x) + 2` binary digits. -/
theorem arithmeticCode_spec (N : ℕ) :
    Function.Injective (arithmeticCode l : (Fin N → Fin n) → List Bool) ∧
      IsPrefixFree (Set.range (arithmeticCode l : (Fin N → Fin n) → List Bool)) ∧
      ∀ x : Fin N → Fin n, stringLength l x ≤ (arithmeticCode l x).length ∧
        ((arithmeticCode l x).length : ℝ) < stringLength l x + 2 := by
  have key : ∀ x y : Fin N → Fin n, arithmeticCode l x <+: arithmeticCode l y → x = y := by
    intro x y h
    by_contra hxy
    have h1 := interval_of_binaryWord_isPrefix (arithmeticCode_lt hl x) (arithmeticCode_lt hl y) h
    have hx := arithmeticCode_interval l x
    have hy := arithmeticCode_interval l y
    have hlt : (⌈arithmeticValue l y * 2 ^ arithmeticDigits l y⌉₊ : ℝ) / 2 ^ arithmeticDigits l y <
        ((⌈arithmeticValue l y * 2 ^ arithmeticDigits l y⌉₊ : ℝ) + 1) /
          2 ^ arithmeticDigits l y := by gcongr; linarith
    rcases arithmeticValue_disjoint hl hxy with h2 | h2 <;> linarith
  refine ⟨fun x y h ↦ key x y (h ▸ List.prefix_rfl), ?_, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [key x y h]
  · rw [arithmeticCode, length_binaryWord, arithmeticDigits]
    push_cast
    exact ⟨by linarith [Nat.le_ceil (stringLength l x)],
      by linarith [Nat.ceil_lt_add_one (stringLength_nonneg hl x)]⟩

end

/-- **Kraft's inequality for decodable codes** (McMillan): if every string of symbols can be decoded
from the concatenation of the codewords of its symbols, then `∑ᵢ 2 ^ (-lᵢ) ≤ 1` for the lengths `lᵢ`
of the codewords. -/
theorem kraft_of_decodable (c : Fin n → List Bool) (hc : Function.Injective c)
    (hdec : IsUniquelyDecodable (Set.range c)) :
    ∑ i, (2 : ℝ) ^ (-((c i).length : ℝ)) ≤ 1 := by
  classical
  have h1 := IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one (S := univ.image c)
    (by simpa using hdec)
  rw [sum_image fun i _ j _ h ↦ hc h] at h1
  refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) h1
  rw [rpow_neg two_pos.le, rpow_natCast]
  simp

end Rissanen1978.External.Rissanen1976
