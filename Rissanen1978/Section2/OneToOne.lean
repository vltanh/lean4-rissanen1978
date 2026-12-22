module

public import Mathlib

/-! # One-to-one codes of a finite set

The size inequality behind the paper's second interpretation of (2.1). A set `A` of `S` strings is
coded by assigning to its members different binary numbers; the codeword of a string is its number,
written in binary, of `Nat.size` digits (`0` counts as having no digit, which only makes the lower
bounds stronger). Then some codeword has at least `log₂ S` bits, at least half of the codewords have
at least `log₂ S - 1` bits, all but a quarter at least `log₂ S - 2` bits, and so on, and the mean is
at least `log₂ S - 2`.

If the codewords are arbitrary words of binary digits, in which leading zeros count, one bit less
can be enough: the three words `∅`, `0`, `1` have at most one bit and `log₂ 3 > 1`. The bounds hold
with one bit less (`oneToOne_words`). -/

@[expose] public section

namespace Rissanen1978

open Real Finset

variable {α : Type*}

/-- Fewer than `r` binary digits are enough for at most `2 ^ r` numbers. -/
theorem card_size_lt_le (A : Finset α) {c : α → ℕ} (hc : Set.InjOn c A) (r : ℝ) :
    (#{x ∈ A | (Nat.size (c x) : ℝ) < r} : ℝ) ≤ 2 ^ r := by
  rcases le_or_gt r 0 with hr | hr
  · have : {x ∈ A | (Nat.size (c x) : ℝ) < r} = ∅ :=
      filter_eq_empty_iff.2 fun x _ ↦ not_lt.2 (hr.trans (Nat.cast_nonneg _))
    rw [this]
    simp only [card_empty, Nat.cast_zero]
    positivity
  · set L := ⌈r⌉₊ - 1 with hL
    have hL1 : L < ⌈r⌉₊ := Nat.sub_lt (Nat.ceil_pos.2 hr) one_pos
    have hL2 : (L : ℝ) < r := Nat.lt_ceil.1 hL1
    have h1 : #{x ∈ A | (Nat.size (c x) : ℝ) < r} ≤ #(range (2 ^ L)) := by
      refine card_le_card_of_injOn c (fun x hx ↦ ?_) (hc.mono fun x hx ↦ (mem_filter.1 hx).1)
      have h2 := Nat.lt_ceil.2 (mem_filter.1 hx).2
      exact mem_coe.2 (mem_range.2 (Nat.size_le.1 (by lia)))
    rw [card_range] at h1
    calc (#{x ∈ A | (Nat.size (c x) : ℝ) < r} : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 ^ (L : ℝ) := by rw [rpow_natCast]; push_cast; rfl
      _ ≤ 2 ^ r := rpow_le_rpow_of_exponent_le one_le_two hL2.le

theorem two_rpow_logb_card_sub {A : Finset α} (hA : A.Nonempty) (j : ℕ) :
    (2 : ℝ) ^ (logb 2 #A - j) = #A / 2 ^ j := by
  have : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  rw [rpow_sub two_pos, rpow_logb two_pos (by norm_num) this, rpow_natCast]

/-- **Lengths of a one-to-one code** (`rem:one-to-one`). Let the `S` members of `A` be assigned
different binary numbers. Then at least one of them has `log₂ S` bits or more; for each `j`, at
least the fraction `1 - 2 ^ (-j)` of them (half of them for `j = 1`) have `log₂ S - j` bits or more;
and the average number of bits is at least `log₂ S - 2`. -/
theorem oneToOne_numbers {A : Finset α} (hA : A.Nonempty) {c : α → ℕ} (hc : Set.InjOn c A) :
    (∃ x ∈ A, logb 2 #A ≤ Nat.size (c x)) ∧
      (∀ j : ℕ, (1 - 1 / 2 ^ j) * (#A : ℝ) ≤ #{x ∈ A | logb 2 #A - j ≤ Nat.size (c x)}) ∧
      logb 2 #A - 2 ≤ (∑ x ∈ A, (Nat.size (c x) : ℝ)) / #A := by
  have hS : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hS1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have hsplit : ∀ j : ℕ, (#A : ℝ) = #{x ∈ A | logb 2 #A - j ≤ Nat.size (c x)} +
      #{x ∈ A | (Nat.size (c x) : ℝ) < logb 2 #A - j} := fun j ↦ by
    have := card_filter_add_card_filter_not (s := A)
      (fun x ↦ logb 2 #A - j ≤ Nat.size (c x))
    simp only [not_le] at this
    exact_mod_cast this.symm
  refine ⟨?_, fun j ↦ ?_, ?_⟩
  · by_contra h
    push Not at h
    have hlog : 0 < logb 2 #A := by
      obtain ⟨x, hx⟩ := hA
      exact (Nat.cast_nonneg _).trans_lt (h x hx)
    set L := ⌈logb 2 #A⌉₊ - 1 with hL
    have hL1 : L < ⌈logb 2 #A⌉₊ := Nat.sub_lt (Nat.ceil_pos.2 hlog) one_pos
    have hL2 : (L : ℝ) < logb 2 #A := Nat.lt_ceil.1 hL1
    have h1 : #A ≤ #(range (2 ^ L)) := by
      refine card_le_card_of_injOn c (fun x hx ↦ ?_) hc
      have h2 := Nat.lt_ceil.2 (h x hx)
      exact mem_coe.2 (mem_range.2 (Nat.size_le.1 (by lia)))
    rw [card_range] at h1
    have h2 : (2 : ℝ) ^ (L : ℝ) < #A := (lt_logb_iff_rpow_lt one_lt_two hS).1 hL2
    rw [rpow_natCast] at h2
    exact absurd h2 (not_lt.2 (by exact_mod_cast h1))
  · have h1 := card_size_lt_le A hc (logb 2 #A - j)
    rw [two_rpow_logb_card_sub hA] at h1
    have h2 := hsplit j
    have h3 : (1 - 1 / 2 ^ j) * (#A : ℝ) = #A - #A / 2 ^ j := by ring
    rw [h3]
    linarith
  · set J := ⌈logb 2 #A⌉₊ with hJ
    -- the deficiency `log₂ S - size` is at most the number of `j` that it exceeds
    have h1 : ∀ x ∈ A, logb 2 #A - Nat.size (c x) ≤
        ∑ j ∈ range J, if (Nat.size (c x) : ℝ) < logb 2 #A - j then (1 : ℝ) else 0 := by
      intro x _
      set d := logb 2 #A - Nat.size (c x) with hd
      have h2 : (range ⌈d⌉₊) ⊆ {j ∈ range J | (Nat.size (c x) : ℝ) < logb 2 #A - (j : ℕ)} := by
        intro j hj
        have h3 := Nat.lt_ceil.1 (mem_range.1 hj)
        have h4 : (0 : ℝ) ≤ Nat.size (c x) := Nat.cast_nonneg _
        refine mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 (by linarith)), by linarith⟩
      have h3 := card_le_card h2
      rw [card_range] at h3
      calc d ≤ ⌈d⌉₊ := Nat.le_ceil _
        _ ≤ #{j ∈ range J | (Nat.size (c x) : ℝ) < logb 2 #A - (j : ℕ)} := by exact_mod_cast h3
        _ = _ := by rw [card_filter]; push_cast; rfl
    have h2 := sum_le_sum h1
    rw [sum_comm, sum_sub_distrib, sum_const, nsmul_eq_mul] at h2
    have h3 : ∀ j ∈ range J, ∑ x ∈ A,
        (if (Nat.size (c x) : ℝ) < logb 2 #A - j then (1 : ℝ) else 0) ≤
        #A * (1 / 2) ^ j := fun j _ ↦ by
      have h4 := card_size_lt_le A hc (logb 2 #A - j)
      rw [two_rpow_logb_card_sub hA] at h4
      calc _ = (#{x ∈ A | (Nat.size (c x) : ℝ) < logb 2 #A - j} : ℝ) := by
            rw [card_filter]; push_cast; rfl
        _ ≤ _ := h4.trans_eq (by rw [one_div, inv_pow, div_eq_mul_inv])
    have h4 := h2.trans (sum_le_sum h3)
    rw [← mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hS.le
    rw [le_div_iff₀ hS]
    linarith

/-! ### Words of binary digits -/

/-- The number whose binary expansion is the word `w`, read from its last digit, after a leading
`1`. -/
def wordNumber (w : List Bool) : ℕ :=
  w.foldr (fun b m ↦ Nat.bit b m) 1

theorem wordNumber_ne_zero (w : List Bool) : wordNumber w ≠ 0 := by
  induction w with
  | nil => simp [wordNumber]
  | cons b w ih =>
    have : wordNumber (b :: w) = Nat.bit b (wordNumber w) := rfl
    rw [this, Nat.bit_ne_zero_iff]
    exact fun h ↦ absurd h ih

theorem size_wordNumber (w : List Bool) : Nat.size (wordNumber w) = w.length + 1 := by
  induction w with
  | nil => simp [wordNumber]
  | cons b w ih =>
    have h : wordNumber (b :: w) = Nat.bit b (wordNumber w) := rfl
    rw [h, Nat.size_bit (h ▸ wordNumber_ne_zero _), ih, List.length_cons]

theorem wordNumber_injective : Function.Injective wordNumber := by
  intro v w h
  have hlen : v.length = w.length := by
    have := congrArg Nat.size h
    rw [size_wordNumber, size_wordNumber] at this
    lia
  induction v generalizing w with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons a v ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      have h1 : Nat.bit a (wordNumber v) = Nat.bit b (wordNumber w) := h
      have h2 := congrArg Nat.bodd h1
      have h3 := congrArg Nat.div2 h1
      rw [Nat.bodd_bit, Nat.bodd_bit] at h2
      rw [Nat.div2_bit, Nat.div2_bit] at h3
      rw [h2, ih h3 (by simpa using hlen)]

/-- The bounds of `oneToOne_numbers` for codewords that are arbitrary words of binary digits, with
one bit less. -/
theorem oneToOne_words {A : Finset α} (hA : A.Nonempty) {c : α → List Bool} (hc : Set.InjOn c A) :
    (∃ x ∈ A, logb 2 #A - 1 ≤ (c x).length) ∧
      (∀ j : ℕ, (1 - 1 / 2 ^ j) * (#A : ℝ) ≤ #{x ∈ A | logb 2 #A - 1 - j ≤ (c x).length}) ∧
      logb 2 #A - 3 ≤ (∑ x ∈ A, ((c x).length : ℝ)) / #A := by
  have hS : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  obtain ⟨⟨x, hx, h1⟩, h2, h3⟩ := oneToOne_numbers hA (c := wordNumber ∘ c)
    (wordNumber_injective.comp_injOn hc)
  simp only [Function.comp_apply, size_wordNumber, Nat.cast_add, Nat.cast_one] at h1 h2 h3
  refine ⟨⟨x, hx, by linarith⟩, fun j ↦ (h2 j).trans (le_of_eq ?_), ?_⟩
  · congr 2
    ext x
    simp only [mem_filter, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_div, div_self hS.ne'] at h3
    linarith

/-- With words of binary digits, the first bound of `oneToOne_numbers` can fail: the three words of
at most one bit all have fewer than `log₂ 3` bits, and the six nonempty words of at most two bits
all have fewer than `log₂ 6` bits. -/
theorem oneToOne_words_example :
    (∀ w ∈ ({[], [false], [true]} : Finset (List Bool)), (w.length : ℝ) < logb 2 3) ∧
      ∀ w ∈ ({[false], [true], [false, false], [false, true], [true, false], [true, true]} :
        Finset (List Bool)), (w.length : ℝ) < logb 2 6 := by
  have h3 : (1 : ℝ) < logb 2 3 := by
    rw [lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
  have h6 : (2 : ℝ) < logb 2 6 := by
    rw [lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
  constructor <;> intro w hw
  · have : w.length ≤ 1 := by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    exact lt_of_le_of_lt (by exact_mod_cast this) h3
  · have : w.length ≤ 2 := by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact lt_of_le_of_lt (by exact_mod_cast this) h6

/-- **The first 16 integers in binary** (`rem:sixteen`). Of the numbers `0, …, 15`, eight have four
binary digits, four have three, two have two, and the remaining two, `0` and `1`, have at most
one. -/
theorem first_sixteen_integers :
    #{k ∈ range 16 | Nat.size k = 4} = 8 ∧ #{k ∈ range 16 | Nat.size k = 3} = 4 ∧
      #{k ∈ range 16 | Nat.size k = 2} = 2 ∧ #{k ∈ range 16 | Nat.size k ≤ 1} = 2 := by
  decide +kernel

/-! ### The first binary numbers -/

theorem size_le_logb_add_one {k S : ℕ} (hk : k < S) : (Nat.size k : ℝ) ≤ logb 2 S + 1 := by
  have hS : (1 : ℝ) ≤ S := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have := logb_nonneg one_lt_two hS
    simp only [Nat.size_zero, Nat.cast_zero]
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, Nat.size k = s + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.2 h).ne'
    have h1 : 2 ^ s ≤ k := Nat.lt_size.1 (by lia)
    have h2 : ((2 : ℝ) ^ (s : ℝ)) ≤ S := by
      rw [rpow_natCast]
      exact_mod_cast h1.trans hk.le
    have h3 := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 h2
    rw [hs]
    push_cast
    linarith

theorem logb_le_size (S : ℕ) (hS : 0 < S) : logb 2 S ≤ Nat.size S := by
  rw [logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hS), rpow_natCast]
  exact_mod_cast (Nat.lt_size_self S).le

/-- **The first `S` binary numbers** (`rem:first-S`). If the `S` members of `A` are assigned the
first `S` binary numbers, no codeword has more than `log₂ S + 1` bits. With `oneToOne_numbers`, the
average is between `log₂ S - 2` and `log₂ S + 1`. -/
theorem firstNumbers_mean_le {A : Finset α} (hA : A.Nonempty) {c : α → ℕ} (hc : ∀ x ∈ A, c x < #A) :
    (∑ x ∈ A, (Nat.size (c x) : ℝ)) / #A ≤ logb 2 #A + 1 := by
  have hS : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  rw [div_le_iff₀ hS]
  calc ∑ x ∈ A, (Nat.size (c x) : ℝ) ≤ ∑ _x ∈ A, (logb 2 #A + 1) :=
        sum_le_sum fun x hx ↦ size_le_logb_add_one (hc x hx)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- `S` numbers that are all at least `s` have together at least as many digits as
`s, s + 1, …, s + S - 1`. -/
theorem sum_size_add_le (B : Finset ℕ) (s : ℕ) (hB : ∀ b ∈ B, s ≤ b) :
    ∑ j ∈ range #B, Nat.size (s + j) ≤ ∑ b ∈ B, Nat.size b := by
  induction h : #B generalizing B with
  | zero => simp
  | succ S ih =>
    have hne : B.Nonempty := card_pos.1 (by lia)
    set M := B.max' hne with hM
    have hMB : M ∈ B := B.max'_mem hne
    have hcard : #(B.erase M) = S := by rw [card_erase_of_mem hMB, h, Nat.add_sub_cancel]
    have h1 := ih (B.erase M) (fun b hb ↦ hB b (mem_of_mem_erase hb)) hcard
    have h2 : s + S ≤ M := by
      have h3 : B ⊆ Icc s M := fun b hb ↦ mem_Icc.2 ⟨hB b hb, B.le_max' b hb⟩
      have h4 := card_le_card h3
      rw [Nat.card_Icc] at h4
      lia
    rw [sum_range_succ, ← sum_erase_add B _ hMB]
    exact Nat.add_le_add h1 (Nat.size_le_size h2)

/-- Any `S` distinct binary numbers other than `0` have a larger mean length than the first `S`
binary numbers, `0` included. -/
theorem sum_size_range_lt {A : Finset α} (hA : A.Nonempty) {c : α → ℕ} (hc : Set.InjOn c A)
    (h0 : ∀ x ∈ A, c x ≠ 0) :
    ∑ j ∈ range #A, Nat.size j < ∑ x ∈ A, Nat.size (c x) := by
  classical
  have h1 := sum_size_add_le (A.image c) 1 fun b hb ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact Nat.one_le_iff_ne_zero.2 (h0 x hx)
  rw [card_image_of_injOn hc, sum_image hc] at h1
  refine lt_of_lt_of_le ?_ h1
  refine sum_lt_sum (fun j _ ↦ Nat.size_le_size (by lia)) ⟨0, mem_range.2 hA.card_pos, by simp⟩

theorem sum_size_range_le {A : Finset α} {c : α → ℕ} (hc : Set.InjOn c A) :
    ∑ j ∈ range #A, Nat.size j ≤ ∑ x ∈ A, Nat.size (c x) := by
  classical
  have h1 := sum_size_add_le (A.image c) 0 fun b _ ↦ Nat.zero_le b
  rw [card_image_of_injOn hc, sum_image hc] at h1
  simpa using h1

end Rissanen1978
