module

public import Rissanen1978.Section2.TypeClass

/-! # Codes built from the wrong model

The encoder must give a codeword to every string of `N` symbols, and he does not know the numbers
`kᵢ` of occurrences. If he gives the first binary numbers to the strings with the numbers `kᵢ'` of
his model, he wastes them on "wrong" strings, and the "right" strings have a larger mean length than
the least possible one (`wrongModel_mean_lt`). No code is minimal for the strings of two different
models (`minimal_for_at_most_one`).

These statements hold for each `N`. In the limit of the length per symbol the conclusion of the
paper, that it is impossible to describe the strings in the minimal way unless the model agrees with
the true probabilities, needs a correction: with a model of probabilities `qᵢ` the limit is the
larger of the two entropies `H(p)` and `H(q)` (`wrongModel_tendsto`), so nothing is lost when
`H(q) ≤ H(p)`, and one code, which does not depend on `p`, has the limit `H(p)` for every `p`
(`universal_code`). -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology

variable {n : ℕ}

/-! ### Each length -/

theorem minMeanSize_eq {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    minMeanSize A = (∑ j ∈ range #A, (Nat.size j : ℝ)) / #A := by
  classical
  obtain ⟨c, hc, hc'⟩ := exists_firstNumbers A
  rw [← (minMeanSize_bounds hA).2.2 c hc hc', meanSize]
  have h1 : A.image c = range #A :=
    eq_of_subset_of_card_le (fun b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact mem_range.2 (hc' x hx)) (by rw [card_image_of_injOn hc, card_range])
  rw [← h1, sum_image hc]

/-- A code that does not give the number `0` to a member of `A` is not minimal for `A`. -/
theorem minMeanSize_lt_of_ne_zero {α : Type*} {A : Finset α} (hA : A.Nonempty) {c : α → ℕ}
    (hc : Set.InjOn c A) (h0 : ∀ x ∈ A, c x ≠ 0) : minMeanSize A < meanSize A c := by
  have hS : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  rw [minMeanSize_eq hA, meanSize]
  exact div_lt_div_of_pos_right (by exact_mod_cast sum_size_range_lt hA hc h0) hS

/-- **Wasted numbers** (`rem:wrong-strings`). Let a one-to-one code of a set of strings give the
first binary numbers to the strings of `A'`, none of which is in `A`. Then the mean length of the
codewords of `A` is larger than the least possible one. -/
theorem wrongModel_mean_lt {α : Type*} {A A' : Finset α} (hA : A.Nonempty) (hA' : A'.Nonempty)
    (hdisj : Disjoint A A') {c : α → ℕ} (hc : Function.Injective c)
    (hfirst : A'.image c = range #A') :
    minMeanSize A < meanSize A c := by
  refine minMeanSize_lt_of_ne_zero hA hc.injOn fun x hx h0 ↦ ?_
  have h1 : 0 ∈ A'.image c := hfirst ▸ mem_range.2 hA'.card_pos
  obtain ⟨y, hy, hy0⟩ := mem_image.1 h1
  exact disjoint_left.1 hdisj hx (hc (h0.trans hy0.symm) ▸ hy)

theorem disjoint_stringsWith {N : ℕ} {k k' : Fin n → ℕ} (h : k ≠ k') :
    Disjoint (stringsWith N k) (stringsWith N k') :=
  disjoint_left.2 fun _ hx hx' ↦
    h (funext fun i ↦ (mem_stringsWith.1 hx i).symm.trans (mem_stringsWith.1 hx' i))

/-- **No code is minimal for two models** (`rem:impossible`). A one-to-one code of the strings of
`N` symbols cannot have the least possible mean length both for the strings with the numbers `kᵢ` of
occurrences and for the strings with other numbers `kᵢ'`. -/
theorem minimal_for_at_most_one {N : ℕ} {k k' : Fin n → ℕ} (hk : ∑ i, k i = N) (hk' : ∑ i, k' i = N)
    {c : (Fin N → Fin n) → ℕ} (hc : Function.Injective c)
    (h : meanSize (stringsWith N k) c = minMeanSize (stringsWith N k))
    (h' : meanSize (stringsWith N k') c = minMeanSize (stringsWith N k')) : k = k' := by
  by_contra hne
  have key : ∀ {k : Fin n → ℕ}, ∑ i, k i = N →
      meanSize (stringsWith N k) c = minMeanSize (stringsWith N k) →
      ∃ x ∈ stringsWith N k, c x = 0 := fun hk h ↦ by
    by_contra h0
    push Not at h0
    exact (minMeanSize_lt_of_ne_zero (stringsWith_nonempty hk) hc.injOn h0).ne' h
  obtain ⟨x, hx, hx0⟩ := key hk h
  obtain ⟨y, hy, hy0⟩ := key hk' h'
  exact disjoint_left.1 (disjoint_stringsWith hne) hx (hc (hx0.trans hy0.symm) ▸ hy)

/-! ### The limit -/

theorem logb_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logb 2 (a + b) ≤ max (logb 2 a) (logb 2 b) + 1 := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hm : 0 < max a b := lt_max_of_lt_left ha
  refine (logb_le_logb_of_le one_lt_two (by positivity) h1).trans ?_
  rw [logb_mul two_ne_zero hm.ne', logb_self_eq_one one_lt_two, add_comm]
  gcongr
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

/-- **The length per symbol with the wrong model** (`rem:impossible`). Let the frequencies of the
strings `x₁ … x_N` tend to `pᵢ` and those of the model to `qᵢ`. If the first `S'` binary numbers are
given to the strings of the model and the next `S` ones to those with the frequencies of the data,
the mean length per symbol of the latter tends to the larger of the entropies `H(p)` and `H(q)`. It
exceeds the minimum `H(p)` if and only if `H(q) > H(p)`. -/
theorem wrongModel_tendsto {k k' : ℕ → Fin n → ℕ} (hk : ∀ N, ∑ i, k N i = N)
    (hk' : ∀ N, ∑ i, k' N i = N) {p q : Fin n → ℝ}
    (hp : ∀ i, Tendsto (fun N ↦ (k N i : ℝ) / N) atTop (𝓝 (p i)))
    (hq : ∀ i, Tendsto (fun N ↦ (k' N i : ℝ) / N) atTop (𝓝 (q i)))
    {c : (N : ℕ) → (Fin N → Fin n) → ℕ} (hc : ∀ N, Set.InjOn (c N) (stringsWith N (k N)))
    (hnext : ∀ N, ∀ x ∈ stringsWith N (k N), #(stringsWith N (k' N)) ≤ c N x ∧
      c N x < #(stringsWith N (k' N)) + #(stringsWith N (k N))) :
    Tendsto (fun N : ℕ ↦ 1 / N * meanSize (stringsWith N (k N)) (c N)) atTop
      (𝓝 (max (entropyBits p) (entropyBits q))) := by
  have h1 := (equation2_4 hk hp).max (equation2_4 hk' hq)
  have h2 : Tendsto (fun N : ℕ ↦ 1 / N * max (logb 2 #(stringsWith N (k N)))
      (logb 2 #(stringsWith N (k' N)))) atTop (𝓝 (max (entropyBits p) (entropyBits q))) := by
    refine h1.congr fun N ↦ ?_
    rw [mul_max_of_nonneg _ _ (by positivity)]
  refine tendsto_div_of_abs_sub_le (C := 2) h2 (Eventually.of_forall fun N ↦ ?_)
  have hA := stringsWith_nonempty (hk N)
  have hA' := stringsWith_nonempty (hk' N)
  set A := stringsWith N (k N) with hAdef
  set A' := stringsWith N (k' N) with hA'def
  have hS : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hS' : (0 : ℝ) < #A' := by exact_mod_cast hA'.card_pos
  have hlow : logb 2 #A' ≤ meanSize A (c N) := by
    rw [meanSize, le_div_iff₀ hS]
    calc logb 2 #A' * #A = ∑ _x ∈ A, logb 2 #A' := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun x hx ↦ (logb_le_size _ hA'.card_pos).trans
        (by exact_mod_cast Nat.size_le_size (hnext N x hx).1)
  have hlow' : logb 2 #A - 2 ≤ meanSize A (c N) := (oneToOne_numbers hA (hc N)).2.2
  have hupp : meanSize A (c N) ≤ max (logb 2 #A) (logb 2 #A') + 2 := by
    rw [meanSize, div_le_iff₀ hS]
    calc ∑ x ∈ A, (Nat.size (c N x) : ℝ) ≤ ∑ _x ∈ A, (max (logb 2 #A) (logb 2 #A') + 2) := by
          refine sum_le_sum fun x hx ↦ ?_
          have h3 := size_le_logb_add_one (hnext N x hx).2
          rw [Nat.cast_add] at h3
          have h4 := logb_add_le hS' hS
          rw [max_comm] at h4
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rcases max_cases (logb 2 (#A : ℝ)) (logb 2 (#A' : ℝ)) with h | h <;> linarith [h.1]

/-! ### A code for all models -/

/-- The members of a finite type can be numbered so that the number of `x` is less than the number
of `y` with `f y ≤ f x`. -/
theorem exists_injective_lt_card {X : Type*} [Fintype X] (f : X → ℕ) :
    ∃ c : X → ℕ, Function.Injective c ∧ ∀ x, c x < #{y | f y ≤ f x} := by
  classical
  set e := Fintype.equivFin X with he
  set r : X → X → Prop := fun y x ↦ f y < f x ∨ (f y = f x ∧ e y < e x) with hr
  have hirr : ∀ x, ¬r x x := fun x h ↦ by
    rcases h with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  have htrans : ∀ {x y z}, r x y → r y z → r x z := by
    rintro x y z (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h1.trans_eq h2.1)
    · exact Or.inl (h1.1.trans_lt h2)
    · exact Or.inr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have htot : ∀ {x y}, x ≠ y → r x y ∨ r y x := by
    intro x y hxy
    rcases lt_trichotomy (f x) (f y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (e x) (e y) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact absurd (e.injective h') hxy
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  have hmono : ∀ {x y}, r x y → #{z | r z x} < #{z | r z y} := fun {x y} hxy ↦ by
    refine card_lt_card ⟨fun z hz ↦ ?_, fun h ↦ ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, htrans (mem_filter.1 hz).2 hxy⟩
    · exact hirr x (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hxy⟩))).2
  refine ⟨fun x ↦ #{z | r z x}, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · by_contra hne
    rcases htot hne with h | h
    · exact (hmono h).ne hxy
    · exact (hmono h).ne hxy.symm
  · refine card_lt_card ⟨fun z hz ↦ ?_, fun h ↦ ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases (mem_filter.1 hz).2 with h | h
      · exact h.le
      · exact h.1.le
    · exact hirr x (mem_filter.1 (h (mem_filter.2 ⟨mem_univ x, le_rfl⟩))).2

/-- The strings that have at most as many permutations as `x` are at most `(N + 1) ^ n` times as
many as the permutations of `x`. -/
theorem card_le_card_stringsWith (N : ℕ) (x : Fin N → Fin n) :
    #{y : Fin N → Fin n | #(stringsWith N (symbolCount y)) ≤ #(stringsWith N (symbolCount x))} ≤
      (N + 1) ^ n * #(stringsWith N (symbolCount x)) := by
  classical
  set B := {y : Fin N → Fin n | #(stringsWith N (symbolCount y)) ≤
    #(stringsWith N (symbolCount x))}.toFinset with hB
  have hBeq : B = ({y | #(stringsWith N (symbolCount y)) ≤ #(stringsWith N (symbolCount x))} :
      Finset (Fin N → Fin n)) := by ext y; simp [hB]
  rw [← hBeq]
  have h1 : ∀ y ∈ B, symbolCount y ∈ Fintype.piFinset fun _ : Fin n ↦ range (N + 1) := fun y _ ↦ by
    refine Fintype.mem_piFinset.2 fun i ↦ mem_range.2 (Nat.lt_succ_of_le ?_)
    exact (card_le_univ _).trans (by simp)
  have h2 := card_eq_sum_card_fiberwise h1
  rw [h2]
  calc ∑ k ∈ Fintype.piFinset fun _ : Fin n ↦ range (N + 1), #{y ∈ B | symbolCount y = k} ≤
        ∑ _k ∈ Fintype.piFinset fun _ : Fin n ↦ range (N + 1),
          #(stringsWith N (symbolCount x)) := by
        refine sum_le_sum fun k _ ↦ ?_
        rcases ({y ∈ B | symbolCount y = k}).eq_empty_or_nonempty with h | ⟨z, hz⟩
        · rw [h]; exact Nat.zero_le _
        · obtain ⟨hzB, rfl⟩ := mem_filter.1 hz
          rw [hBeq] at hzB
          refine (card_le_card fun y hy ↦ ?_).trans (mem_filter.1 hzB).2
          exact mem_stringsWith.2 fun i ↦ congrFun (mem_filter.1 hy).2 i
    _ = _ := by rw [sum_const, Fintype.card_piFinset]; simp

/-- **A code for all models** (`rem:impossible`). There are one-to-one codes `c_N` of the strings of
`N` symbols, chosen without knowledge of the source, for which the mean length per symbol of the
strings with the numbers `kᵢ` of occurrences tends to the minimum `H(p)`, for all `p` and all `kᵢ`
with `kᵢ / N → pᵢ`. So the conclusion that the strings cannot be described in the minimal way unless
the model agrees with the true probabilities does not extend to the limit of the length per symbol.
-/
theorem universal_code (n : ℕ) :
    ∃ c : (N : ℕ) → (Fin N → Fin n) → ℕ, (∀ N, Function.Injective (c N)) ∧
      ∀ (k : ℕ → Fin n → ℕ) (p : Fin n → ℝ), (∀ N, ∑ i, k N i = N) →
        (∀ i, Tendsto (fun N ↦ (k N i : ℝ) / N) atTop (𝓝 (p i))) →
        Tendsto (fun N : ℕ ↦ 1 / N * meanSize (stringsWith N (k N)) (c N)) atTop
          (𝓝 (entropyBits p)) := by
  choose c hc hlt using fun N ↦ exists_injective_lt_card
    fun x : Fin N → Fin n ↦ #(stringsWith N (symbolCount x))
  refine ⟨c, hc, fun k p hk hp ↦ ?_⟩
  have h1 := equation2_4 hk hp
  -- the excess is at most `n log₂ (N + 1) + 1` bits
  have h2 : Tendsto (fun N : ℕ ↦ 1 / N * logb 2 #(stringsWith N (k N)) - 2 / N) atTop
      (𝓝 (entropyBits p)) := by
    simpa using h1.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have h3 : Tendsto (fun N : ℕ ↦ 1 / N * logb 2 #(stringsWith N (k N)) +
      (2 * n * (logb 2 N / N) + 1 / N)) atTop (𝓝 (entropyBits p)) := by
    have := h1.add ((tendsto_logb_div_atTop.const_mul (2 * (n : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h3 ?_ ?_
  · refine Eventually.of_forall fun N ↦ ?_
    have h4 := (oneToOne_numbers (stringsWith_nonempty (hk N)) ((hc N).injOn)).2.2
    have h5 : 1 / (N : ℝ) * logb 2 #(stringsWith N (k N)) - 2 / N =
        1 / N * (logb 2 #(stringsWith N (k N)) - 2) := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by lia : 0 < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hA := stringsWith_nonempty (hk N)
    have hS : (0 : ℝ) < #(stringsWith N (k N)) := by exact_mod_cast hA.card_pos
    have h4 : meanSize (stringsWith N (k N)) (c N) ≤
        logb 2 #(stringsWith N (k N)) + (2 * n * logb 2 N + 1) := by
      rw [meanSize, div_le_iff₀ hS]
      calc ∑ x ∈ stringsWith N (k N), (Nat.size (c N x) : ℝ) ≤
          ∑ _x ∈ stringsWith N (k N), (logb 2 #(stringsWith N (k N)) + (2 * n * logb 2 N + 1)) := by
            refine sum_le_sum fun x hx ↦ ?_
            have hkx : symbolCount x = k N := funext (mem_stringsWith.1 hx)
            have h5 := (hlt N x).trans_le (card_le_card_stringsWith N x)
            rw [hkx] at h5
            have h6 := size_le_logb_add_one h5
            push_cast at h6
            rw [logb_mul (by positivity) hS.ne', logb_pow] at h6
            have h7 : logb 2 ((N : ℝ) + 1) ≤ 2 * logb 2 N := by
              have h8 : (N : ℝ) + 1 ≤ N ^ 2 := by nlinarith
              have h9 := logb_le_logb_of_le one_lt_two (by positivity) h8
              rw [logb_pow] at h9
              exact_mod_cast h9
            have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) n)
            linarith
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (N : ℝ))
    refine h5.trans (le_of_eq ?_)
    ring

end Rissanen1978
