module

public import Rissanen1978.Section2.SymbolCodes
public import Rissanen1978.Section2.OneToOne

/-! # Strings with given numbers of occurrences

The second interpretation of (2.1) as a size inequality. There are `S = N! / (k₁! ⋯ kₙ!)` strings of
`N` symbols in which each symbol `i` occurs `kᵢ` times, so that a one-to-one code needs about
`log₂ S` bits for them, and `(1/N) log₂ S` tends to the entropy (2.4). -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology MeasureTheory
open scoped Nat

variable {n : ℕ}

/-- The strings of `N` symbols in which each symbol `i` occurs `kᵢ` times. -/
def stringsWith (N : ℕ) (k : Fin n → ℕ) : Finset (Fin N → Fin n) :=
  {x | ∀ i, symbolCount x i = k i}

theorem mem_stringsWith {N : ℕ} {k : Fin n → ℕ} {x : Fin N → Fin n} :
    x ∈ stringsWith N k ↔ ∀ i, symbolCount x i = k i := by
  simp [stringsWith]

theorem stringsWith_nonempty {N : ℕ} {k : Fin n → ℕ} (hk : ∑ i, k i = N) :
    (stringsWith N k).Nonempty := by
  have hcard : Fintype.card (Fin N) = Fintype.card (Σ i, Fin (k i)) := by simp [hk]
  set e := Fintype.equivOfCardEq hcard with he
  refine ⟨fun t ↦ (e t).1, mem_stringsWith.2 fun i ↦ ?_⟩
  rw [symbolCount, ← Fintype.card_subtype]
  have e1 : {t // (e t).1 = i} ≃ {s : Σ i, Fin (k i) // s.1 = i} :=
    e.subtypeEquiv fun t ↦ Iff.rfl
  have e2 : {s : Σ i, Fin (k i) // s.1 = i} ≃ Fin (k i) :=
    { toFun := fun s ↦ Fin.cast (congrArg k s.2) s.1.2
      invFun := fun j ↦ ⟨⟨i, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, a⟩, rfl⟩; rfl
      right_inv := fun j ↦ rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_fin]

/-- Two strings with the same numbers of occurrences are permutations of each other. -/
theorem exists_perm_of_mem_stringsWith {N : ℕ} {k : Fin n → ℕ} {x y : Fin N → Fin n}
    (hx : x ∈ stringsWith N k) (hy : y ∈ stringsWith N k) :
    ∃ g : Equiv.Perm (Fin N), x ∘ g = y := by
  have h : ∀ i, Nonempty ({t // y t = i} ≃ {t // x t = i}) := fun i ↦ by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact (mem_stringsWith.1 hy i).trans (mem_stringsWith.1 hx i).symm
  refine ⟨Equiv.ofFiberEquiv fun i ↦ (h i).some, funext fun t ↦ ?_⟩
  exact Equiv.ofFiberEquiv_map (fun i ↦ (h i).some) t

theorem comp_perm_mem_stringsWith {N : ℕ} {k : Fin n → ℕ} {x : Fin N → Fin n}
    (hx : x ∈ stringsWith N k) (g : Equiv.Perm (Fin N)) : x ∘ g ∈ stringsWith N k := by
  refine mem_stringsWith.2 fun i ↦ ?_
  rw [← mem_stringsWith.1 hx i, symbolCount, symbolCount, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr (g.subtypeEquiv fun t ↦ Iff.rfl)

/-- **The number of strings** (`rem:count`). There are `S = N! / (k₁! ⋯ kₙ!)` distinct strings of
`N` symbols in which each symbol `i` occurs `kᵢ` times. The proof counts the permutations of one of
them. -/
theorem card_stringsWith {N : ℕ} {k : Fin n → ℕ} (hk : ∑ i, k i = N) :
    #(stringsWith N k) = N ! / ∏ i, (k i)! := by
  classical
  obtain ⟨x, hx⟩ := stringsWith_nonempty hk
  have hstab : ∀ y ∈ stringsWith N k, #{g : Equiv.Perm (Fin N) | x ∘ g = y} = ∏ i, (k i)! := by
    intro y hy
    obtain ⟨h, rfl⟩ := exists_perm_of_mem_stringsWith hx hy
    have h1 : #{g : Equiv.Perm (Fin N) | x ∘ g = x ∘ h} =
        #{g : Equiv.Perm (Fin N) | x ∘ g = x} := by
      refine card_bij (fun g _ ↦ g * h⁻¹) (fun g hg ↦ ?_) (fun g _ g' _ hgg ↦ mul_right_cancel hgg)
        fun g hg ↦ ⟨g * h, ?_, by simp⟩
      · rw [mem_filter] at hg ⊢
        refine ⟨mem_univ _, funext fun t ↦ ?_⟩
        have := congrFun hg.2 (h⁻¹ t)
        simpa using this
      · rw [mem_filter] at hg ⊢
        refine ⟨mem_univ _, funext fun t ↦ ?_⟩
        exact congrFun hg.2 (h t)
    rw [h1, ← Fintype.card_subtype, DomMulAct.stabilizer_card]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_subtype, ← mem_stringsWith.1 hx i, symbolCount]
  have h2 := card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm (Fin N) ↦ x ∘ g) (s := univ)
    (t := stringsWith N k) fun g _ ↦ comp_perm_mem_stringsWith hx g
  rw [sum_congr rfl hstab, sum_const, smul_eq_mul, card_univ, Fintype.card_perm,
    Fintype.card_fin] at h2
  rw [h2, Nat.mul_div_cancel _ (prod_pos fun i _ ↦ Nat.factorial_pos _)]

/-! ### Stirling's formula -/

/-- `m log m - m ≤ log m! ≤ m log m - m + log m / 2 + 1`, from Stirling's formula. -/
theorem log_factorial_bounds {m : ℕ} (hm : m ≠ 0) :
    m * log m - m ≤ log (m ! : ℝ) ∧ log (m ! : ℝ) ≤ m * log m - m + (log m / 2 + 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hlog : 0 ≤ log m := log_nonneg hm1
  constructor
  · have h1 := Stirling.le_log_factorial_stirling hm
    have h2 : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
    linarith
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have h1 : log (Stirling.stirlingSeq (s + 1)) ≤ log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le s)
    rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_ne_zero 1) (by positivity), log_exp, log_sqrt (by norm_num),
      log_mul (by norm_num) (by positivity), log_div (by positivity) (exp_ne_zero 1), log_exp] at h1
    simp only [Nat.succ_eq_add_one] at hlog ⊢
    linarith

/-- **The estimate by Stirling's formula** (`eq:stirling`):
`(1/N) log₂ S = H(k₁/N, …, kₙ/N) + O(log N / N)`, uniformly in the `kᵢ`. -/
theorem abs_logb_card_stringsWith_sub_le {N : ℕ} (hN : 2 ≤ N) {k : Fin n → ℕ} (hk : ∑ i, k i = N) :
    |1 / N * logb 2 #(stringsWith N k) - entropyBits fun i ↦ (k i : ℝ) / N| ≤
      2 * (n + 1) * (logb 2 N / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by lia : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlogN : log 2 ≤ log N := log_le_log two_pos hN2
  have hhalf : 2 / 3 < log 2 := by linarith [log_two_gt_d9]
  -- the remainder in Stirling's formula
  set g : ℕ → ℝ := fun m ↦ log (m ! : ℝ) - (m * log m - m) with hg
  have hg0 : ∀ m ≤ N, 0 ≤ g m ∧ g m ≤ log N / 2 + 1 := by
    intro m hmN
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [hg, Nat.factorial_zero, Nat.cast_one, log_one, Nat.cast_zero, zero_mul, sub_zero]
      exact ⟨le_rfl, by linarith⟩
    · obtain ⟨h1, h2⟩ := log_factorial_bounds hm
      have h3 : log m ≤ log N :=
        log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast hmN)
      simp only [hg]
      exact ⟨by linarith, by linarith⟩
  have hkN : ∀ i, k i ≤ N := fun i ↦ hk ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have hdvd : ∏ i, (k i)! ∣ N ! := hk ▸ Nat.prod_factorial_dvd_factorial_sum univ k
  have hS : log (#(stringsWith N k) : ℝ) = log (N ! : ℝ) - ∑ i, log ((k i)! : ℝ) := by
    have h1 : ((∏ i, (k i)! : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (prod_pos fun i _ ↦ Nat.factorial_pos (k i)).ne'
    rw [card_stringsWith hk, Nat.cast_div hdvd h1, log_div (by positivity) h1, Nat.cast_prod,
      log_prod fun i _ ↦ by positivity]
  have hkR : ∑ i, (k i : ℝ) = N := by exact_mod_cast hk
  have hH : N * (log 2 * entropyBits fun i ↦ (k i : ℝ) / N) = N * log N - ∑ i, k i * log (k i) := by
    have h1 : ∀ i, (k i : ℝ) / N * logb 2 ((k i : ℝ) / N) =
        (k i * log (k i) - k i * log N) / (N * log 2) := fun i ↦ by
      rcases Nat.eq_zero_or_pos (k i) with h0 | h0
      · simp [h0]
      · have h0' : (0 : ℝ) < k i := by exact_mod_cast h0
        rw [logb, log_div h0'.ne' hN0.ne']
        field_simp
    rw [entropyBits]
    simp_rw [h1]
    rw [← sum_div, sum_sub_distrib, ← sum_mul, hkR]
    field_simp
    ring
  have hmain : log (#(stringsWith N k) : ℝ) - N * (log 2 * entropyBits fun i ↦ (k i : ℝ) / N) =
      g N - ∑ i, g (k i) := by
    rw [hS, hH]
    simp only [hg]
    rw [sum_sub_distrib, sum_sub_distrib, hkR]
    ring
  have hbound : |g N - ∑ i, g (k i)| ≤ (n + 1) * (log N / 2 + 1) := by
    have h1 := hg0 N le_rfl
    have h2 : 0 ≤ ∑ i, g (k i) := sum_nonneg fun i _ ↦ (hg0 _ (hkN i)).1
    have h3 : ∑ i, g (k i) ≤ n * (log N / 2 + 1) := by
      refine (sum_le_sum fun i _ ↦ (hg0 _ (hkN i)).2).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (0 : ℝ) ≤ n * (log N / 2 + 1) := h2.trans h3
    rw [abs_le]
    constructor <;> nlinarith
  have hfac : 1 / N * logb 2 #(stringsWith N k) - entropyBits (fun i ↦ (k i : ℝ) / N) =
      (g N - ∑ i, g (k i)) / (N * log 2) := by
    rw [← hmain, logb]
    field_simp
  rw [hfac, abs_div, abs_of_pos (mul_pos hN0 hlog2), div_le_iff₀ (mul_pos hN0 hlog2)]
  refine hbound.trans ?_
  have h5 : 2 * ((n : ℝ) + 1) * (logb 2 N / N) * (N * log 2) = (n + 1) * (2 * log N) := by
    rw [logb]; field_simp
  rw [h5]
  gcongr
  linarith

/-! ### The limit (2.4) -/

theorem continuous_entropyBits : Continuous (entropyBits : (Fin n → ℝ) → ℝ) := by
  have h : (entropyBits : (Fin n → ℝ) → ℝ) = fun z ↦ -∑ i, z i * log (z i) / log 2 := by
    funext z
    simp only [entropyBits, logb, mul_div_assoc]
  rw [h]
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_mul_log.comp (continuous_apply i)).div_const _).neg

theorem tendsto_logb_div_atTop : Tendsto (fun N : ℕ ↦ logb 2 N / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (log 2)
  rw [zero_div] at h2
  refine h2.congr fun N ↦ ?_
  simp only [Function.comp_apply, logb]
  ring

/-- **Equation (2.4)** (`eq:2.4`). If the frequencies `kᵢ / N` tend to `pᵢ`, then
`(1/N) log₂ S → H(p₁, …, pₙ)`. -/
theorem equation2_4 {k : ℕ → Fin n → ℕ} (hk : ∀ N, ∑ i, k N i = N) {p : Fin n → ℝ}
    (hp : ∀ i, Tendsto (fun N ↦ (k N i : ℝ) / N) atTop (𝓝 (p i))) :
    Tendsto (fun N : ℕ ↦ 1 / N * logb 2 #(stringsWith N (k N))) atTop (𝓝 (entropyBits p)) := by
  have h1 : Tendsto (fun N ↦ entropyBits fun i ↦ (k N i : ℝ) / N) atTop (𝓝 (entropyBits p)) :=
    (continuous_entropyBits.tendsto p).comp (tendsto_pi_nhds.2 hp)
  have h2 : Tendsto (fun N : ℕ ↦ 1 / N * logb 2 #(stringsWith N (k N)) -
      entropyBits fun i ↦ (k N i : ℝ) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
        (by simpa using tendsto_logb_div_atTop.const_mul (2 * ((n : ℝ) + 1)))
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact abs_logb_card_stringsWith_sub_le hN (hk N)
  simpa using h2.add h1

/-- **Equation (2.4) for an ergodic source**: almost surely, for the numbers `kᵢ` of occurrences of
the symbols in `x₁ … x_N`, `(1/N) log₂ S → H(p₁, …, pₙ)`, with `pᵢ` the probability of the symbol
`i`. -/
theorem equation2_4_ergodic {μ : Measure (ℕ → Fin n)} [IsProbabilityMeasure μ]
    (hμ : Ergodic (fun (x : ℕ → Fin n) t ↦ x (t + 1)) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ 1 / N * logb 2 #(stringsWith N (symbolCount (firstSymbols x N))))
      atTop (𝓝 (entropyBits fun i ↦ μ.real {x | x 0 = i})) := by
  filter_upwards [frequency_tendsto_of_ergodic hμ] with x hx
  exact equation2_4 (fun N ↦ sum_symbolCount _) hx

/-! ### The limiting minimum average length -/

/-- The average number of bits per codeword when the member `x` of `A` is assigned the binary number
`c x`. -/
noncomputable def meanSize {α : Type*} (A : Finset α) (c : α → ℕ) : ℝ :=
  (∑ x ∈ A, (Nat.size (c x) : ℝ)) / #A

/-- The least average number of bits per codeword of a one-to-one code of `A`. -/
noncomputable def minMeanSize {α : Type*} (A : Finset α) : ℝ :=
  sInf {L | ∃ c : α → ℕ, Set.InjOn c A ∧ L = meanSize A c}

theorem exists_firstNumbers {α : Type*} (A : Finset α) :
    ∃ c : α → ℕ, Set.InjOn c A ∧ ∀ x ∈ A, c x < #A := by
  classical
  refine ⟨fun x ↦ if h : x ∈ A then A.equivFin ⟨x, h⟩ else 0, fun x hx y hy h ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : x ∈ A := hx
    have hy' : y ∈ A := hy
    simp only [hx', hy', dite_true] at h
    have := A.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this
  · simp only [hx, dite_true]
    exact Fin.is_lt _

/-- The least average is attained by assigning the first `S` binary numbers, and it is `log₂ S` up
to two bits. -/
theorem minMeanSize_bounds {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    logb 2 #A - 2 ≤ minMeanSize A ∧ minMeanSize A ≤ logb 2 #A + 1 ∧
      ∀ c : α → ℕ, Set.InjOn c A → (∀ x ∈ A, c x < #A) → meanSize A c = minMeanSize A := by
  classical
  have hlow : ∀ L ∈ {L | ∃ c : α → ℕ, Set.InjOn c A ∧ L = meanSize A c}, logb 2 #A - 2 ≤ L := by
    rintro L ⟨c, hc, rfl⟩
    exact (oneToOne_numbers hA hc).2.2
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_firstNumbers A
  refine ⟨le_csInf ⟨_, c₀, hc₀, rfl⟩ hlow,
    (csInf_le ⟨_, hlow⟩ ⟨c₀, hc₀, rfl⟩).trans (firstNumbers_mean_le hA hc₀'), fun c hc hc' ↦ ?_⟩
  refine le_antisymm (le_csInf ⟨_, c₀, hc₀, rfl⟩ ?_) (csInf_le ⟨_, hlow⟩ ⟨c, hc, rfl⟩)
  rintro L ⟨c₁, hc₁, rfl⟩
  have h1 : A.image c = range #A :=
    eq_of_subset_of_card_le (fun b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact mem_range.2 (hc' x hx)) (by rw [card_image_of_injOn hc, card_range])
  have h2 := sum_size_range_le (A := A) hc₁
  rw [← h1, sum_image hc] at h2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _)

theorem tendsto_div_of_abs_sub_le {S L : ℕ → ℝ} {H C : ℝ}
    (hS : Tendsto (fun N : ℕ ↦ 1 / N * S N) atTop (𝓝 H)) (h : ∀ᶠ N in atTop, |L N - S N| ≤ C) :
    Tendsto (fun N : ℕ ↦ 1 / N * L N) atTop (𝓝 H) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 / N * L N - 1 / N * S N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [h] with N hN
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      one_div, inv_mul_eq_div]
    gcongr
  simpa using h1.add hS

/-- **The limiting minimum average length per symbol** (`rem:first-S`). If `kᵢ / N → pᵢ`, the least
average length per symbol over the one-to-one codes of the strings with the counts `kᵢ` tends to the
`H(p₁, …, pₙ)` of (2.4). It is the average length of the code that assigns the first `S` binary
numbers to them (`minMeanSize_bounds`). -/
theorem minMeanSize_tendsto {k : ℕ → Fin n → ℕ} (hk : ∀ N, ∑ i, k N i = N) {p : Fin n → ℝ}
    (hp : ∀ i, Tendsto (fun N ↦ (k N i : ℝ) / N) atTop (𝓝 (p i))) :
    Tendsto (fun N : ℕ ↦ 1 / N * minMeanSize (stringsWith N (k N))) atTop (𝓝 (entropyBits p)) := by
  refine tendsto_div_of_abs_sub_le (C := 2) (equation2_4 hk hp) (Eventually.of_forall fun N ↦ ?_)
  obtain ⟨h1, h2, -⟩ := minMeanSize_bounds (stringsWith_nonempty (hk N))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Rissanen1978
