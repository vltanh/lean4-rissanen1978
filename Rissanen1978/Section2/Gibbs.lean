module

public import Rissanen1978.Defs
public import Rissanen1978.Basic.EReal.Sums

/-! # Gibbs' theorem

Theorem 1 of the paper, its extension to countably many numbers, and the minimization (2.3).

The proof is the paper's: minimize `-∑ pᵢ log qᵢ` over the `qᵢ` subject to `∑ qᵢ = ∑ pᵢ` with the
Lagrangian `-∑ pᵢ log qᵢ + λ (∑ qᵢ - ∑ pᵢ)`. Its derivatives vanish, and the constraint holds, only
for `λ = 1` and `q = p`: this is how the multiplier is found (`lagrangian_stationary`). That the
point is the minimum is then proved with this multiplier: for `λ = 1` the Lagrangian is a sum of the
terms `-pᵢ log qᵢ + qᵢ`, each of which is least for `qᵢ = pᵢ` and for no other `qᵢ`
(`neg_mul_elog_eq_add_gap`, `lagrangeGap_eq_zero_iff`). Terms with `pᵢ > 0 = qᵢ` are `+∞`. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology
open scoped ENNReal

/-! ### The logarithm with `log 0 = -∞` -/

theorem elog_zero : elog 0 = ⊥ := by simp [elog]

theorem elog_of_pos {x : ℝ} (hx : 0 < x) : elog x = (log x : ℝ) := by
  rw [elog, ENNReal.log_ofReal_of_pos hx]

theorem elogDiv_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : elogDiv p q = (log (p / q) : ℝ) := by
  rw [elogDiv, ← ENNReal.ofReal_div_of_pos hq, ENNReal.log_ofReal_of_pos (div_pos hp hq)]

theorem elogDiv_zero_right {p : ℝ} (hp : 0 < p) : elogDiv p 0 = ⊤ := by
  rw [elogDiv, ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using hp), ENNReal.log_top]

/-! ### The Lagrangian -/

/-- The derivatives of the Lagrangian `-∑ pᵢ log qᵢ + λ (∑ qᵢ - ∑ pᵢ)` in the `qᵢ` are
`-pᵢ / qᵢ + λ`. They all vanish at a point that satisfies the constraint only if `λ = 1` and
`q = p`. -/
theorem lagrangian_stationary {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = ∑ i, q i) (hs : 0 < ∑ i, p i) {l : ℝ} :
    (∀ i, HasDerivAt (fun y ↦ -(p i * log y) + l * y) (-(p i / q i) + l) (q i)) ∧
      ((∀ i, -(p i / q i) + l = 0) ↔ l = 1 ∧ q = p) := by
  refine ⟨fun i ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · refine (((hasDerivAt_log (hq i).ne').const_mul (p i)).neg.add
      ((hasDerivAt_id (q i)).const_mul l)).congr_deriv ?_
    rw [div_eq_mul_inv, mul_one]
  · have h1 : ∀ i, p i = l * q i := fun i ↦ by
      have := h0 i
      have hqi := (hq i).ne'
      field_simp at this
      linarith
    have h2 : (l - 1) * ∑ i, p i = 0 := by
      have h3 : ∑ i, p i = l * ∑ i, q i := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ h1 i
      rw [← h] at h3
      linarith
    have h3 : l = 1 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · exact absurd h4 hs.ne'
    exact ⟨h3, funext fun i ↦ by rw [h1 i, h3, one_mul]⟩
  · rintro ⟨rfl, rfl⟩ i
    rw [div_self (hq i).ne']
    ring

/-- The amount by which the term `-a log b + b` of the Lagrangian exceeds its least value, which it
takes at `b = a`. It is `+∞` if `b = 0 < a`. -/
noncomputable def lagrangeGap (a b : ℝ) : ℝ≥0∞ :=
  if 0 < a ∧ b = 0 then ⊤ else ENNReal.ofReal (a * log (a / b) - a + b)

theorem gap_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    0 ≤ a * log (a / b) - a + b ∧ (a * log (a / b) - a + b = 0 ↔ a = b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul, zero_sub, neg_zero, zero_add]
    exact ⟨hb, eq_comm⟩
  · have hb' := hab ha
    have h1 : log (a / b) = -log (b / a) := by rw [← log_inv, inv_div]
    by_cases h : a = b
    · subst h
      simp [ha.ne']
    · have h2 := log_lt_sub_one_of_pos (div_pos hb' ha)
        (fun h3 ↦ h ((div_eq_one_iff_eq ha.ne').1 h3).symm)
      have h3 := mul_lt_mul_of_pos_left h2 ha
      have h4 : a * (b / a - 1) = b - a := by field_simp
      have h5 : 0 < a * log (a / b) - a + b := by rw [h1]; linarith
      exact ⟨h5.le, ⟨fun h6 ↦ absurd h6 h5.ne', fun h6 ↦ absurd h6 h⟩⟩

theorem lagrangeGap_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lagrangeGap a b = 0 ↔ a = b := by
  rw [lagrangeGap]
  split_ifs with h
  · simp only [ENNReal.top_ne_zero, false_iff]
    exact fun h1 ↦ h.1.ne' (h1.trans h.2)
  · have h1 := gap_nonneg ha hb fun h2 ↦ hb.lt_of_ne fun h3 ↦ h ⟨h2, h3.symm⟩
    rw [ENNReal.ofReal_eq_zero, ← h1.2]
    exact ⟨fun h2 ↦ le_antisymm h2 h1.1, fun h2 ↦ h2.le⟩

/-- `-a log b + b = (-a log a + a) + gap`: each term of the Lagrangian exceeds its value at `b = a`
by the gap. -/
theorem neg_mul_elog_eq_add_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -((a : EReal) * elog b) = ((-(a * log a) + (a - b) : ℝ) : EReal) + lagrangeGap a b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [lagrangeGap, ite_eq_right (by simp)]
    simp only [EReal.coe_zero, zero_mul, neg_zero, zero_sub, zero_add]
    rw [EReal.coe_ennreal_ofReal, max_eq_left hb]
    norm_cast
    ring
  · rcases hb.eq_or_lt with rfl | hb
    · rw [lagrangeGap, ite_eq_left ⟨ha, rfl⟩, elog_zero, EReal.coe_mul_bot_of_pos ha, EReal.neg_bot,
        EReal.coe_ennreal_top, EReal.coe_add_top]
    · have h1 := gap_nonneg ha.le hb.le fun _ ↦ hb
      rw [lagrangeGap, ite_eq_right (fun h ↦ hb.ne' h.2), elog_of_pos hb, EReal.coe_ennreal_ofReal,
        max_eq_left h1.1, log_div ha.ne' hb.ne']
      norm_cast
      ring

/-- `a log (a / b) = (a - b) + gap`. -/
theorem mul_elogDiv_eq_add_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a : EReal) * elogDiv a b = ((a - b : ℝ) : EReal) + lagrangeGap a b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [lagrangeGap, ite_eq_right (by simp)]
    simp only [EReal.coe_zero, zero_mul, zero_sub, neg_zero, zero_add]
    rw [EReal.coe_ennreal_ofReal, max_eq_left hb]
    norm_cast
    ring
  · rcases hb.eq_or_lt with rfl | hb
    · rw [lagrangeGap, ite_eq_left ⟨ha, rfl⟩, elogDiv_zero_right ha, EReal.coe_mul_top_of_pos ha,
        EReal.coe_ennreal_top, EReal.coe_add_top]
    · have h1 := gap_nonneg ha.le hb.le fun _ ↦ hb
      rw [lagrangeGap, ite_eq_right (fun h ↦ hb.ne' h.2), elogDiv_of_pos ha hb,
        EReal.coe_ennreal_ofReal, max_eq_left h1.1]
      norm_cast
      ring

/-! ### Countably many numbers -/

section Countable

variable {ι : Type*} {p q : ι → ℝ}

private theorem hasSum_iff_of_eq {f g : ι → EReal} {a : EReal} (h : ∀ i, f i = g i) :
    HasSum f a ↔ HasSum g a := by
  rw [funext h]

/-- The two sums of (2.1) and that of (2.2), in terms of the gaps of the Lagrangian. -/
theorem hasSum_gibbs (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : Summable p) (hqs : Summable q)
    (h : ∑' i, p i = ∑' i, q i) :
    ∃ A : EReal, A ≠ ⊥ ∧ HasSum (fun i ↦ -((p i : EReal) * elog (p i))) A ∧
      HasSum (fun i ↦ -((p i : EReal) * elog (q i))) (A + (∑' i, lagrangeGap (p i) (q i) : ℝ≥0∞)) ∧
      HasSum (fun i ↦ (p i : EReal) * elogDiv (p i) (q i))
        (∑' i, lagrangeGap (p i) (q i) : ℝ≥0∞) := by
  -- a summable real lower bound of `-pᵢ log pᵢ`
  have hpp : Summable fun i ↦ p i - p i * p i := by
    refine hps.sub (Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (hp i)) (fun i ↦ ?_)
      (hps.mul_left (∑' i, p i)))
    exact mul_le_mul_of_nonneg_right (hps.le_tsum i fun j _ ↦ hp j) (hp i)
  have hneg : ∀ i, p i - p i * p i ≤ -(p i * log (p i)) := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h0) h0.le]
  have hself : ∀ i, -((p i : EReal) * elog (p i)) = ((-(p i * log (p i)) : ℝ) : EReal) := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [elog_of_pos h0]; norm_cast
  set d : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (-(p i * log (p i)) - (p i - p i * p i)) with hd
  have hd' : ∀ i, ((d i : ℝ≥0∞) : EReal) = ((-(p i * log (p i)) - (p i - p i * p i) : ℝ) : EReal) :=
    fun i ↦ by rw [hd, EReal.coe_ennreal_ofReal, max_eq_left (by linarith [hneg i])]
  have hdiff : HasSum (fun i ↦ p i - q i) 0 := by
    have := hps.hasSum.sub hqs.hasSum
    rwa [h, sub_self] at this
  refine ⟨((∑' i, (p i - p i * p i) : ℝ) : EReal) + (∑' i, d i : ℝ≥0∞), ?_, ?_, ?_, ?_⟩
  · exact (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩)
  · refine (hasSum_iff_of_eq fun i ↦ ?_).2 (EReal.hasSum_coe_add_coe_ennreal hpp.hasSum d)
    rw [hself, hd']
    norm_cast
    ring
  · have h1 := EReal.hasSum_coe_add_coe_ennreal (hpp.hasSum.add hdiff)
      (fun i ↦ d i + lagrangeGap (p i) (q i))
    rw [add_zero, tsum_add, EReal.coe_ennreal_add, ← add_assoc] at h1
    refine (hasSum_iff_of_eq fun i ↦ ?_).2 h1
    rw [neg_mul_elog_eq_add_gap (hp i) (hq i), EReal.coe_ennreal_add, ← add_assoc, hd']
    congr 1
    norm_cast
    ring
  · have h1 := EReal.hasSum_coe_add_coe_ennreal hdiff fun i ↦ lagrangeGap (p i) (q i)
    rw [EReal.coe_zero, zero_add] at h1
    exact (hasSum_iff_of_eq fun i ↦ mul_elogDiv_eq_add_gap (hp i) (hq i)).2 h1

theorem tsum_lagrangeGap_eq_zero_iff (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∑' i, lagrangeGap (p i) (q i) = 0 ↔ p = q := by
  rw [tsum_eq_zero_iff, funext_iff]
  exact forall_congr' fun i ↦ lagrangeGap_eq_zero_iff (hp i) (hq i)

/-- **The extension of Theorem 1 to countably many numbers** (`rem:countable`). For summable
families of nonnegative numbers with the same sum, the sums of (2.1) and (2.2) exist in `(-∞, ∞]`
and the inequalities hold. Equality holds in (2.2) only for `p = q`, and in (2.1) only for `p = q`
provided that the entropy `-∑ pᵢ log pᵢ` is finite. The print does not state this condition, which
is necessary: `theorem1_countable_counterexample`. -/
theorem theorem1_countable (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : Summable p)
    (hqs : Summable q) (h : ∑' i, p i = ∑' i, q i) :
    (Summable (fun i ↦ -((p i : EReal) * elog (p i))) ∧
      Summable (fun i ↦ -((p i : EReal) * elog (q i))) ∧
      Summable (fun i ↦ (p i : EReal) * elogDiv (p i) (q i))) ∧
    ∑' i, -((p i : EReal) * elog (p i)) ≤ ∑' i, -((p i : EReal) * elog (q i)) ∧
    0 ≤ ∑' i, (p i : EReal) * elogDiv (p i) (q i) ∧
    (∑' i, -((p i : EReal) * elog (p i)) ≠ ⊤ →
      (∑' i, -((p i : EReal) * elog (p i)) = ∑' i, -((p i : EReal) * elog (q i)) ↔ p = q)) ∧
    (∑' i, (p i : EReal) * elogDiv (p i) (q i) = 0 ↔ p = q) := by
  obtain ⟨A, hA, h1, h2, h3⟩ := hasSum_gibbs hp hq hps hqs h
  rw [h1.tsum_eq, h2.tsum_eq, h3.tsum_eq]
  refine ⟨⟨h1.summable, h2.summable, h3.summable⟩, ?_, EReal.coe_ennreal_nonneg _, fun hA' ↦ ?_, ?_⟩
  · exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  · lift A to ℝ using ⟨hA', hA⟩
    rw [← tsum_lagrangeGap_eq_zero_iff hp hq, ← EReal.coe_ennreal_eq_zero]
    constructor
    · intro h4
      have h5 : (A : EReal) + 0 = A + (∑' i, lagrangeGap (p i) (q i) : ℝ≥0∞) := by rwa [add_zero]
      exact ((EReal.addLECancellable_coe A).inj_right.1 h5).symm
    · intro h4
      rw [h4, add_zero]
  · rw [EReal.coe_ennreal_eq_zero, tsum_lagrangeGap_eq_zero_iff hp hq]

end Countable

/-! ### Theorem 1 -/

section Finite

theorem neg_sum_mul_elog {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    -∑ i ∈ s, (p i : EReal) * elog (q i) = ∑ i ∈ s, -((p i : EReal) * elog (q i)) := by
  have hne : ∀ i, (p i : EReal) * elog (q i) ≠ ⊤ := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · rcases lt_or_ge 0 (q i) with h1 | h1
      · rw [elog_of_pos h1]; exact_mod_cast EReal.coe_ne_top _
      · rw [elog, ENNReal.ofReal_of_nonpos h1, ENNReal.log_zero, EReal.coe_mul_bot_of_pos h0]
        exact bot_ne_top
  classical
  have key : -∑ i ∈ s, (p i : EReal) * elog (q i) = ∑ i ∈ s, -((p i : EReal) * elog (q i)) ∧
      ∑ i ∈ s, (p i : EReal) * elog (q i) ≠ ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, EReal.neg_add (Or.inr ih.2) (Or.inl (hne a)), ← ih.1]
      exact ⟨rfl, EReal.add_ne_top (hne a) ih.2⟩
  exact key.1

/-- **Theorem 1** (`thm:1`; Gibbs). Let `p₁, …, pₙ` and `q₁, …, qₙ` be nonnegative numbers with the
same sum. Then `-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ` (2.1), or equivalently `∑ pᵢ log (pᵢ / qᵢ) ≥ 0` (2.2),
and equality holds in either if and only if `pᵢ = qᵢ` for all `i`. Here `log 0 = -∞` and
`0 log 0 = 0 log (0 / 0) = 0`, so the right sides are `+∞` when some `pᵢ > 0 = qᵢ`. -/
theorem theorem1 {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, p i = ∑ i, q i) :
    -∑ i, (p i : EReal) * elog (p i) ≤ -∑ i, (p i : EReal) * elog (q i) ∧
      0 ≤ ∑ i, (p i : EReal) * elogDiv (p i) (q i) ∧
      (-∑ i, (p i : EReal) * elog (p i) = -∑ i, (p i : EReal) * elog (q i) ↔ p = q) ∧
      (∑ i, (p i : EReal) * elogDiv (p i) (q i) = 0 ↔ p = q) := by
  have hfin : ∑ i, -((p i : EReal) * elog (p i)) ≠ ⊤ := by
    have h1 : ∀ i, -((p i : EReal) * elog (p i)) = ((-(p i * log (p i)) : ℝ) : EReal) := fun i ↦ by
      rcases (hp i).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [elog_of_pos h0]; norm_cast
    simp_rw [h1]
    rw [← EReal.coe_finsetSum]
    exact EReal.coe_ne_top _
  have h1 := theorem1_countable hp hq (Summable.of_finite) (Summable.of_finite)
    (by rwa [tsum_fintype, tsum_fintype])
  simp only [tsum_fintype] at h1
  rw [neg_sum_mul_elog _ p p hp, neg_sum_mul_elog _ p q hp]
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1 hfin, h1.2.2.2.2⟩

/-- **Equation (2.3)** (`eq:2.3`). Among all probability distributions `q`, the sum `-∑ pᵢ log qᵢ`
is least for the true distribution `p`, and only for it. -/
theorem equation2_3 {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) (hne : q ≠ p) :
    -∑ i, (p i : EReal) * elog (p i) < -∑ i, (p i : EReal) * elog (q i) := by
  obtain ⟨h1, -, h2, -⟩ := theorem1 p q hp hq (hp1.trans hq1.symm)
  exact h1.lt_of_ne fun h3 ↦ hne (h2.1 h3).symm

/-- Gibbs' inequality in bits, for real numbers: the form in which the section uses it. -/
theorem entropyBits_le {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = ∑ i, q i) :
    entropyBits p ≤ -∑ i, p i * logb 2 (q i) ∧
      (entropyBits p = -∑ i, p i * logb 2 (q i) ↔ p = q) := by
  obtain ⟨h1, -, h2, -⟩ := theorem1 p q hp (fun i ↦ (hq i).le) h
  have e1 : ∀ i, (p i : EReal) * elog (p i) = ((p i * log (p i) : ℝ) : EReal) := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [elog_of_pos h0]; norm_cast
  have e2 : ∀ i, (p i : EReal) * elog (q i) = ((p i * log (q i) : ℝ) : EReal) := fun i ↦ by
    rw [elog_of_pos (hq i)]; norm_cast
  simp_rw [e1, e2, ← EReal.coe_finsetSum, ← EReal.coe_neg] at h1 h2
  rw [EReal.coe_le_coe_iff] at h1
  rw [EReal.coe_eq_coe_iff] at h2
  have h3 : 0 < log 2 := log_pos (by norm_num)
  have h4 : ∀ r : Fin n → ℝ, -∑ i, p i * logb 2 (r i) = (-∑ i, p i * log (r i)) / log 2 :=
      fun r ↦ by
    simp only [logb, neg_div, sum_div, mul_div_assoc]
  rw [entropyBits, h4, h4, div_le_div_iff_of_pos_right h3, div_left_inj₀ h3.ne']
  exact ⟨h1, h2⟩

end Finite

end Rissanen1978
