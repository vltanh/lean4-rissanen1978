module

public import Rissanen1978.Basic.InformationTheory.Quantization

/-! # The entropy of a random vector at increasing precision

A function of a discrete variable has at most its entropy, and at least its entropy less the
logarithm of the largest number of values that it identifies. The entropy of a random vector whose
components are rounded to multiples of `ε` is, for small `ε`, at least about the entropy of every
discrete function of the vector. For every one-to-one measurable function `φ` the entropies of the
rounded vectors `x` and `φ(x)` therefore have the same limit in `[0, ∞]`, and the precision of the
one can be matched to that of the other so that the ratio of the two entropies tends to one. -/

@[expose] public section

open MeasureTheory Real Filter Topology Finset

namespace InformationTheory

/-! ### Functions of a discrete variable -/

section Map

variable {K L : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L] {μ : Measure L}
  [IsProbabilityMeasure μ] {r : L → K}

omit [Countable K] [MeasurableSingletonClass K] in
theorem isProbabilityMeasure_map_countable (r : L → K) : IsProbabilityMeasure (μ.map r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable r).aemeasurable).2 inferInstance

omit [Countable K] in
theorem measureReal_le_map (r : L → K) (l : L) : μ.real {l} ≤ (μ.map r).real {r l} := by
  rw [map_measureReal_apply (measurable_of_countable r) (measurableSet_singleton _)]
  exact measureReal_mono (by simp)

/-- The entropy of `r(l)` as a sum over the values `l`. -/
theorem hasSum_map_entropy (h : FiniteLawEntropy (μ.map r)) :
    HasSum (fun l ↦ μ.real {l} * log ((μ.map r).real {r l})) (-lawEntropy (μ.map r)) := by
  have := isProbabilityMeasure_map_countable (μ := μ) r
  have hm : AEMeasurable r μ := (measurable_of_countable r).aemeasurable
  have h2 := (finiteLawEntropy_iff _).1 h
  have h3 := (integrable_map_measure h2.aestronglyMeasurable hm).1 h2
  rw [lawEntropy_eq_integral h, neg_neg, integral_map hm h2.aestronglyMeasurable]
  exact hasSum_integral_measureReal (fun k ↦ measure_ne_top _ _) h3

/-- A function of a discrete variable has at most the entropy of the variable. -/
theorem lawEntropy_map_le (r : L → K) (h : FiniteLawEntropy μ) :
    FiniteLawEntropy (μ.map r) ∧ lawEntropy (μ.map r) ≤ lawEntropy μ := by
  have := isProbabilityMeasure_map_countable (μ := μ) r
  have hm : AEMeasurable r μ := (measurable_of_countable r).aemeasurable
  have h1 : ∀ l, 0 ≤ -(μ.real {l} * log ((μ.map r).real {r l})) ∧
      -(μ.real {l} * log ((μ.map r).real {r l})) ≤ negMulLog (μ.real {l}) := fun l ↦ by
    have h0 : 0 ≤ μ.real {l} := measureReal_nonneg
    have h2 := measureReal_le_map (μ := μ) r l
    refine ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h0
      (log_nonpos measureReal_nonneg measureReal_le_one)), ?_⟩
    rw [negMulLog, neg_mul]
    rcases h0.eq_or_lt with h3 | h3
    · simp [← h3]
    · exact neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log h3 h2) h0)
  have h2 : Summable fun l ↦ μ.real {l} * log ((μ.map r).real {r l}) :=
    summable_neg_iff.1 (Summable.of_nonneg_of_le (fun l ↦ (h1 l).1) (fun l ↦ (h1 l).2) h)
  have h3 : FiniteLawEntropy (μ.map r) := by
    rw [finiteLawEntropy_iff, integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable hm]
    exact (integrable_iff_summable_measureReal fun k ↦ measure_ne_top _ _).2 h2
  refine ⟨h3, ?_⟩
  have h4 := (hasSum_map_entropy h3).neg
  rw [neg_neg] at h4
  exact hasSum_le (fun l ↦ (h1 l).2) h4 h.hasSum

/-- When a function identifies at most `M` values of a discrete variable, the entropy of the
variable is at most that of the function plus `log M`. -/
theorem lawEntropy_le_map_add_log {M : ℕ} (hM : ∀ k, {l | r l = k}.encard ≤ M)
    (h : FiniteLawEntropy (μ.map r)) :
    FiniteLawEntropy μ ∧ lawEntropy μ ≤ lawEntropy (μ.map r) + log M := by
  classical
  have := isProbabilityMeasure_map_countable (μ := μ) r
  have hM0 : 0 < M := by
    obtain ⟨l⟩ : Nonempty L := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have := measure_univ (μ := μ)
      simp [Set.eq_empty_of_isEmpty] at this
    have h1 := hM (r l)
    by_contra h2
    rw [Nat.eq_zero_of_not_pos h2, Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h1
    exact (Set.mem_empty_iff_false l).1 (h1 ▸ rfl)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  set q : L → ℝ := fun l ↦ (μ.map r).real {r l} / M with hq
  have hq0 : ∀ l, 0 ≤ q l := fun l ↦ div_nonneg measureReal_nonneg hM'.le
  have hs : ∀ u : Finset L, ∑ l ∈ u, q l ≤ 1 := fun u ↦ by
    have h1 : ∀ k ∈ u.image r, (#{l ∈ u | r l = k} : ℝ) ≤ M := fun k _ ↦ by
      have h2 : (#{l ∈ u | r l = k} : ℕ∞) ≤ M := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact (Set.encard_le_encard fun l hl ↦ by simpa using (mem_filter.1 hl).2).trans (hM k)
      exact_mod_cast h2
    calc ∑ l ∈ u, q l = ∑ k ∈ u.image r, #{l ∈ u | r l = k} • ((μ.map r).real {k} / M) :=
          Finset.sum_comp (fun k ↦ (μ.map r).real {k} / M) r
      _ ≤ ∑ k ∈ u.image r, (μ.map r).real {k} := sum_le_sum fun k hk ↦ by
          rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hM', mul_comm]
          exact mul_le_mul_of_nonneg_left (h1 k hk) measureReal_nonneg
      _ ≤ 1 := sum_le_hasSum _ (fun _ _ ↦ measureReal_nonneg) (hasSum_measureReal_singleton _)
  have hqs : Summable q := summable_of_sum_le hq0 hs
  have hq1 : ∑' l, q l ≤ 1 := Real.tsum_le_of_sum_le hq0 hs
  have hp := hasSum_measureReal_singleton μ
  have h1 : HasSum (fun l ↦ q l - μ.real {l} - μ.real {l} * log ((μ.map r).real {r l}) +
      μ.real {l} * log M) (∑' l, q l - 1 + lawEntropy (μ.map r) + log M) := by
    have h2 := ((hqs.hasSum.sub hp).sub (hasSum_map_entropy h)).add (hp.mul_right (log M))
    rwa [sub_neg_eq_add, one_mul] at h2
  have h2 : ∀ l, negMulLog (μ.real {l}) ≤ q l - μ.real {l} -
      μ.real {l} * log ((μ.map r).real {r l}) + μ.real {l} * log M := fun l ↦ by
    have h3 := measureReal_le_map (μ := μ) r l
    have h4 := negMulLog_add_mul_log_le (a := μ.real {l}) (b := q l) measureReal_nonneg (hq0 l)
      fun h5 ↦ by
        rcases div_eq_zero_iff.1 h5 with h6 | h6
        · exact le_antisymm (h3.trans h6.le) measureReal_nonneg
        · exact absurd h6 hM'.ne'
    rcases (measureReal_nonneg (μ := μ) (s := {l})).eq_or_lt with h0 | h0
    · simpa [← h0] using hq0 l
    · rw [hq] at h4 ⊢
      simp only at h4 ⊢
      rw [log_div (h0.trans_le h3).ne' hM'.ne'] at h4
      linarith
  have h3 : FiniteLawEntropy μ := Summable.of_nonneg_of_le
    (fun l ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one) h2 h1.summable
  refine ⟨h3, (hasSum_le h2 h3.hasSum h1).trans (by linarith)⟩

end Map

/-! ### Increasing precision -/

section Precision

variable {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]

omit [Fintype ι] in
theorem isProbabilityMeasure_map_truncate_law (ε : ℝ) : IsProbabilityMeasure (ν.map (truncate ε)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_truncate ε).aemeasurable).2 inferInstance

/-- Compact sets that are disjoint are separated by all small precisions. -/
theorem eventually_truncate_ne {A B : Set (ι → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ y ∈ B, truncate ε x ≠ truncate ε y := by
  obtain ⟨d, hd, h⟩ := Metric.exists_pos_forall_lt_edist hA hB.isClosed hAB
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d by exact_mod_cast hd)] with ε hε x hx y hy hxy
  have h1 : dist x y ≤ ε := (dist_pi_le_iff hε.1.le).2 fun i ↦ by
    have h2 := abs_le.1 (abs_sub_mul_truncate_le hε.1 x i)
    have h3 := abs_le.1 (abs_sub_mul_truncate_le hε.1 y i)
    rw [← hxy] at h3
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have h2 := h x hx y hy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h2
  linarith [hε.2]

variable (hν : ∀ ε > 0, FiniteLawEntropy (ν.map (truncate ε)))
include hν

/-- For small `ε`, the entropy of a random vector rounded to multiples of `ε` is at least about that
of any function of the vector with finitely many values. The parts of the space on which the
function is constant contain compact sets of almost the same probability, and small cells meet at
most one of them. -/
theorem eventually_lawEntropy_map_le_of_finite {J : Type*} [Finite J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {g : (ι → ℝ) → J} (hg : Measurable g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lawEntropy (ν.map g) - η ≤ lawEntropy (ν.map (truncate ε)) := by
  classical
  have := Fintype.ofFinite J
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.2 ⟨g 0⟩
  have hQ : Continuous fun q : J → ℝ ↦ ∑ j, negMulLog (q j) :=
    continuous_finsetSum _ fun j _ ↦ continuous_negMulLog.comp (continuous_apply j)
  obtain ⟨τ, hτ, hQτ⟩ := Metric.continuousAt_iff.1
    (hQ.continuousAt (x := fun j ↦ (ν.map g).real {j})) η hη
  have hA : ∀ j, MeasurableSet (g ⁻¹' {j}) := fun j ↦ hg (measurableSet_singleton j)
  have hc : (0 : ℝ) < τ / (2 * Fintype.card J) := by positivity
  choose C hCA hC hCν using fun j ↦ (hA j).exists_isCompact_sdiff_lt (measure_ne_top ν _)
    (ENNReal.ofReal_pos.2 hc).ne'
  have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j l, j ≠ l → ∀ x ∈ C j, ∀ y ∈ C l,
      truncate ε x ≠ truncate ε y := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro l
    by_cases hjl : j = l
    · exact Eventually.of_forall fun _ h ↦ absurd hjl h
    · refine (eventually_truncate_ne (hC j) (hC l) ?_).mono fun ε h _ ↦ h
      refine Set.disjoint_left.2 fun x hx hy ↦ hjl ?_
      rw [← (hCA j hx : g x = j), ← (hCA l hy : g x = l)]
  filter_upwards [hsep, self_mem_nhdsWithin] with ε hsep hε
  have := isProbabilityMeasure_map_truncate_law (ν := ν) ε
  let r : (ι → ℤ) → J := fun k ↦ if h : ∃ j, ∃ x ∈ C j, truncate ε x = k then h.choose else g 0
  have hr : ∀ j, ∀ x ∈ C j, r (truncate ε x) = j := fun j x hx ↦ by
    have h : ∃ l, ∃ y ∈ C l, truncate ε y = truncate ε x := ⟨j, x, hx, rfl⟩
    have h1 : r (truncate ε x) = h.choose := dite_eq_left h
    rw [h1]
    by_contra h2
    obtain ⟨y, hy, hxy⟩ := h.choose_spec
    exact hsep _ _ h2 y hy x hx hxy
  have hrm : Measurable fun x ↦ r (truncate ε x) :=
    (measurable_of_countable r).comp (measurable_truncate ε)
  set D : Set (ι → ℝ) := ⋃ j, g ⁻¹' {j} \ C j with hD
  have hDν : ν.real D < τ := by
    have h1 : ν.real D ≤ ∑ j, ν.real (g ⁻¹' {j} \ C j) := measureReal_iUnion_fintype_le _
    have h2 : ∀ j, ν.real (g ⁻¹' {j} \ C j) ≤ τ / (2 * Fintype.card J) := fun j ↦
      ENNReal.toReal_le_of_le_ofReal hc.le (hCν j).le
    have h3 : ∑ j, ν.real (g ⁻¹' {j} \ C j) ≤ ∑ _j : J, τ / (2 * Fintype.card J) :=
      sum_le_sum fun j _ ↦ h2 j
    rw [sum_const, card_univ, nsmul_eq_mul] at h3
    have h4 : (Fintype.card J : ℝ) * (τ / (2 * Fintype.card J)) = τ / 2 := by field_simp
    linarith
  have hDr : ∀ x ∉ D, r (truncate ε x) = g x := fun x hx ↦ by
    refine hr (g x) x ?_
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨g x, rfl, h⟩)
  have h1 : dist (fun j ↦ ((ν.map (truncate ε)).map r).real {j})
      (fun j ↦ (ν.map g).real {j}) < τ := by
    refine (dist_pi_lt_iff hτ).2 fun j ↦ lt_of_le_of_lt ?_ hDν
    rw [Measure.map_map (measurable_of_countable r) (measurable_truncate ε),
      map_measureReal_apply ((measurable_of_countable r).comp (measurable_truncate ε))
        (measurableSet_singleton j), map_measureReal_apply hg (measurableSet_singleton j),
      Real.dist_eq, abs_le]
    have h2 : ν.real (r ∘ truncate ε ⁻¹' {j}) ≤ ν.real (g ⁻¹' {j}) + ν.real D :=
      (measureReal_mono fun x hx ↦ by
        by_cases hxD : x ∈ D
        · exact .inr hxD
        · exact .inl ((hDr x hxD).symm.trans hx)).trans (measureReal_union_le _ _)
    have h3 : ν.real (g ⁻¹' {j}) ≤ ν.real (r ∘ truncate ε ⁻¹' {j}) + ν.real D :=
      (measureReal_mono fun x hx ↦ by
        by_cases hxD : x ∈ D
        · exact .inr hxD
        · exact .inl ((hDr x hxD).trans hx)).trans (measureReal_union_le _ _)
    constructor <;> linarith
  have h2 := hQτ h1
  rw [Real.dist_eq, abs_lt] at h2
  have h3 := (lawEntropy_map_le r (hν ε hε)).2
  rw [lawEntropy, tsum_fintype] at h3 ⊢
  linarith [h2.1]

/-- For small `ε`, the entropy of a random vector rounded to multiples of `ε` is at least about that
of any function of the vector with countably many values and finite entropy. -/
theorem eventually_lawEntropy_map_le {K : Type*} [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {g : (ι → ℝ) → K} (hg : Measurable g)
    (hgf : FiniteLawEntropy (ν.map g)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lawEntropy (ν.map g) - η ≤ lawEntropy (ν.map (truncate ε)) := by
  classical
  obtain ⟨F, hF⟩ := (hgf.hasSum.eventually
    (lt_mem_nhds (show lawEntropy (ν.map g) - η / 2 < _ from sub_lt_self _ (by positivity)))).exists
  let s : K → Option F := fun k ↦ if h : k ∈ F then some ⟨k, h⟩ else none
  let _ : MeasurableSpace (Option F) := ⊤
  have hs : Measurable s := measurable_of_countable s
  have hsg : Measurable fun x ↦ s (g x) := hs.comp hg
  have h1 : ∀ k : F, (ν.map fun x ↦ s (g x)).real {some k} = (ν.map g).real {(k : K)} := fun k ↦ by
    rw [map_measureReal_apply hsg (measurableSet_singleton _),
      map_measureReal_apply hg (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, s]
    split_ifs with h
    · simp [Subtype.ext_iff]
    · simp only [false_iff]
      rintro h2
      exact h (h2 ▸ k.2)
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hsg.aemeasurable).2 inferInstance
  have h2 : ∑ k ∈ F, negMulLog ((ν.map g).real {k}) ≤ lawEntropy (ν.map fun x ↦ s (g x)) := by
    rw [lawEntropy, tsum_fintype, Fintype.sum_option, ← Finset.sum_coe_sort]
    simp only [h1]
    exact le_add_of_nonneg_left (negMulLog_nonneg measureReal_nonneg measureReal_le_one)
  filter_upwards [eventually_lawEntropy_map_le_of_finite hν hsg (half_pos hη)] with ε hε
  linarith

omit hν in
/-- Rounding to multiples of `ε / 3` instead of `ε` increases the entropy by at most `N log 3`: each
cell of side `ε` consists of `3 ^ N` cells of side `ε / 3`. -/
theorem lawEntropy_truncate_div_three_le {ε : ℝ} (hε : 0 < ε)
    (h : FiniteLawEntropy (ν.map (truncate ε))) :
    lawEntropy (ν.map (truncate (ε / 3))) ≤
      lawEntropy (ν.map (truncate ε)) + log (3 ^ Fintype.card ι : ℕ) := by
  classical
  have := isProbabilityMeasure_map_truncate_law (ν := ν) (ε / 3)
  let r : (ι → ℤ) → ι → ℤ := fun k i ↦ (k i + 1) / 3
  have h1 : ∀ x : ι → ℝ, r (truncate (ε / 3) x) = truncate ε x := fun x ↦ funext fun i ↦ by
    simp only [r, truncate, round_eq]
    have h2 : x i / (ε / 3) = 3 * (x i / ε) := by field_simp
    rw [h2]
    set y := x i / ε
    refine Int.ediv_eq_iff_of_pos (by norm_num) |>.2 ?_
    have a1 := Int.floor_le (y + 1 / 2)
    have a2 := Int.lt_floor_add_one (y + 1 / 2)
    constructor
    · have : (⌊y + 1 / 2⌋ * 3 - 1 : ℤ) ≤ ⌊3 * y + 1 / 2⌋ := by
        rw [Int.le_floor]; push_cast; linarith
      linarith
    · have : (⌊3 * y + 1 / 2⌋ : ℤ) < ⌊y + 1 / 2⌋ * 3 + 2 := by
        rw [Int.floor_lt]; push_cast; linarith
      linarith
  have h2 : (ν.map (truncate (ε / 3))).map r = ν.map (truncate ε) := by
    rw [Measure.map_map (measurable_of_countable r) (measurable_truncate _)]
    exact congrArg ν.map (funext h1)
  have h3 : ∀ k, {l | r l = k}.encard ≤ (3 ^ Fintype.card ι : ℕ) := fun k ↦ by
    have h4 : {l | r l = k} ⊆ (Fintype.piFinset fun i ↦ Finset.Icc (3 * k i - 1) (3 * k i + 1) :
        Finset (ι → ℤ)) := fun l hl ↦ by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h5 : (l i + 1) / 3 = k i := congrFun hl i
      omega
    refine (Set.encard_le_encard h4).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
    simp only [Int.card_Icc]
    rw [Finset.prod_congr rfl fun i _ ↦ show (3 * k i + 1 + 1 - (3 * k i - 1)).toNat = 3 by omega]
    simp
  rw [← h2] at h ⊢
  exact (lawEntropy_le_map_add_log h3 h).2

end Precision

end InformationTheory
