module

public import Rissanen1978.Section2.Gibbs
public import Rissanen1978.Basic.InformationTheory.DiscreteLaw
public import InformationTheory.Differential.Basic

/-! # The measure of independence (3.5)

Kullback's information (2.2) measures the deviation of the joint distribution of the truncated
variables `e₁, …, e_N` from the product of their marginal distributions. It is the difference of the
sum of their entropies and their joint entropy, it is nonnegative, and it vanishes only when the
truncated variables are independent. -/

@[expose] public section

open MeasureTheory Real InformationTheory

namespace Rissanen1978

variable {ι : Type*} [Fintype ι] {K : Type*} [Countable K] [MeasurableSpace K]
  [MeasurableSingletonClass K]

/-- The number `R(e₁, …, e_N) = ∑ P(e₁, …, e_N) log (P(e₁, …, e_N) / ∏ᵢ P(eᵢ))` of (3.5) for the
joint law `P` of `e₁, …, e_N`: Kullback's information (2.2) for `P` and the product of its
marginals. The values are in a countable set `K`: the integers for a truncated scalar process,
vectors of integers for a truncated vector process. -/
noncomputable def dependence (P : Measure (ι → K)) : ℝ :=
  ∑' k, P.real {k} * log (P.real {k} / ∏ i, (P.map fun l ↦ l i).real {k i})

section

variable (P : Measure (ι → K)) [IsProbabilityMeasure P]

instance isProbabilityMeasure_marginal (i : ι) : IsProbabilityMeasure (P.map fun l ↦ l i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance

omit [Fintype ι] [Countable K] in
/-- A marginal probability is at least the joint one. -/
theorem measureReal_le_marginal (k : ι → K) (i : ι) :
    P.real {k} ≤ (P.map fun l ↦ l i).real {k i} := by
  rw [map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton _)]
  exact measureReal_mono (by simp)

omit [Countable K] in
theorem prod_marginal_pos {k : ι → K} (hk : 0 < P.real {k}) :
    0 < ∏ i, (P.map fun l ↦ l i).real {k i} :=
  Finset.prod_pos fun i _ ↦ hk.trans_le (measureReal_le_marginal P k i)

/-- The products of the marginal probabilities add up to `1`. -/
theorem hasSum_prod_marginal : HasSum (fun k : ι → K ↦ ∏ i, (P.map fun l ↦ l i).real {k i}) 1 := by
  refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr
    (hasSum_measureReal_singleton (Measure.pi fun i ↦ P.map fun l ↦ l i))
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

variable {P}

/-- The middle lines of (3.5): summed over the other variables, the joint probabilities give the
marginal ones, so that `-∑ P(e₁, …, e_N) log ∏ᵢ P(eᵢ) = ∑ᵢ H(eᵢ)`. -/
theorem hasSum_mul_log_prod_marginal (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) :
    HasSum (fun k ↦ P.real {k} * log (∏ i, (P.map fun l ↦ l i).real {k i}))
      (-∑ i, lawEntropy (P.map fun l ↦ l i)) := by
  have h1 : ∀ i, HasSum (fun k ↦ P.real {k} * log ((P.map fun l ↦ l i).real {k i}))
      (-lawEntropy (P.map fun l ↦ l i)) := fun i ↦ by
    have hm : AEMeasurable (fun l : ι → K ↦ l i) P := (measurable_pi_apply i).aemeasurable
    have h2 := (finiteLawEntropy_iff _).1 (h i)
    have h3 := (integrable_map_measure h2.aestronglyMeasurable hm).1 h2
    have h4 := hasSum_integral_measureReal (fun k ↦ measure_ne_top _ _) h3
    rw [lawEntropy_eq_integral (h i), neg_neg, integral_map hm h2.aestronglyMeasurable]
    exact h4
  rw [← Finset.sum_neg_distrib]
  refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr (hasSum_sum fun i _ ↦ h1 i)
  rcases (measureReal_nonneg (μ := P) (s := {k})).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [log_prod fun i _ ↦ (h0.trans_le (measureReal_le_marginal P k i)).ne', Finset.mul_sum]

/-- The joint entropy is finite when the marginal ones are. -/
theorem finiteLawEntropy_of_marginal (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) :
    FiniteLawEntropy P := by
  refine Summable.of_nonneg_of_le (fun k ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one)
    (fun k ↦ ?_) (((hasSum_prod_marginal P).summable.sub
      (hasSum_measureReal_singleton P).summable).sub (hasSum_mul_log_prod_marginal h).summable)
  have h1 := negMulLog_add_mul_log_le (a := P.real {k})
    (b := ∏ i, (P.map fun l ↦ l i).real {k i}) measureReal_nonneg
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) fun h2 ↦ by
      by_contra h3
      exact (prod_marginal_pos P (measureReal_nonneg.lt_of_ne' h3)).ne' h2
  linarith

/-- **Equation (3.5)** (`eq:3.5`). For `e₁, …, e_N` with countably many values and finite entropies,
Kullback's information of their joint distribution relative to the product of their marginal
distributions is `R(e₁, …, e_N) = ∑ᵢ H(eᵢ) - H(e₁, …, e_N)`, all the sums being convergent. -/
theorem equation3_5 (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) :
    FiniteLawEntropy P ∧
      HasSum (fun k ↦ P.real {k} * log (P.real {k} / ∏ i, (P.map fun l ↦ l i).real {k i}))
        (∑ i, lawEntropy (P.map fun l ↦ l i) - lawEntropy P) ∧
      dependence P = ∑ i, lawEntropy (P.map fun l ↦ l i) - lawEntropy P := by
  have hP := finiteLawEntropy_of_marginal h
  have h1 : HasSum (fun k ↦ P.real {k} * log (P.real {k} / ∏ i, (P.map fun l ↦ l i).real {k i}))
      (∑ i, lawEntropy (P.map fun l ↦ l i) - lawEntropy P) := by
    refine (congrArg₂ HasSum (funext fun k ↦ ?_) ?_).mpr
      ((hasSum_mul_log_prod_marginal h).neg.sub hP.hasSum)
    · rcases (measureReal_nonneg (μ := P) (s := {k})).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [log_div h0.ne' (prod_marginal_pos P h0).ne', negMulLog]
        ring
    · rw [neg_neg]; rfl
  exact ⟨hP, h1, h1.tsum_eq⟩

omit [IsProbabilityMeasure P] [MeasurableSingletonClass K] in
/-- The joint distribution is the product of its marginal distributions when the joint probabilities
are the products of the marginal ones. -/
theorem eq_pi_marginal_iff [IsFiniteMeasure P] :
    P = (Measure.pi fun i ↦ P.map fun l ↦ l i) ↔
      ∀ k, P.real {k} = ∏ i, (P.map fun l ↦ l i).real {k i} := by
  have hpi : ∀ k : ι → K, (Measure.pi fun i ↦ P.map fun l ↦ l i).real {k} =
      ∏ i, (P.map fun l ↦ l i).real {k i} := fun k ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  refine ⟨fun h k ↦ by rw [← hpi k, ← h], fun h ↦ Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [← measureReal_eq_measureReal_iff, hpi k]
  exact h k

/-- The deviation (3.5) is a case of (2.2), hence it is nonnegative, and it vanishes only when the
joint distribution is the product of its marginals (`rem:independent`). -/
theorem dependence_nonneg_and_eq_zero_iff (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) :
    0 ≤ dependence P ∧ (dependence P = 0 ↔ P = Measure.pi fun i ↦ P.map fun l ↦ l i) := by
  obtain ⟨-, h1, h1'⟩ := equation3_5 h
  rw [← h1'] at h1
  set q : (ι → K) → ℝ := fun k ↦ ∏ i, (P.map fun l ↦ l i).real {k i} with hq
  have hq0 : ∀ k, 0 ≤ q k := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have hqs : HasSum q 1 := hasSum_prod_marginal P
  have hpq : ∀ k, 0 < P.real {k} → 0 < q k := fun k ↦ prod_marginal_pos P
  have h5 : P = (Measure.pi fun i ↦ P.map fun l ↦ l i) ↔ (fun k ↦ P.real {k}) = q :=
    eq_pi_marginal_iff.trans funext_iff.symm
  clear_value q
  have hps := hasSum_measureReal_singleton P
  obtain ⟨-, -, h2, -, h3⟩ := theorem1_countable (p := fun k ↦ P.real {k}) (q := q)
    (fun _ ↦ measureReal_nonneg) hq0 hps.summable hqs.summable (hps.tsum_eq.trans hqs.tsum_eq.symm)
  have h4 : ∑' k, (P.real {k} : EReal) * elogDiv (P.real {k}) (q k) = (dependence P : ℝ) := by
    refine HasSum.tsum_eq ((congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr (EReal.hasSum_coe h1))
    rcases (measureReal_nonneg (μ := P) (s := {k})).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [elogDiv_of_pos h0 (hpq k h0), hq]
      norm_cast
  rw [h4] at h2 h3
  rw [h5]
  exact ⟨by exact_mod_cast h2, by rw [← h3]; norm_cast⟩

/-- The first and the last member of (3.5) in terms of densities, as in the print: `p(e₁, …, e_N)`
is the density for which `ε^N p(e₁, …, e_N)` is the probability of the truncated values, and `p(eᵢ)`
the one for which `ε p(eᵢ)` is the marginal probability. For values `eᵢ` with `q` components, `ε` is
replaced by `ε^q`. The line of the print before the last member has the sum
`∑ ε^N p(e₁, …, e_N) log ε^N p(e₁, …, e_N)` with the sign `-` instead of `+`. -/
theorem equation3_5_density (h : ∀ i, FiniteLawEntropy (P.map fun l ↦ l i)) {ε : ℝ} (hε : 0 < ε)
    (q : ℕ) {p : (ι → K) → ℝ} {p₁ : ι → K → ℝ}
    (hp : ∀ k, (ε ^ q) ^ Fintype.card ι * p k = P.real {k})
    (hp₁ : ∀ i j, ε ^ q * p₁ i j = (P.map fun l ↦ l i).real {j}) :
    HasSum (fun k ↦ (ε ^ q) ^ Fintype.card ι * p k * log (p k / ∏ i, p₁ i (k i)))
      (∑ i, lawEntropy (P.map fun l ↦ l i) - lawEntropy P) := by
  refine (congrArg (HasSum · _) (funext fun k ↦ ?_)).mpr (equation3_5 h).2.1
  simp_rw [← hp₁, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hp k]
  rw [mul_div_mul_left _ _ (pow_pos (pow_pos hε _) _).ne']

end

end Rissanen1978
