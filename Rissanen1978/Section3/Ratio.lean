module

public import Rissanen1978.Basic.InformationTheory.EntropyLimit
public import Rissanen1978.Section3.Truncation

/-! # The ratio (3.6)

The function `f_α` of the model (3.2) is one-to-one, so that the data `x₁, …, x_N` and the noise
`e₁, …, e_N` determine each other. The entropy of the truncated noise can therefore be matched by
that of the data truncated to a suitable precision `±μ/2`: the ratio (3.6) of the two entropies goes
to one as `ε → 0` when `μ` is determined so that the ratio is as near to one as possible. For
variables with densities, `μ = ε` will do. -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory

namespace Rissanen1978

/-- The choice of the precision. Let `a` and `b` be functions of the precision, each of which is,
for small `ε`, at least about every value of both, and let `b` increase by at most `C` when the
precision is divided by `3`. Unless `b` is never positive, every `a ε` with small `ε` is matched by
some positive `b μ` up to a factor near one. -/
theorem eventually_exists_ratio {a b : ℝ → ℝ} {C : ℝ}
    (hab : ∀ δ > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, b δ - η ≤ a ε)
    (hba : ∀ δ > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, a δ - η ≤ b ε)
    (hbb : ∀ δ > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, b δ - η ≤ b ε)
    (h3 : ∀ ε > 0, b (ε / 3) ≤ b ε + C) (hpos : ∃ δ > 0, 0 < b δ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ μ > 0, 0 < b μ ∧ |a ε / b μ - 1| < τ := by
  obtain ⟨δ₀, hδ₀, hbδ₀⟩ := hpos
  by_cases hB : BddAbove (b '' Set.Ioi 0)
  · -- the entropies converge to the same finite number
    set B := sSup (b '' Set.Ioi 0) with hBdef
    have hle : ∀ ε > 0, b ε ≤ B := fun ε hε ↦ le_csSup hB ⟨ε, hε, rfl⟩
    have hB0 : 0 < B := hbδ₀.trans_le (hle δ₀ hδ₀)
    have hale : ∀ ε > 0, a ε ≤ B := fun ε hε ↦ le_of_forall_pos_le_add fun η hη ↦ by
      obtain ⟨ν, h1, h2⟩ := ((hba ε hε η hη).and self_mem_nhdsWithin).exists
      linarith [hle ν h2]
    set σ := min (B / 2) (τ * B / 4) with hσ
    have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hδB⟩ :=
        exists_lt_of_lt_csSup (⟨_, δ₀, hδ₀, rfl⟩ : (b '' Set.Ioi 0).Nonempty)
      (show B - σ / 2 < B by linarith)
    filter_upwards [hab δ hδ (σ / 2) (by positivity), hbb δ hδ (σ / 2) (by positivity),
      self_mem_nhdsWithin] with ε h1 h2 hε
    have a1 := hle ε hε
    have a2 := hale ε hε
    have a3 : σ ≤ B / 2 := min_le_left _ _
    have a4 : σ ≤ τ * B / 4 := min_le_right _ _
    have hb : 0 < b ε := by linarith
    refine ⟨ε, hε, hb, ?_⟩
    rw [div_sub_one hb.ne', abs_div, abs_of_pos hb, div_lt_iff₀ hb, abs_lt]
    have a5 : τ * (B / 2) ≤ τ * b ε := mul_le_mul_of_nonneg_left (by linarith) hτ.le
    have a6 : 0 < τ * B := by positivity
    constructor <;> linarith
  · -- the entropies tend to infinity, those of the data in bounded steps
    have hunb : ∀ R, ∃ δ > 0, R < b δ := fun R ↦ by
      by_contra h
      push Not at h
      exact hB ⟨R, by rintro _ ⟨δ, hδ, rfl⟩; exact h δ hδ⟩
    obtain ⟨δ, hδ, hδR⟩ := hunb (max (max (b 1) 0) (C / τ) + 1)
    have hpow : Tendsto (fun k : ℕ ↦ (1 : ℝ) / 3 ^ k) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ by
        exact Set.mem_Ioi.2 (by positivity)⟩
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
    filter_upwards [hab δ hδ 1 one_pos] with ε hε
    have h1 : max (max (b 1) 0) (C / τ) < a ε := by linarith
    have h2 : b 1 < a ε := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h1)
    have h4 : 0 < a ε := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt h1)
    have h5 : C < a ε * τ := (div_lt_iff₀ hτ).1 ((le_max_right _ _).trans_lt h1)
    have hex : ∃ k : ℕ, a ε < b (1 / 3 ^ k) := by
      obtain ⟨ρ, hρ, hρR⟩ := hunb (a ε + 1)
      obtain ⟨k, hk⟩ := (hpow.eventually (hbb ρ hρ 1 one_pos)).exists
      exact ⟨k, by linarith⟩
    classical
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
      have h6 := Nat.find_spec hex
      rw [h0, pow_zero, div_one] at h6
      exact lt_asymm h2 h6
    have h6 := Nat.find_spec hex
    have h7 := Nat.find_min hex (m := k) (by omega)
    rw [hk] at h6
    push Not at h7
    have h8 := h3 (1 / 3 ^ k) (by positivity)
    rw [div_div, ← pow_succ] at h8
    refine ⟨1 / 3 ^ (k + 1), by positivity, h4.trans h6, ?_⟩
    set β := b (1 / 3 ^ (k + 1))
    have hβ : 0 < β := h4.trans h6
    rw [div_sub_one hβ.ne', abs_div, abs_of_pos hβ, div_lt_iff₀ hβ, abs_lt]
    have h9 : a ε * τ < β * τ := mul_lt_mul_of_pos_right h6 hτ
    constructor <;> linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- When all the truncated vectors have entropy zero, the vector is almost surely constant. -/
theorem exists_truncatedEntropy_pos {x : Ω → ι → ℝ} (hx : Measurable x)
    (hfin : ∀ ε > 0, FiniteLawEntropy (P.map fun ω ↦ truncate ε (x ω)))
    (hc : ¬∃ c, x =ᵐ[P] fun _ ↦ c) : ∃ δ > 0, 0 < truncatedEntropy δ x P := by
  classical
  have hlaw : ∀ ε, P.map (fun ω ↦ truncate ε (x ω)) = (P.map x).map (truncate ε) := fun ε ↦
    (Measure.map_map (measurable_truncate ε) hx).symm
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hx.aemeasurable).2 inferInstance
  by_contra h
  push Not at h
  refine hc (Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_)
  have hg : Measurable fun y : ι → ℝ ↦ decide (y ∈ U) := measurable_to_bool (by
    convert hU using 1
    ext y
    simp)
  have h1 : lawEntropy ((P.map x).map fun y ↦ decide (y ∈ U)) ≤ 0 :=
    le_of_forall_pos_le_add fun η hη ↦ by
      obtain ⟨ε, h2, hε⟩ := ((eventually_lawEntropy_map_le_of_finite (ν := P.map x)
        (fun ε hε ↦ hlaw ε ▸ hfin ε hε) hg hη).and self_mem_nhdsWithin).exists
      have h3 := h ε hε
      rw [truncatedEntropy, hlaw] at h3
      linarith
  have h2 := (Measure.isProbabilityMeasure_map_iff (μ := P.map x) hg.aemeasurable).2 inferInstance
  rw [lawEntropy, tsum_fintype, Fintype.sum_bool] at h1
  have h3 : ∀ j : Bool, 0 ≤ negMulLog (((P.map x).map fun y ↦ decide (y ∈ U)).real {j}) := fun j ↦
    negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have h4 : negMulLog (((P.map x).map fun y ↦ decide (y ∈ U)).real {true}) = 0 :=
    le_antisymm (by linarith [h3 false]) (h3 true)
  rw [map_measureReal_apply hg (measurableSet_singleton _)] at h4
  have h5 : (fun y : ι → ℝ ↦ decide (y ∈ U)) ⁻¹' {true} = U := by ext y; simp
  rw [h5, map_measureReal_apply hx hU] at h4
  have h6 : P.real (x ⁻¹' U) = 0 ∨ P.real (x ⁻¹' U) = 1 := by
    rw [negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, Real.log_eq_zero] at h4
    rcases h4 with h4 | h4 | h4 | h4
    · exact .inl h4
    · exact .inl h4
    · exact .inr h4
    · linarith [measureReal_nonneg (μ := P) (s := x ⁻¹' U)]
  rcases h6 with h6 | h6
  · right
    rw [measureReal_eq_zero_iff] at h6
    exact measure_eq_zero_iff_ae_notMem.1 h6
  · left
    exact (prob_compl_eq_zero_iff (hx hU)).2
      ((ENNReal.toReal_eq_one_iff _).1 h6)

/-- **Equation (3.6)** (`eq:3.6`). Let the noise `(e₁, …, e_N)` be a one-to-one function `φ` of the
data `(x₁, …, x_N)`, all the truncated vectors having finite entropies, and let the data not be
constant. The ratio `ρ_ε = H_ε(e₁, …, e_N) / H_μ(x₁, …, x_N)` of the entropies of the truncated
variables is defined for the precisions `μ > 0` with `H_μ(x₁, …, x_N) > 0`. When `μ` is determined
among them for each `ε` so that the ratio is as near to one as possible, the ratio goes to one as
`ε` goes to zero: every deviation from one is undercut by some `μ` for all small `ε`, and so by the
best choices of `μ`, exact or up to an error `r ε` that goes to zero. -/
theorem equation3_6 {x : Ω → ι → ℝ} (hx : Measurable x) {φ : (ι → ℝ) → ι → ℝ} (hφ : Measurable φ)
    (hinj : Function.Injective φ)
    (hxf : ∀ ε > 0, FiniteLawEntropy (P.map fun ω ↦ truncate ε (x ω)))
    (hef : ∀ ε > 0, FiniteLawEntropy (P.map fun ω ↦ truncate ε (φ (x ω))))
    (hc : ¬∃ c, x =ᵐ[P] fun _ ↦ c) :
    (∀ τ > 0, ∀ᶠ ε in 𝓝[>] 0, ∃ μ > 0, 0 < truncatedEntropy μ x P ∧
      |truncatedEntropy ε (fun ω ↦ φ (x ω)) P / truncatedEntropy μ x P - 1| < τ) ∧
    ∀ μ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ ε in 𝓝[>] 0, (0 < μ ε ∧ 0 < truncatedEntropy (μ ε) x P) ∧
        ∀ ν > 0, 0 < truncatedEntropy ν x P →
        |truncatedEntropy ε (fun ω ↦ φ (x ω)) P / truncatedEntropy (μ ε) x P - 1| ≤
          |truncatedEntropy ε (fun ω ↦ φ (x ω)) P / truncatedEntropy ν x P - 1| + r ε) →
      Tendsto (fun ε ↦ truncatedEntropy ε (fun ω ↦ φ (x ω)) P / truncatedEntropy (μ ε) x P)
        (𝓝[>] 0) (𝓝 1) := by
  have h1 : ∀ τ > 0, ∀ᶠ ε in 𝓝[>] 0, ∃ μ > 0, 0 < truncatedEntropy μ x P ∧
      |truncatedEntropy ε (fun ω ↦ φ (x ω)) P / truncatedEntropy μ x P - 1| < τ := by
    intro τ hτ
    have he : Measurable fun ω ↦ φ (x ω) := hφ.comp hx
    have hemb : MeasurableEmbedding φ := hφ.measurableEmbedding hinj
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hx.aemeasurable).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) he.aemeasurable).2 inferInstance
    have hlx : ∀ ε, P.map (fun ω ↦ truncate ε (x ω)) = (P.map x).map (truncate ε) := fun ε ↦
      (Measure.map_map (measurable_truncate ε) hx).symm
    have hle : ∀ ε, P.map (fun ω ↦ truncate ε (φ (x ω))) =
        (P.map fun ω ↦ φ (x ω)).map (truncate ε) := fun ε ↦
      (Measure.map_map (measurable_truncate ε) he).symm
    -- the truncated noise is a function of the data, and the truncated data are one of the noise
    have hle' : ∀ ε, P.map (fun ω ↦ truncate ε (φ (x ω))) =
        (P.map x).map fun y ↦ truncate ε (φ y) := fun ε ↦
      (Measure.map_map ((measurable_truncate ε).comp hφ) hx).symm
    have hinv : ∀ y, hemb.invFun (φ y) = y := hemb.leftInverse_invFun
    have hlx' : ∀ ε, P.map (fun ω ↦ truncate ε (x ω)) =
        (P.map fun ω ↦ φ (x ω)).map fun y ↦ truncate ε (hemb.invFun y) := fun ε ↦ by
      have h2 := Measure.map_map (μ := P) ((measurable_truncate ε).comp hemb.measurable_invFun) he
      simp only [Function.comp_def, hinv] at h2
      exact h2.symm
    refine eventually_exists_ratio (C := log (3 ^ Fintype.card ι : ℕ)) (fun δ hδ η hη ↦ ?_)
      (fun δ hδ η hη ↦ ?_) (fun δ hδ η hη ↦ ?_) (fun ε hε ↦ ?_)
      (exists_truncatedEntropy_pos hx hxf hc) hτ
    · simp only [truncatedEntropy]
      rw [hlx']
      simp only [hle]
      exact eventually_lawEntropy_map_le (fun ε hε ↦ hle ε ▸ hef ε hε)
        ((measurable_truncate δ).comp hemb.measurable_invFun) (hlx' δ ▸ hxf δ hδ) hη
    · simp only [truncatedEntropy]
      rw [hle']
      simp only [hlx]
      exact eventually_lawEntropy_map_le (fun ε hε ↦ hlx ε ▸ hxf ε hε)
        ((measurable_truncate δ).comp hφ) (hle' δ ▸ hef δ hδ) hη
    · simp only [truncatedEntropy, hlx]
      exact eventually_lawEntropy_map_le (fun ε hε ↦ hlx ε ▸ hxf ε hε)
        (measurable_truncate δ) (hlx δ ▸ hxf δ hδ) hη
    · simp only [truncatedEntropy, hlx]
      exact lawEntropy_truncate_div_three_le hε (hlx ε ▸ hxf ε hε)
  refine ⟨h1, fun μ r hr hμ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro τ hτ
  filter_upwards [h1 (τ / 2) (half_pos hτ), hμ, hr.eventually (gt_mem_nhds (half_pos hτ))]
    with ε ⟨ν, hν, hν', h2⟩ h3 h4
  rw [Real.dist_eq]
  linarith [h3.2 ν hν hν']

/-- **Equation (3.6)** (`eq:3.6`) for the models (3.2): the correspondence between the first `N`
data and the first `N` values of the noise is one-to-one, because `f_α` is invertible in `e_t`
(`equation3_2`). -/
theorem equation3_6_model {n m : ℕ} (M : DynamicModel n m) {N : ℕ}
    (hM : Measurable (M.noiseEquiv N)) {x : Ω → ℕ → ℝ} (hx : Measurable x)
    (hxf : ∀ ε > 0, FiniteLawEntropy (P.map fun ω ↦ truncate ε fun t : Fin N ↦ x ω t))
    (hef : ∀ ε > 0, FiniteLawEntropy (P.map fun ω ↦ truncate ε fun t : Fin N ↦ M.noise (x ω) t))
    (hc : ¬∃ c, (fun ω (t : Fin N) ↦ x ω t) =ᵐ[P] fun _ ↦ c) {μ r : ℝ → ℝ}
    (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hμ : ∀ᶠ ε in 𝓝[>] 0,
      (0 < μ ε ∧ 0 < truncatedEntropy (μ ε) (fun ω (t : Fin N) ↦ x ω t) P) ∧
      ∀ ν > 0, 0 < truncatedEntropy ν (fun ω (t : Fin N) ↦ x ω t) P →
      |truncatedEntropy ε (fun ω (t : Fin N) ↦ M.noise (x ω) t) P /
          truncatedEntropy (μ ε) (fun ω (t : Fin N) ↦ x ω t) P - 1| ≤
        |truncatedEntropy ε (fun ω (t : Fin N) ↦ M.noise (x ω) t) P /
          truncatedEntropy ν (fun ω (t : Fin N) ↦ x ω t) P - 1| + r ε) :
    Tendsto (fun ε ↦ truncatedEntropy ε (fun ω (t : Fin N) ↦ M.noise (x ω) t) P /
      truncatedEntropy (μ ε) (fun ω (t : Fin N) ↦ x ω t) P) (𝓝[>] 0) (𝓝 1) := by
  have h1 : ∀ ω, M.noiseEquiv N (fun t : Fin N ↦ x ω t) = fun t : Fin N ↦ M.noise (x ω) t := fun ω ↦
    funext fun t ↦ M.noiseEquiv_apply N (x ω) t
  have h2 := (equation3_6 (P := P) (x := fun ω (t : Fin N) ↦ x ω t) (by fun_prop) hM
    (M.noiseEquiv N).injective hxf (by simpa only [h1] using hef) hc).2 μ r hr
  simp only [h1] at h2
  exact h2 hμ

/-- For noise and data with densities and finite entropies, one need not look for the best `μ`: with
`μ = ε` the ratio (3.6) goes to one. Both entropies grow like `N log (1/ε)`, by Rényi's theorem
(`IsRegular.tendsto_div`). -/
theorem tendsto_ratio_of_density [Nonempty ι] {e x : Ω → ι → ℝ} {g f : (ι → ℝ) → ℝ}
    (he : IsRegular e g P) (hx : IsRegular x f P) :
    Tendsto (fun ε ↦ truncatedEntropy ε e P / truncatedEntropy ε x P) (𝓝[>] 0) (𝓝 1) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 := he.tendsto_div.div hx.tendsto_div hN
  rw [div_self hN] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually_gt_atTop 0]
    with ε hε
  exact div_div_div_cancel_right₀ hε.ne' _ _

/-- The relation between (3.5) and (3.6) (`rem:ratio`):
`R_ε(e₁, …, e_N) / H_μ(x₁, …, x_N) = ∑ᵢ H_ε(eᵢ) / H_μ(x₁, …, x_N) - ρ_ε`. -/
theorem truncatedDependence_div {e : Ω → ι → ℝ} (he : Measurable e) {ε : ℝ}
    (h : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (e ω i / ε))) (x : Ω → ι → ℝ) (μ : ℝ) :
    truncatedDependence ε e P / truncatedEntropy μ x P =
      (∑ i, truncatedEntropy₁ ε (fun ω ↦ e ω i) P) / truncatedEntropy μ x P -
        truncatedEntropy ε e P / truncatedEntropy μ x P := by
  rw [(truncatedDependence_eq he h).2, sub_div]

end Rissanen1978
