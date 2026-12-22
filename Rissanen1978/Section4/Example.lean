module

public import Rissanen1978.Section4.Criterion

/-! # Minimizing in two steps, and an example

The paper minimizes the length (4.4) first over the variance, which gives (4.6), and then over the
coefficients. This file proves that the result is a local minimizer of the length in all the
parameters, computes an example with one autoregressive coefficient, and shows that neither (4.6)
nor (4.10) has a least value when a parameter may tend to zero, so that the minimizing parameters
`ξ̂` of the paper are local minimizers. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology

variable {n m : ℕ}

/-! ### Minimizing over the variance and then over the coefficients -/

/-- The parameter vector `ξ = (r̂, c)` with the best variance for the coefficients `c`. -/
noncomputable def withBestVar (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) : ParamIndex n m → ℝ :=
  fun i ↦ i.elim (varHat N x c) c

@[simp] theorem withBestVar_none (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) :
    withBestVar N x c none = varHat N x c := rfl

@[simp] theorem withBestVar_some (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) (i : Fin n ⊕ Fin m) :
    withBestVar N x c (some i) = c i := rfl

theorem withBestVar_eq_update (N : ℕ) (x : ℕ → ℝ) (ξ : ParamIndex n m → ℝ) :
    withBestVar N x (fun i ↦ ξ (some i)) =
      Function.update ξ none (varHat N x fun i ↦ ξ (some i)) := by
  ext i
  cases i <;> simp [withBestVar]

theorem continuous_withBestVar (N : ℕ) (x : ℕ → ℝ) :
    Continuous (withBestVar N x : (Fin n ⊕ Fin m → ℝ) → _) := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | none =>
    have : Continuous fun c : Fin n ⊕ Fin m → ℝ ↦ sumSq N x c / (N + 2) :=
      (contDiff_sumSq (k := 0) N x).continuous.div_const _
    exact this.congr fun c ↦ (varHat_eq N x c).symm
  | some i => exact continuous_apply i

/-- Coefficients that locally minimize the length (4.6) at the best variance, together with that
variance, locally minimize the length (4.4) in all the parameters, and conversely. This is the
two-step minimization of the paper. -/
theorem isLocalMin_totalLength_withBestVar_iff (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i) {c : Fin n ⊕ Fin m → ℝ}
    (hS : 0 < ∑ t ∈ range N, residual c x t ^ 2) :
    IsLocalMin (totalLength N x ε δ) (withBestVar N x c) ↔
      IsLocalMin (fun c ↦ totalLength N x ε δ (withBestVar N x c)) c := by
  constructor
  · intro h
    exact h.comp_continuous (continuous_withBestVar N x).continuousAt
  · intro h
    have hr : 0 < varHat N x c := by rw [varHat]; positivity
    set coef : (ParamIndex n m → ℝ) → (Fin n ⊕ Fin m → ℝ) := fun ξ i ↦ ξ (some i) with hcoef
    have hcont : Continuous coef := by fun_prop
    have h1 : ∀ᶠ ξ in 𝓝 (withBestVar N x c), totalLength N x ε δ (withBestVar N x c) ≤
        totalLength N x ε δ (withBestVar N x (coef ξ)) :=
      (hcont.continuousAt (x := withBestVar N x c)).eventually h
    have h2 : ∀ᶠ ξ in 𝓝 (withBestVar N x c), 0 < ξ none :=
      (continuous_apply none).continuousAt.eventually (lt_mem_nhds hr)
    have h3 : ∀ᶠ ξ in 𝓝 (withBestVar N x c), 0 < sumSq N x (coef ξ) :=
      ((contDiff_sumSq (k := 0) N x).continuous.comp hcont).continuousAt.eventually
        (lt_mem_nhds hS)
    filter_upwards [h1, h2, h3] with ξ e1 e2 e3
    refine e1.trans ?_
    by_cases he : ξ none = varHat N x (coef ξ)
    · rw [hcoef, withBestVar_eq_update, ← he, Function.update_eq_self]
    · have := ((equation4_5 N x hε hδ ξ e3 e2).2.2 he).le
      rwa [Function.update_eq_self, ← withBestVar_eq_update] at this

/-! ### The length (4.6) has no least value -/

/-- When there is a coefficient, the length (4.6) takes arbitrarily small values: it tends to `-∞`
as the coefficients tend to `0`, through the terms `ln |ξᵢ| / δᵢ`. The minimizing parameters of the
paper are therefore local minimizers. -/
theorem totalLength_withBestVar_not_bddBelow [Nonempty (Fin n ⊕ Fin m)] (N : ℕ) (x : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {δ : ParamIndex n m → ℝ} (hδ : ∀ i, 0 < δ i)
    (hS : 0 < ∑ t ∈ range N, residual (0 : Fin n ⊕ Fin m → ℝ) x t ^ 2) (B : ℝ) :
    ∃ c : Fin n ⊕ Fin m → ℝ, (∀ i, c i ≠ 0) ∧ totalLength N x ε δ (withBestVar N x c) < B := by
  have hr : 0 < varHat N x (0 : Fin n ⊕ Fin m → ℝ) := by rw [varHat]; positivity
  have hline : Continuous fun s : ℝ ↦ (fun _ ↦ s : Fin n ⊕ Fin m → ℝ) := by fun_prop
  have hv : Continuous (varHat N x : (Fin n ⊕ Fin m → ℝ) → ℝ) :=
    (continuous_apply none).comp (continuous_withBestVar N x)
  have h1 : Tendsto (fun s : ℝ ↦ log (varHat N x (fun _ ↦ s : Fin n ⊕ Fin m → ℝ))) (𝓝[>] 0)
      (𝓝 (log (varHat N x (0 : Fin n ⊕ Fin m → ℝ)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((continuousAt_log hr.ne').comp (hv.comp hline).continuousAt (x := (0 : ℝ))).tendsto
  have h2 : Tendsto (fun s : ℝ ↦ (N + 2) / 2 *
      (1 + log (varHat N x (fun _ ↦ s : Fin n ⊕ Fin m → ℝ))) +
      (∑ i : Fin n ⊕ Fin m, -log (δ (some i)) + N / 2 * log (2 * π / ε ^ 2) + log (1 / δ none) +
        log ((n + 1) * (m + 1))) + Fintype.card (Fin n ⊕ Fin m) * log s) (𝓝[>] 0) atBot := by
    refine Tendsto.add_atBot (((h1.const_add 1).const_mul _).add_const _) ?_
    exact tendsto_log_nhdsGT_zero.const_mul_atBot (by exact_mod_cast Fintype.card_pos)
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < sumSq N x (fun _ ↦ s : Fin n ⊕ Fin m → ℝ) :=
    nhdsWithin_le_nhds
      (((contDiff_sumSq (k := 0) N x).continuous.comp hline).continuousAt.eventually
        (lt_mem_nhds hS))
  obtain ⟨s, hs1, hs2, hs3⟩ := ((h2.eventually (eventually_lt_atBot B)).and
    (h3.and self_mem_nhdsWithin)).exists
  have hs : 0 < s := hs3
  refine ⟨fun _ ↦ s, fun _ ↦ hs.ne', ?_⟩
  have h4 := equation4_6 N x hε hδ (withBestVar N x (fun _ ↦ s : Fin n ⊕ Fin m → ℝ)) hs2
  rw [← withBestVar_eq_update] at h4
  simp only [withBestVar_some] at h4
  rw [h4]
  have h5 : ∑ i : Fin n ⊕ Fin m, log (|s| / δ (some i)) =
      ∑ i : Fin n ⊕ Fin m, -log (δ (some i)) + Fintype.card (Fin n ⊕ Fin m) * log s := by
    have h6 : ∀ i : Fin n ⊕ Fin m, log (|s| / δ (some i)) = -log (δ (some i)) + log s := fun i ↦ by
      rw [abs_of_pos hs, log_div hs.ne' (hδ _).ne']
      ring
    simp_rw [h6]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [h5]
  linarith [hs1]

/-! ### One autoregressive coefficient and two observations -/

/-- The second derivative in a coordinate of a function of that coordinate. -/
theorem partial₂_comp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (c : ι → ℝ) (i : ι) (hφ : ContDiffAt ℝ 2 φ (c i))
    (h1 : ∀ᶠ s in 𝓝 (c i), HasDerivAt φ (φ' s) s) (h2 : HasDerivAt φ' φ'' (c i)) :
    partial₂ (fun c ↦ φ (c i)) c i i = φ'' := by
  have hcd : ContDiffAt ℝ 2 (fun c : ι → ℝ ↦ φ (c i)) c :=
    ContDiffAt.comp (g := φ) (f := fun c : ι → ℝ ↦ c i) c hφ (by fun_prop)
  have hshift : Tendsto (fun s : ℝ ↦ c i + s) (𝓝 0) (𝓝 (c i)) := by
    have : ContinuousAt (fun s : ℝ ↦ c i + s) 0 := by fun_prop
    simpa [ContinuousAt] using this
  refine hcd.iteratedFDeriv_two_eq_of_hasDerivAt (g := fun s ↦ φ' (c i + s)) ?_ ?_
  · filter_upwards [hshift.eventually h1] with s hs
    have hs' : HasDerivAt φ (φ' (c i + s)) ((c + s • (Pi.single i 1 : ι → ℝ)) i) := by
      simpa using hs
    have h3 : HasFDerivAt (fun c : ι → ℝ ↦ φ (c i))
        (φ' (c i + s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
        (c + s • (Pi.single i 1 : ι → ℝ)) :=
      HasDerivAt.comp_hasFDerivAt (f := fun c : ι → ℝ ↦ c i) _ hs' (hasFDerivAt_apply i _)
    rw [h3.fderiv]
    simp
  · have h4 : HasDerivAt φ' φ'' (c i + 0) := by simpa using h2
    simpa using HasDerivAt.comp_const_add (c i) 0 h4

theorem sumSq_two (x : ℕ → ℝ) (c : Fin 1 ⊕ Fin 0 → ℝ) :
    sumSq 2 x c = x 0 ^ 2 + (x 1 + c (.inl 0) * x 0) ^ 2 := by
  rw [sumSq, sum_range_succ, sum_range_one, residual_eq, residual_eq]
  simp [lag]

/-- The second derivative of `ln r̂` for one autoregressive coefficient and two observations. -/
theorem partial₂_log_varHat_two {x : ℕ → ℝ} (hx : x 0 ≠ 0) (c : Fin 1 ⊕ Fin 0 → ℝ) :
    partial₂ (fun c ↦ log (varHat 2 x c)) c (.inl 0) (.inl 0) =
      (2 * x 0 ^ 2 * (x 0 ^ 2 + (x 1 + c (.inl 0) * x 0) ^ 2) -
        (2 * (x 1 + c (.inl 0) * x 0) * x 0) ^ 2) /
          (x 0 ^ 2 + (x 1 + c (.inl 0) * x 0) ^ 2) ^ 2 := by
  have hq : ∀ s : ℝ, 0 < x 0 ^ 2 + (x 1 + s * x 0) ^ 2 := fun s ↦ by positivity
  have hf : (fun c : Fin 1 ⊕ Fin 0 → ℝ ↦ log (varHat 2 x c)) =
      fun c ↦ (fun s ↦ log ((x 0 ^ 2 + (x 1 + s * x 0) ^ 2) / 4)) (c (.inl 0)) := by
    funext c
    rw [varHat_eq, sumSq_two]
    norm_num
  have hl : ∀ s : ℝ, HasDerivAt (fun s ↦ x 1 + s * x 0) (x 0) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).mul_const (x 0)).const_add (x 1)
  have hqd : ∀ s : ℝ, HasDerivAt (fun s ↦ x 0 ^ 2 + (x 1 + s * x 0) ^ 2)
      (2 * (x 1 + s * x 0) * x 0) s := fun s ↦ by
    simpa using ((hl s).pow 2).const_add (x 0 ^ 2)
  rw [hf]
  refine partial₂_comp_apply (φ := fun s ↦ log ((x 0 ^ 2 + (x 1 + s * x 0) ^ 2) / 4))
    (φ' := fun s ↦ 2 * (x 1 + s * x 0) * x 0 / (x 0 ^ 2 + (x 1 + s * x 0) ^ 2)) c (.inl 0) ?_ ?_ ?_
  · exact ContDiffAt.log (by fun_prop) (by have := hq (c (.inl 0)); positivity)
  · refine Eventually.of_forall fun s ↦ ?_
    refine (((hqd s).div_const 4).log (by have := hq s; positivity)).congr_deriv ?_
    field_simp
  · have h1 : HasDerivAt (fun s ↦ 2 * (x 1 + s * x 0) * x 0) (2 * x 0 * x 0) (c (.inl 0)) :=
      ((hl _).const_mul 2).mul_const (x 0)
    refine (h1.div (hqd _) (hq _).ne').congr_deriv ?_
    ring

/-- The data `x₁ = 1`, `x₂ = 3/2` of the example. -/
noncomputable def exampleData : ℕ → ℝ
  | 0 => 1
  | 1 => 3 / 2
  | _ => 0

/-- The hypotheses of the results of this section can be met: for the data `1, 3/2` and one
autoregressive coefficient, `a = -13/10` with `r̂ = 26/100` is a local minimizer of the length
(4.4), for all precisions. -/
theorem isLocalMin_totalLength_example {ε : ℝ} (hε : 0 < ε) {δ : ParamIndex 1 0 → ℝ}
    (hδ : ∀ i, 0 < δ i) :
    IsLocalMin (totalLength 2 exampleData ε δ) (withBestVar 2 exampleData fun _ ↦ -13 / 10) ∧
      varHat 2 exampleData (fun _ ↦ -13 / 10 : Fin 1 ⊕ Fin 0 → ℝ) = 26 / 100 := by
  have hq : ∀ c : Fin 1 ⊕ Fin 0 → ℝ, sumSq 2 exampleData c =
      13 / 4 + 3 * c (.inl 0) + c (.inl 0) ^ 2 := fun c ↦ by
    rw [sumSq_two]
    simp only [exampleData]
    ring
  have hq0 : ∀ c : Fin 1 ⊕ Fin 0 → ℝ, 0 < sumSq 2 exampleData c := fun c ↦ by
    rw [hq]; nlinarith [sq_nonneg (c (.inl 0) + 3 / 2)]
  refine ⟨(isLocalMin_totalLength_withBestVar_iff 2 exampleData hε hδ (hq0 _)).2 ?_, ?_⟩
  swap
  · rw [varHat_eq, hq]; norm_num
  have hL : ∀ c : Fin 1 ⊕ Fin 0 → ℝ, c (.inl 0) < 0 →
      totalLength 2 exampleData ε δ (withBestVar 2 exampleData c) =
        log (-c (.inl 0) * (13 / 4 + 3 * c (.inl 0) + c (.inl 0) ^ 2) ^ 2) +
          (2 - 2 * log 4 - log (δ (some (.inl 0))) + log (2 * π / ε ^ 2) + log (1 / δ none) +
            log 2) := by
    intro c hc
    have h4 := equation4_6 2 exampleData hε hδ (withBestVar 2 exampleData c) (hq0 _)
    rw [← withBestVar_eq_update] at h4
    simp only [withBestVar_some] at h4
    have hq1 := hq0 c
    rw [h4, varHat_eq, hq]
    rw [hq] at hq1
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, abs_of_neg hc,
      log_div (by linarith) (hδ _).ne', log_div hq1.ne' (by positivity),
      log_mul (x := -c (.inl 0)) (by linarith) (by positivity), log_pow]
    norm_num
    ring
  have h1 : ∀ᶠ c : Fin 1 ⊕ Fin 0 → ℝ in 𝓝 fun _ ↦ -13 / 10,
      c (.inl 0) ∈ Set.Ioo (-14 / 10 : ℝ) (-12 / 10) :=
    (continuous_apply (Sum.inl 0)).continuousAt.eventually
    (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [h1] with c hc
  obtain ⟨hc1, hc2⟩ := hc
  rw [hL c (by linarith), hL (fun _ ↦ -13 / 10) (by norm_num)]
  refine add_le_add_left (log_le_log (by norm_num) ?_) _
  · set a := c (.inl 0)
    have h2 : -a * (13 / 4 + 3 * a + a ^ 2) ^ 2 -
        -(-13 / 10) * (13 / 4 + 3 * (-13 / 10) + (-13 / 10) ^ 2) ^ 2 =
        (a + 13 / 10) ^ 2 * (-a ^ 3 - 17 / 5 * a ^ 2 - 497 / 100 * a - 104 / 125) := by
      ring
    have h3 : 0 ≤ -a ^ 3 - 17 / 5 * a ^ 2 - 497 / 100 * a - 104 / 125 := by
      nlinarith [sq_nonneg (a + 13 / 10)]
    nlinarith [mul_nonneg (sq_nonneg (a + 13 / 10)) h3]

/-- In the example `ξ̂₁² / δ̂₁² = 1 / 2`: the optimum precision (4.9) can exceed the parameter, the
case in which the paper writes the parameter as `0` and drops its term from (4.10). -/
theorem example_ratio_lt_one :
    |(-13 / 10 : ℝ)| /
      optPrecision 2 exampleData (fun _ ↦ -13 / 10 : Fin 1 ⊕ Fin 0 → ℝ) (some (.inl 0)) < 1 := by
  have h : partial₂ (fun c ↦ log (varHat 2 exampleData c))
      (fun _ ↦ -13 / 10 : Fin 1 ⊕ Fin 0 → ℝ) (.inl 0) (.inl 0) = 300 / 169 := by
    rw [partial₂_log_varHat_two (by simp [exampleData])]
    simp only [exampleData]
    norm_num
  rw [optPrecision, h, div_lt_one (by positivity)]
  refine lt_sqrt_of_sq_lt ?_
  rw [sq_abs]
  norm_num

/-- The criterion (4.10), as a function of all the parameters, has no least value either: for the
data `1, 0` and one autoregressive coefficient it takes arbitrarily small values at coefficients
that tend to `0`. -/
theorem criterionU_not_bddBelow (B : ℝ) :
    ∃ a : ℝ, 0 < a ∧ (0 < partial₂ (fun c ↦ log (varHat 2 (fun t ↦ if t = 0 then 1 else 0) c))
        (fun _ ↦ a : Fin 1 ⊕ Fin 0 → ℝ) (.inl 0) (.inl 0)) ∧
      criterionU 2 (fun t ↦ if t = 0 then 1 else 0) (fun _ ↦ a : Fin 1 ⊕ Fin 0 → ℝ) < B := by
  set x : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 0 with hx
  have hp : ∀ a : ℝ, partial₂ (fun c ↦ log (varHat 2 x c))
      (fun _ ↦ a : Fin 1 ⊕ Fin 0 → ℝ) (.inl 0) (.inl 0) =
      (2 * (1 + a ^ 2) - (2 * a) ^ 2) / (1 + a ^ 2) ^ 2 := fun a ↦ by
    rw [partial₂_log_varHat_two (by simp [hx])]
    simp [hx]
  have hv : ∀ a : ℝ, varHat 2 x (fun _ ↦ a : Fin 1 ⊕ Fin 0 → ℝ) = (1 + a ^ 2) / 4 := fun a ↦ by
    rw [varHat_eq, sumSq_two]
    simp only [hx]
    norm_num
  set K : ℝ := 2 * log (1 / 2) + 2 * log 2 + 2 * log 4 + 2 * log 2 with hK
  obtain ⟨a, ⟨ha1, ha2⟩, ha0⟩ := ((tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot ((B - K) / 2))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
        self_mem_nhdsWithin |>.exists
  replace ha0 : 0 < a := ha0
  replace ha2 : a < 1 / 2 := ha2
  have ha3 : a ^ 2 < 1 / 4 := by nlinarith
  have hp1 : 0 < 2 * (1 + a ^ 2) - (2 * a) ^ 2 := by nlinarith
  refine ⟨a, ha0, by rw [hp]; positivity, ?_⟩
  rw [criterionU, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, hp, hv]
  have h1 : log ((1 + a ^ 2) / 4) ≤ log (1 / 2) := log_le_log (by positivity) (by linarith)
  have h2 : log (a ^ 2 * ((2 * (1 + a ^ 2) - (2 * a) ^ 2) / (1 + a ^ 2) ^ 2)) ≤
      2 * log a + log 2 := by
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a ^ 2), sq_nonneg a]
  have h3 : 0 < log 2 := log_pos (by norm_num)
  norm_num at h1 h2 ⊢
  norm_num at hK
  nlinarith

end Rissanen1978
