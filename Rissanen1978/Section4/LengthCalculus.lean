module

public import Rissanen1978.Section4.Residual
public import Rissanen1978.Basic.Analysis.SecondOrderTaylor

/-! # Derivatives of the length (4.4)

Where the variance `ξ₀` is positive and the coefficients `ξᵢ` do not vanish, the length (4.4) is, up
to a constant, `(N + 2) / 2 * ln ξ₀ + S(ξ₁, …) / (2 ξ₀) + ∑ᵢ ln |ξᵢ|`, with `S` the sum of the
squares `e_t²`. This module computes its first and second derivatives, and those of `ln S`. -/

@[expose] public section

namespace Rissanen1978

open Real Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `M / 2 * ln ξ₀ + S(ξ₁, …) / (2 ξ₀) + ∑ᵢ ln |ξᵢ| + K`, the form of the length (4.4). -/
noncomputable def lengthForm (M K : ℝ) (S : (ι → ℝ) → ℝ) (ξ : Option ι → ℝ) : ℝ :=
  M / 2 * log (ξ none) + S (fun i ↦ ξ (some i)) / (2 * ξ none) + ∑ i, log (ξ (some i)) + K

/-- The derivative of `lengthForm` at `ξ` in the direction `v`. -/
noncomputable def lengthGrad (M : ℝ) (S : (ι → ℝ) → ℝ) (ξ v : Option ι → ℝ) : ℝ :=
  M / 2 * (v none / ξ none) + (fderiv ℝ S (fun i ↦ ξ (some i)) (fun i ↦ v (some i)) / (2 * ξ none) -
    S (fun i ↦ ξ (some i)) * v none / (2 * ξ none ^ 2)) + ∑ i, v (some i) / ξ (some i)

section

variable {M K : ℝ} {S : (ι → ℝ) → ℝ} {ξ : Option ι → ℝ}

theorem contDiffAt_lengthForm {k : ℕ∞} (hS : ContDiff ℝ k S) (h0 : ξ none ≠ 0)
    (hi : ∀ i, ξ (some i) ≠ 0) : ContDiffAt ℝ k (lengthForm M K S) ξ := by
  unfold lengthForm
  have h1 : ContDiffAt ℝ k (fun ζ : Option ι → ℝ ↦ S fun i ↦ ζ (some i)) ξ :=
    (hS.comp (by fun_prop : ContDiff ℝ k fun ζ : Option ι → ℝ ↦ fun i ↦ ζ (some i))).contDiffAt
  have h2 : ∀ j : Option ι, ContDiffAt ℝ k (fun ζ : Option ι → ℝ ↦ ζ j) ξ := fun j ↦ by fun_prop
  refine (((contDiffAt_const.mul ((h2 none).log h0)).add (h1.div (contDiffAt_const.mul (h2 none))
    (by positivity))).add (ContDiffAt.sum fun i _ ↦ (h2 (some i)).log (hi i))).add contDiffAt_const

omit [Fintype ι] in
private theorem hasDerivAt_line (j : Option ι) (ξ v : Option ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (ξ + t • v) j) (v j) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (ξ j)

omit [Fintype ι] in
private theorem hasDerivAt_lineSome (ξ v : Option ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ fun i ↦ (ξ + t • v) (some i)) (fun i ↦ v (some i)) 0 :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_line (some i) ξ v

theorem fderiv_lengthForm (hS : ContDiff ℝ 1 S) (h0 : ξ none ≠ 0) (hi : ∀ i, ξ (some i) ≠ 0)
    (v : Option ι → ℝ) : fderiv ℝ (lengthForm M K S) ξ v = lengthGrad M S ξ v := by
  have hd : DifferentiableAt ℝ (lengthForm M K S) ξ :=
    (contDiffAt_lengthForm (k := 1) hS h0 hi).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 :=
    hasDerivAt_pi.2 fun j ↦ hasDerivAt_line j ξ v
  have h1 : HasDerivAt (fun t : ℝ ↦ lengthForm M K S (ξ + t • v))
      (fderiv ℝ (lengthForm M K S) ξ v) 0 := by
    have : HasFDerivAt (lengthForm M K S) (fderiv ℝ (lengthForm M K S) ξ) (ξ + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hl
  have hS' : HasDerivAt (fun t : ℝ ↦ S fun i ↦ (ξ + t • v) (some i))
      (fderiv ℝ S (fun i ↦ ξ (some i)) fun i ↦ v (some i)) 0 := by
    have : HasFDerivAt S (fderiv ℝ S fun i ↦ ξ (some i)) (fun i ↦ (ξ + (0 : ℝ) • v) (some i)) := by
      simpa using (hS.differentiable (by norm_num) (fun i ↦ ξ (some i))).hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) (hasDerivAt_lineSome ξ v)
  have h2 := ((((hasDerivAt_line none ξ v).log (by simpa using h0)).const_mul (M / 2)).add
    (hS'.div ((hasDerivAt_line none ξ v).const_mul 2) (by simpa using h0))).add
    (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ (hasDerivAt_line (some i) ξ v).log
      (by simpa using hi i))
  have h3 := h1.unique (h2.add_const K)
  rw [h3, lengthGrad]
  simp
  field_simp

/-- The second derivative of `lengthForm`. -/
theorem iteratedFDeriv_two_lengthForm (hS : ContDiff ℝ 2 S) (h0 : ξ none ≠ 0)
    (hi : ∀ i, ξ (some i) ≠ 0) (u v : Option ι → ℝ) :
    iteratedFDeriv ℝ 2 (lengthForm M K S) ξ ![u, v] =
      S (fun i ↦ ξ (some i)) * (u none * v none) / ξ none ^ 3 -
        M / 2 * (u none * v none) / ξ none ^ 2 +
      iteratedFDeriv ℝ 2 S (fun i ↦ ξ (some i)) ![fun i ↦ u (some i), fun i ↦ v (some i)] /
        (2 * ξ none) -
      (fderiv ℝ S (fun i ↦ ξ (some i)) (fun i ↦ u (some i)) * v none +
        fderiv ℝ S (fun i ↦ ξ (some i)) (fun i ↦ v (some i)) * u none) / (2 * ξ none ^ 2) -
      ∑ i, u (some i) * v (some i) / ξ (some i) ^ 2 := by
  have hl : Tendsto (fun s : ℝ ↦ ξ + s • u) (𝓝 0) (𝓝 ξ) := by
    have : Continuous fun s : ℝ ↦ ξ + s • u := by fun_prop
    simpa using this.tendsto 0
  have hopen : ∀ᶠ ζ in 𝓝 ξ, ζ none ≠ 0 ∧ ∀ i, ζ (some i) ≠ 0 := by
    refine Filter.Eventually.and ?_ (eventually_all.2 fun i ↦ ?_)
    · exact (continuous_apply none).continuousAt.eventually_ne h0
    · exact (continuous_apply (some i)).continuousAt.eventually_ne (hi i)
  refine (contDiffAt_lengthForm (k := 2) hS h0 hi).iteratedFDeriv_two_eq_of_hasDerivAt
    (g := fun s ↦ lengthGrad M S (ξ + s • u) v)
    ((hl.eventually hopen).mono fun s hs ↦
      fderiv_lengthForm (hS.of_le (by norm_num)) hs.1 hs.2 v) ?_
  set c : ι → ℝ := fun i ↦ ξ (some i) with hc
  set u' : ι → ℝ := fun i ↦ u (some i) with hu'
  set v' : ι → ℝ := fun i ↦ v (some i) with hv'
  have hls := hasDerivAt_lineSome ξ u
  have hSu : HasDerivAt (fun s : ℝ ↦ S fun i ↦ (ξ + s • u) (some i)) (fderiv ℝ S c u') 0 := by
    have : HasFDerivAt S (fderiv ℝ S c) (fun i ↦ (ξ + (0 : ℝ) • u) (some i)) := by
      simpa using (hS.differentiable (by norm_num) c).hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hls
  have hDS : HasDerivAt (fun s : ℝ ↦ fderiv ℝ S (fun i ↦ (ξ + s • u) (some i)) v')
      (iteratedFDeriv ℝ 2 S c ![u', v']) 0 := by
    have hd : Differentiable ℝ (fderiv ℝ S) :=
      (hS.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have h1 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) c)
        (fun i ↦ (ξ + (0 : ℝ) • u) (some i)) := by simpa using (hd c).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hls
    have h3 := (ContinuousLinearMap.apply ℝ ℝ v').hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    rw [iteratedFDeriv_two_apply]
    exact h3
  have h0' : (ξ + (0 : ℝ) • u) none ≠ 0 := by simpa using h0
  have hn := hasDerivAt_line none ξ u
  have key := ((((hasDerivAt_const (0 : ℝ) (v none)).div hn h0').const_mul (M / 2)).add
    ((hDS.div (hn.const_mul 2) (by simpa using h0)).sub ((hSu.mul_const (v none)).div
      ((hn.pow 2).const_mul 2) (by simpa using h0)))).add
    (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
      (hasDerivAt_const (0 : ℝ) (v (some i))).div (hasDerivAt_line (some i) ξ u)
      (by simpa using hi i))
  refine key.congr_deriv ?_
  simp only [Pi.pow_apply, zero_smul, add_zero, zero_mul, zero_sub, ← hc]
  have hs : ∑ i, -(v (some i) * u (some i)) / ξ (some i) ^ 2 =
      -∑ i, u (some i) * v (some i) / ξ (some i) ^ 2 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hs]
  push_cast
  field_simp
  ring

/-- The second derivative of `ln S`. -/
theorem iteratedFDeriv_two_log (hS : ContDiff ℝ 2 S) {c : ι → ℝ} (hc : S c ≠ 0) (u v : ι → ℝ) :
    iteratedFDeriv ℝ 2 (fun c ↦ log (S c)) c ![u, v] =
      iteratedFDeriv ℝ 2 S c ![u, v] / S c - fderiv ℝ S c u * fderiv ℝ S c v / S c ^ 2 := by
  have hl : Tendsto (fun s : ℝ ↦ c + s • u) (𝓝 0) (𝓝 c) := by
    have : Continuous fun s : ℝ ↦ c + s • u := by fun_prop
    simpa using this.tendsto 0
  have hdS : Differentiable ℝ S := hS.differentiable (by norm_num)
  have hls : HasDerivAt (fun s : ℝ ↦ c + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add c
  refine (hS.contDiffAt.log hc).iteratedFDeriv_two_eq_of_hasDerivAt
    (g := fun s ↦ (S (c + s • u))⁻¹ * fderiv ℝ S (c + s • u) v) ?_ ?_
  · filter_upwards [hl.eventually (hS.continuous.continuousAt.eventually_ne hc)] with s hs
    rw [((hdS _).hasFDerivAt.log hs).fderiv]
    simp
  · have hSu : HasDerivAt (fun s : ℝ ↦ S (c + s • u)) (fderiv ℝ S c u) 0 := by
      have : HasFDerivAt S (fderiv ℝ S c) (c + (0 : ℝ) • u) := by simpa using (hdS c).hasFDerivAt
      exact this.comp_hasDerivAt (0 : ℝ) hls
    have hDS : HasDerivAt (fun s : ℝ ↦ fderiv ℝ S (c + s • u) v) (iteratedFDeriv ℝ 2 S c ![u, v])
        0 := by
      have hd : Differentiable ℝ (fderiv ℝ S) :=
        (hS.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      have h1 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) c) (c + (0 : ℝ) • u) := by
        simpa using (hd c).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (0 : ℝ) hls
      have h3 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      rw [iteratedFDeriv_two_apply]
      exact h3
    refine ((hSu.fun_inv (by simpa using hc)).mul hDS).congr_deriv ?_
    simp
    field_simp
    ring

end

end Rissanen1978
