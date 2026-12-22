module

public import Mathlib

/-! # The second-order Taylor expansion at a critical point

For a function `f` on a normed space, three times continuously differentiable at a critical point
`x`, `f (x + h) = f x + 1/2 * D²f(x)(h, h) + O(‖h‖³)`. At a local minimum the second derivative is
nonnegative in every direction. -/

@[expose] public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative of `f` at `x`, applied to `u` and `v`, is the derivative in the direction
`u` of the derivative of `f` in the direction `v`. -/
theorem ContDiffAt.iteratedFDeriv_two_eq_of_hasDerivAt {f : E → ℝ} {x u v : E}
    (hf : ContDiffAt ℝ 2 f x) {g : ℝ → ℝ} {g' : ℝ}
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ f (x + s • u) v = g s) (hg' : HasDerivAt g g' 0) :
    iteratedFDeriv ℝ 2 f x ![u, v] = g' := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • u)) (fderiv ℝ (fderiv ℝ f) x u) 0 := by
    have : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • u) := by
      simpa using h1.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hl
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • u) v) (fderiv ℝ (fderiv ℝ f) x u v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
  exact h3.unique (hg'.congr_of_eventuallyEq hg)

/-- **Taylor's theorem to the second order at a critical point.** -/
theorem ContDiffAt.exists_abs_sub_le_of_fderiv_eq_zero {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (h0 : fderiv ℝ f x = 0) :
    ∃ C > 0, ∃ η > 0, ∀ h : E, ‖h‖ ≤ η →
      |f (x + h) - (f x + 1 / 2 * iteratedFDeriv ℝ 2 f x ![h, h])| ≤ C * ‖h‖ ^ 3 := by
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := hf1.fderiv_right (by norm_num)
  obtain ⟨K, s, hs, hK⟩ := hf2.exists_lipschitzOnWith
  have e1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have e2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf1.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and hs))
  set B := fderiv ℝ (fderiv ℝ f) x with hB
  have hsymm : ∀ u v, B u v = B v u := fun u v ↦
    (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; norm_num)) u v
  refine ⟨K + 1, by positivity, η / 2, by positivity, fun h hh ↦ ?_⟩
  have hsub : Metric.closedBall x ‖h‖ ⊆ Metric.ball x η :=
    Metric.closedBall_subset_ball (by linarith)
  have hxs : x ∈ s := (hball x (Metric.mem_ball_self hη)).2.2
  have hG : ∀ y ∈ Metric.closedBall x ‖h‖, ‖fderiv ℝ f y - B (y - x)‖ ≤ K * ‖h‖ * ‖h‖ := by
    intro y hy
    have hd : ∀ z ∈ Metric.closedBall x ‖h‖, HasFDerivWithinAt
        (fun z ↦ fderiv ℝ f z - B (z - x)) (fderiv ℝ (fderiv ℝ f) z - B)
        (Metric.closedBall x ‖h‖) z := fun z hz ↦ by
      have h1 := ((hball z (hsub hz)).2.1).hasFDerivAt
      have h2 : HasFDerivAt (fun z ↦ B (z - x)) B z :=
        (B.hasFDerivAt (x := z - x)).comp z ((hasFDerivAt_id z).sub_const x)
      exact (h1.sub h2).hasFDerivWithinAt
    have hb : ∀ z ∈ Metric.closedBall x ‖h‖, ‖fderiv ℝ (fderiv ℝ f) z - B‖ ≤ K * ‖h‖ :=
      fun z hz ↦ by
        have := hK.dist_le_mul z (hball z (hsub hz)).2.2 x hxs
        rw [dist_eq_norm] at this
        exact this.trans (by gcongr; exact hz)
    have := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
      (Metric.mem_closedBall_self (norm_nonneg _)) hy
    simp only [h0, sub_self, map_zero, sub_zero] at this
    refine this.trans ?_
    gcongr
    simpa [dist_eq_norm] using hy
  have hd : ∀ z ∈ Metric.closedBall x ‖h‖, HasFDerivWithinAt
      (fun z ↦ f z - 1 / 2 * B (z - x) (z - x)) (fderiv ℝ f z - B (z - x))
      (Metric.closedBall x ‖h‖) z := fun z hz ↦ by
    have h1 := (hball z (hsub hz)).1.hasFDerivAt
    have hid : HasFDerivAt (fun z ↦ z - x) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).sub_const x
    have h2 : HasFDerivAt (fun z ↦ 1 / 2 * B (z - x) (z - x)) (B (z - x)) z := by
      have h3 : HasFDerivAt (fun z ↦ B (z - x)) B z := (B.hasFDerivAt (x := z - x)).comp z hid
      refine ((h3.clm_apply hid).const_mul (1 / 2)).congr_fderiv ?_
      ext v
      have := hsymm v (z - x)
      simp only [map_sub, sub_apply] at this
      simp
      linarith
    exact (h1.sub h2).hasFDerivWithinAt
  have := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hG
    (Metric.mem_closedBall_self (norm_nonneg _)) (y := x + h) (by simp [dist_eq_norm])
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hB]
  simp only [add_sub_cancel_left, sub_self, map_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
  calc |f (x + h) - (f x + 1 / 2 * B h h)| = |f (x + h) - 1 / 2 * B h h - f x| := by congr 1; ring
    _ ≤ K * ‖h‖ * ‖h‖ * ‖h‖ := this
    _ ≤ (K + 1) * ‖h‖ ^ 3 := by nlinarith [norm_nonneg h, pow_nonneg (norm_nonneg h) 3]

/-- At a local minimum the second derivative is nonnegative in every direction. -/
theorem IsLocalMin.iteratedFDeriv_two_nonneg {f : E → ℝ} {x : E} (h : IsLocalMin f x)
    (hf : ContDiffAt ℝ 3 f x) (v : E) : 0 ≤ iteratedFDeriv ℝ 2 f x ![v, v] := by
  obtain ⟨C, hC, η, hη, hT⟩ := hf.exists_abs_sub_le_of_fderiv_eq_zero h.fderiv_eq_zero
  by_contra hneg
  push Not at hneg
  set q := iteratedFDeriv ℝ 2 f x ![v, v] with hq
  have hsm : ∀ t : ℝ, iteratedFDeriv ℝ 2 f x ![t • v, t • v] = t ^ 2 * q := fun t ↦ by
    rw [hq, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp
    ring
  have hl : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    simpa using this.tendsto 0
  have hl' : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ ‖t • v‖ := by fun_prop
    simpa using this.tendsto 0
  have hc : Tendsto (fun t : ℝ ↦ 1 / 2 * q + C * (|t| * ‖v‖ ^ 3)) (𝓝 0) (𝓝 (1 / 2 * q)) := by
    have : Continuous fun t : ℝ ↦ 1 / 2 * q + C * (|t| * ‖v‖ ^ 3) := by fun_prop
    simpa using this.tendsto 0
  have ev := (hl.eventually h).and ((hl'.eventually (ge_mem_nhds hη)).and
    (hc.eventually (gt_mem_nhds (show 1 / 2 * q < 0 by linarith))))
  obtain ⟨t, ⟨h1, h2, h3⟩, ht⟩ :=
    ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht
  have h4 := (abs_le.1 (hT _ h2)).2
  rw [hsm, norm_smul, Real.norm_eq_abs] at h4
  have h5 : t ^ 2 * (1 / 2 * q + C * (|t| * ‖v‖ ^ 3)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) h3
  have h6 : C * (|t| * ‖v‖) ^ 3 = t ^ 2 * (C * (|t| * ‖v‖ ^ 3)) := by
    rw [abs_of_pos ht0]; ring
  linarith
