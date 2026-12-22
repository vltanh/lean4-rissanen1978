module

public import Rissanen1978.Section4.Residual

/-! # Dynamic models

The models (3.2), `x_t = f_α(x_{t-1}, …, x_{t-n}, e_t, …, e_{t-m})` with `x_i = e_i = 0` before the
first observation, where `f_α` is invertible in `e_t`. Such a model is a one-to-one correspondence
between the data `x` and the noise `e`, so that to describe the data it is enough to describe the noise
and the model. The linear models (4.1) are of this type. For them, and for every model in which `x_t`
is `e_t` plus a function of the past, the correspondence preserves volumes. -/

@[expose] public section

namespace Rissanen1978

open Real MeasureTheory

variable {n m : ℕ}

/-- A model (3.2), `x_t = f_α(x_{t-1}, …, x_{t-n}, e_t, e_{t-1}, …, e_{t-m})`: for all past values, `f_α`
is an invertible function of `e_t`. -/
structure DynamicModel (n m : ℕ) where
  /-- The function `f_α`, as a function of `e_t` for given `x_{t-1}, …, x_{t-n}` and
  `e_{t-1}, …, e_{t-m}`. -/
  f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ ≃ ℝ

namespace DynamicModel

/-- The noise `e` that the model assigns to the data `x`, computed recursively by solving (3.2) for
`e_t`. -/
noncomputable def noise (M : DynamicModel n m) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  (M.f (fun i ↦ lag x t i)
    fun j ↦ if _h : (j : ℕ) < t then noise M x (t - 1 - j) else 0).symm (x t)
termination_by t

/-- The data `x` that the model produces from the noise `e`, computed recursively by (3.2). -/
noncomputable def output (M : DynamicModel n m) (e : ℕ → ℝ) (t : ℕ) : ℝ :=
  M.f (fun i ↦ if _h : (i : ℕ) < t then output M e (t - 1 - i) else 0) (fun j ↦ lag e t j) (e t)
termination_by t

variable (M : DynamicModel n m)

theorem noise_eq (x : ℕ → ℝ) (t : ℕ) :
    M.noise x t = (M.f (fun i ↦ lag x t i) fun j ↦ lag (M.noise x) t j).symm (x t) := by
  rw [noise]
  simp only [lag, dite_eq_ite]

theorem output_eq (e : ℕ → ℝ) (t : ℕ) :
    M.output e t = M.f (fun i ↦ lag (M.output e) t i) (fun j ↦ lag e t j) (e t) := by
  rw [output]
  simp only [lag, dite_eq_ite]

theorem _root_.Rissanen1978.lag_congr {y z : ℕ → ℝ} {t : ℕ} (h : ∀ s < t, y s = z s) (i : ℕ) :
    lag y t i = lag z t i := by
  unfold lag
  split_ifs with hi
  · exact h _ (by omega)
  · rfl

theorem _root_.Rissanen1978.measurable_lag {α : Type*} [MeasurableSpace α] {y : α → ℕ → ℝ} {t : ℕ}
    (h : ∀ s < t, Measurable fun a ↦ y a s) (i : ℕ) : Measurable fun a ↦ lag (y a) t i := by
  unfold lag
  split_ifs with hi
  · exact h _ (by omega)
  · exact measurable_const

/-- **Equation (3.2)** (`eq:3.2`). For an invertible `f_α`, the equations
`x_t = f_α(x_{t-1}, …, x_{t-n}, e_t, …, e_{t-m})`, with `x_i = e_i = 0` before the first observation,
have exactly one solution `e` for given data `x`, and exactly one solution `x` for given noise `e`. -/
theorem _root_.Rissanen1978.equation3_2 (x e : ℕ → ℝ) :
    ((∀ t, x t = M.f (fun i ↦ lag x t i) (fun j ↦ lag e t j) (e t)) ↔ e = M.noise x) ∧
      ((∀ t, x t = M.f (fun i ↦ lag x t i) (fun j ↦ lag e t j) (e t)) ↔ x = M.output e) := by
  refine ⟨⟨fun h ↦ funext fun t ↦ ?_, ?_⟩, ⟨fun h ↦ funext fun t ↦ ?_, ?_⟩⟩
  · induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [noise_eq, Equiv.eq_symm_apply, ← funext fun j : Fin m ↦ lag_congr ih j]
      exact (h t).symm
  · rintro rfl t
    conv_rhs => rw [noise_eq, Equiv.apply_symm_apply]
  · induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [output_eq, ← funext fun i : Fin n ↦ lag_congr ih i]
      exact h t
  · rintro rfl t
    exact output_eq M e t

theorem output_noise (x : ℕ → ℝ) : M.output (M.noise x) = x :=
  ((equation3_2 M x (M.noise x)).2.1 ((equation3_2 M x _).1.2 rfl)).symm

theorem noise_output (e : ℕ → ℝ) : M.noise (M.output e) = e :=
  ((equation3_2 M (M.output e) e).1.1 ((equation3_2 M _ e).2.2 rfl)).symm

/-- The value `e_t` depends only on `x₁, …, x_t`. -/
theorem noise_congr {x y : ℕ → ℝ} {t : ℕ} (h : ∀ s ≤ t, x s = y s) : M.noise x t = M.noise y t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [noise_eq, noise_eq, h t le_rfl, funext fun i : Fin n ↦ lag_congr (fun s hs ↦ h s hs.le) i,
      funext fun j : Fin m ↦
        lag_congr (fun s hs ↦ ih s hs fun r hr ↦ h r (hr.trans hs.le)) j]

theorem output_congr {x y : ℕ → ℝ} {t : ℕ} (h : ∀ s ≤ t, x s = y s) :
    M.output x t = M.output y t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [output_eq, output_eq, h t le_rfl, funext fun j : Fin m ↦ lag_congr (fun s hs ↦ h s hs.le) j,
      funext fun i : Fin n ↦
        lag_congr (fun s hs ↦ ih s hs fun r hr ↦ h r (hr.trans hs.le)) i]

/-! ### The linear models -/

/-- The linear model (4.1) as a model of the type (3.2):
`x_t = e_t + b₁ e_{t-1} + ⋯ + b_m e_{t-m} - a₁ x_{t-1} - ⋯ - aₙ x_{t-n}`. -/
noncomputable def linear (c : Fin n ⊕ Fin m → ℝ) : DynamicModel n m where
  f y z := Equiv.addRight (∑ j, c (.inr j) * z j - ∑ i, c (.inl i) * y i)

theorem noise_linear (c : Fin n ⊕ Fin m → ℝ) (x : ℕ → ℝ) : (linear c).noise x = residual c x := by
  refine (equation4_1 c x _).1 fun t ↦ ?_
  have h := ((equation3_2 (linear c) x _).1.2 rfl) t
  have h1 : ∀ y z u, (linear c).f y z u = u + (∑ j, c (.inr j) * z j - ∑ i, c (.inl i) * y i) :=
    fun _ _ _ ↦ rfl
  rw [h1] at h
  linarith

/-! ### Volumes -/

/-- The model preserves volumes: `f_α` is jointly measurable in its arguments, and it preserves
lengths as a function of `e_t`. This is the case when `x_t = e_t + g(x_{t-1}, …, e_{t-m})`. -/
structure VolumePreserving : Prop where
  measurable : Measurable fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ ↦ (M.f p.1.1 p.1.2).symm p.2
  measurePreserving : ∀ y z, MeasurePreserving (M.f y z).symm

/-- The models in which `x_t` is `e_t` plus a function of the past preserve volumes. -/
theorem volumePreserving_of_add {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : Measurable fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2)
    (hM : ∀ y z u, M.f y z u = u + g y z) : M.VolumePreserving := by
  have h : ∀ y z x, (M.f y z).symm x = x - g y z := fun y z x ↦ by
    rw [Equiv.symm_apply_eq, hM]; ring
  constructor
  · simp only [h]
    exact measurable_snd.sub (hg.comp measurable_fst)
  · intro y z
    rw [show ((M.f y z).symm : ℝ → ℝ) = fun x ↦ x - g y z from funext (h y z)]
    exact measurePreserving_sub_right volume (g y z)

theorem volumePreserving_linear (c : Fin n ⊕ Fin m → ℝ) : (linear c).VolumePreserving :=
  volumePreserving_of_add _ (g := fun y z ↦ ∑ j, c (.inr j) * z j - ∑ i, c (.inl i) * y i)
    (by fun_prop) fun _ _ _ ↦ rfl

/-- The first `N` terms of a sequence, continued by zeros. -/
noncomputable def padded {N : ℕ} (x : Fin N → ℝ) (t : ℕ) : ℝ :=
  if h : t < N then x ⟨t, h⟩ else 0

theorem padded_apply {N : ℕ} (x : Fin N → ℝ) (t : Fin N) : padded x t = x t := by
  simp [padded]

theorem padded_restrict {N : ℕ} (x : ℕ → ℝ) {t : ℕ} (ht : t < N) :
    padded (fun s : Fin N ↦ x s) t = x t := by
  simp [padded, ht]

theorem measurable_padded {N : ℕ} (t : ℕ) : Measurable fun x : Fin N → ℝ ↦ padded x t := by
  unfold padded
  split_ifs <;> fun_prop

variable {M}

theorem VolumePreserving.measurable_noise (hM : M.VolumePreserving) (t : ℕ) :
    Measurable fun x : ℕ → ℝ ↦ M.noise x t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    simp only [noise_eq]
    have h : Measurable fun x : ℕ → ℝ ↦
        (((fun i : Fin n ↦ lag x t i), fun j : Fin m ↦ lag (M.noise x) t j), x t) :=
      ((Measurable.of_eval fun i ↦ measurable_lag (fun s _ ↦ measurable_pi_apply s) _).prodMk
        (Measurable.of_eval fun j ↦ measurable_lag ih _)).prodMk (measurable_pi_apply t)
    exact hM.measurable.comp h

variable (M)

/-- The correspondence between the first `N` data and the first `N` values of the noise. -/
noncomputable def noiseEquiv (N : ℕ) : (Fin N → ℝ) ≃ (Fin N → ℝ) where
  toFun x t := M.noise (padded x) t
  invFun e t := M.output (padded e) t
  left_inv x := by
    funext t
    calc M.output (padded fun s : Fin N ↦ M.noise (padded x) s) t
        = M.output (M.noise (padded x)) t :=
          M.output_congr fun s hs ↦ padded_restrict _ (hs.trans_lt t.2)
      _ = x t := by rw [output_noise, padded_apply]
  right_inv e := by
    funext t
    calc M.noise (padded fun s : Fin N ↦ M.output (padded e) s) t
        = M.noise (M.output (padded e)) t :=
          M.noise_congr fun s hs ↦ padded_restrict _ (hs.trans_lt t.2)
      _ = e t := by rw [noise_output, padded_apply]

theorem noiseEquiv_apply (N : ℕ) (x : ℕ → ℝ) (t : Fin N) :
    M.noiseEquiv N (fun s ↦ x s) t = M.noise x t :=
  M.noise_congr fun _ hs ↦ padded_restrict _ (hs.trans_lt t.2)

variable {M}

theorem VolumePreserving.measurable_noiseEquiv (hM : M.VolumePreserving) (N : ℕ) :
    Measurable (M.noiseEquiv N) :=
  Measurable.of_eval fun t ↦ (hM.measurable_noise t).comp (Measurable.of_eval measurable_padded)

/-- In a model that preserves volumes, the correspondence between `(x₁, …, x_N)` and `(e₁, …, e_N)`
preserves the volume of `ℝ^N`: each `e_t` is a length preserving function of `x_t` for given
`x₁, …, x_{t-1}`. -/
theorem VolumePreserving.measurePreserving_noiseEquiv (hM : M.VolumePreserving) (N : ℕ) :
    MeasurePreserving (M.noiseEquiv N) := by
  induction N with
  | zero =>
    have : (M.noiseEquiv 0 : (Fin 0 → ℝ) → Fin 0 → ℝ) = id := funext fun _ ↦ Subsingleton.elim _ _
    rw [this]
    exact MeasurePreserving.id _
  | succ N ih =>
    set σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N) with hσ
    have hσm : MeasurePreserving σ := volume_preserving_piFinSuccAbove _ _
    set G : (Fin N → ℝ) → ℝ → ℝ := fun y ↦ (M.f (fun i ↦ lag (padded y) N i)
      fun j ↦ lag (padded (M.noiseEquiv N y)) N j).symm with hG
    have hGm : Measurable fun p : (Fin N → ℝ) × ℝ ↦ G p.1 p.2 := by
      have h : Measurable fun p : (Fin N → ℝ) × ℝ ↦ (((fun i : Fin n ↦ lag (padded p.1) N i),
          fun j : Fin m ↦ lag (padded (M.noiseEquiv N p.1)) N j), p.2) :=
        ((Measurable.of_eval fun i ↦ measurable_lag
          (fun s _ ↦ (measurable_padded s).comp measurable_fst) _).prodMk
          (Measurable.of_eval fun j ↦ measurable_lag (fun s _ ↦ (measurable_padded s).comp
            ((hM.measurable_noiseEquiv N).comp measurable_fst)) _)).prodMk measurable_snd
      exact hM.measurable.comp h
    have h1 : MeasurePreserving (fun p : (Fin N → ℝ) × ℝ ↦ (M.noiseEquiv N p.1, G p.1 p.2))
        (volume.prod volume) (volume.prod volume) :=
      ih.skew_product hGm (ae_of_all _ fun y ↦ (hM.measurePreserving _ _).map_eq)
    have h2 : MeasurePreserving (fun p : ℝ × (Fin N → ℝ) ↦ (G p.2 p.1, M.noiseEquiv N p.2))
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (h1.comp Measure.measurePreserving_swap)
    have h3 := (hσm.symm σ).comp (h2.comp hσm)
    have hσ1 : ∀ w, (σ w).1 = w (Fin.last N) := fun w ↦ rfl
    have hσ2 : ∀ w j, (σ w).2 j = w j.castSucc := fun w j ↦ by
      rw [← Fin.succAbove_last_apply]; rfl
    have hpad : ∀ w : Fin (N + 1) → ℝ, ∀ s < N, padded (σ w).2 s = padded w s := fun w s hs ↦ by
      rw [padded, padded, dite_eq_left hs, dite_eq_left (by omega), hσ2]
      rfl
    have h4 : ∀ w, σ (M.noiseEquiv (N + 1) w) = (G (σ w).2 (σ w).1, M.noiseEquiv N (σ w).2) := by
      intro w
      have h5 : ∀ s < N, M.noise (padded (σ w).2) s = M.noise (padded w) s := fun s hs ↦
        M.noise_congr fun r hr ↦ hpad w r (hr.trans_lt hs)
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · rw [hσ1, hσ1]
        change M.noise (padded w) N = (M.f _ _).symm _
        rw [noise_eq, show padded w N = w (Fin.last N) from padded_apply w (Fin.last N)]
        congr 3
        · exact funext fun i ↦ (lag_congr (hpad w) i).symm
        · refine funext fun i ↦ (lag_congr (fun s hs ↦ ?_) i).symm
          exact (padded_restrict (M.noise (padded (σ w).2)) hs).trans (h5 s hs)
      · rw [hσ2]
        exact (h5 j j.2).symm
    have h5 : (M.noiseEquiv (N + 1) : (Fin (N + 1) → ℝ) → _) =
        σ.symm ∘ (fun p : ℝ × (Fin N → ℝ) ↦ (G p.2 p.1, M.noiseEquiv N p.2)) ∘ σ :=
      funext fun w ↦ σ.injective (by simp only [Function.comp_apply, h4, σ.apply_symm_apply])
    rw [h5]
    exact h3

/-- The correspondence `noiseEquiv` as a measurable equivalence. -/
noncomputable def VolumePreserving.noiseMeasurableEquiv (hM : M.VolumePreserving) (N : ℕ) :
    (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) where
  toEquiv := M.noiseEquiv N
  measurable_toFun := hM.measurable_noiseEquiv N
  measurable_invFun := by
    rw [← ((hM.measurable_noiseEquiv N).measurableEmbedding
      (M.noiseEquiv N).injective).measurable_comp_iff]
    convert measurable_id using 1
    exact funext fun e ↦ (M.noiseEquiv N).apply_symm_apply e

end DynamicModel

end Rissanen1978
