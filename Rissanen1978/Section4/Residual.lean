module

public import Rissanen1978.Defs

/-! # The linear model (4.1)

The noise `e` that the model assigns to the data is the solution of (4.1), and each `e_t` is a
smooth function (a polynomial) of the coefficients. -/

@[expose] public section

namespace Rissanen1978

open Real Finset

variable {n m : ℕ}

theorem residual_eq (c : Fin n ⊕ Fin m → ℝ) (x : ℕ → ℝ) (t : ℕ) :
    residual c x t = x t + ∑ i : Fin n, c (.inl i) * lag x t i -
      ∑ j : Fin m, c (.inr j) * lag (residual c x) t j := by
  rw [residual]
  simp only [lag, dite_eq_ite]

/-- **Equation (4.1)** (`eq:4.1`). `x_t + a₁ x_{t-1} + ⋯ + aₙ x_{t-n} = e_t + b₁ e_{t-1} + ⋯ + b_m
e_{t-m}` with `x_t = e_t = 0` before the first observation has exactly one solution `e` for given
data `x`, the sequence `residual c x`. -/
theorem equation4_1 (c : Fin n ⊕ Fin m → ℝ) (x e : ℕ → ℝ) :
    (∀ t, x t + ∑ i : Fin n, c (.inl i) * lag x t i = e t + ∑ j : Fin m, c (.inr j) * lag e t j) ↔
      e = residual c x := by
  constructor
  · intro h
    funext t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have h1 : ∑ j : Fin m, c (.inr j) * lag e t j =
          ∑ j : Fin m, c (.inr j) * lag (residual c x) t j := by
        refine sum_congr rfl fun j _ ↦ ?_
        unfold lag
        split_ifs with hj
        · rw [ih _ (by omega)]
        · rfl
      rw [residual_eq, ← h1]
      linarith [h t]
  · rintro rfl t
    rw [residual_eq]
    ring

/-- Each `e_t` is a smooth function of the coefficients. -/
theorem contDiff_residual (x : ℕ → ℝ) (t : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun c : Fin n ⊕ Fin m → ℝ ↦ residual c x t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    simp_rw [residual_eq]
    refine (contDiff_const.add (ContDiff.sum fun i _ ↦ by fun_prop)).sub
      (ContDiff.sum fun j _ ↦ ?_)
    · refine ContDiff.mul (by fun_prop) ?_
      unfold lag
      split_ifs with hj
      · exact ih _ (by omega)
      · exact contDiff_const

/-- The sum of squares `∑ e_t²` as a function of the coefficients. -/
noncomputable def sumSq (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) : ℝ :=
  ∑ t ∈ range N, residual c x t ^ 2

theorem contDiff_sumSq (N : ℕ) (x : ℕ → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (sumSq N x : (Fin n ⊕ Fin m → ℝ) → ℝ) :=
  ContDiff.sum fun t _ ↦ (contDiff_residual x t).pow 2

theorem sumSq_nonneg (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) : 0 ≤ sumSq N x c :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem varHat_eq (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) :
    varHat N x c = sumSq N x c / (N + 2) := by
  rw [varHat, sumSq]; ring

theorem sumSq_eq (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) :
    sumSq N x c = (N + 2) * varHat N x c := by
  rw [varHat_eq]; field_simp

end Rissanen1978
