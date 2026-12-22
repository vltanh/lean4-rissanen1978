module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The definitions of the Challenge

The definitions that the statements of the Challenge use, in Mathlib's vocabulary alone. The paper
numbers the observations `x₁, …, x_N`; here the data are a sequence `x : ℕ → ℝ` of which the values
at `t < N` are used, so that the paper's `x_t` is `x (t - 1)`. -/

@[expose] public section

namespace Rissanen1978

open Real MeasureTheory

-- BEGIN SHARED DEFINITIONS

/-- The logarithm of a nonnegative number, with `log 0 = -∞`. -/
noncomputable def elog (x : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal x)

/-- `log (p / q)` for nonnegative `p` and `q`: `-∞` if `p = 0`, and `+∞` if `q = 0 < p`. -/
noncomputable def elogDiv (p q : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal p / ENNReal.ofReal q)

/-- The entropy `H(z₁, …, zₙ) = -∑ zᵢ log₂ zᵢ`, in bits. -/
noncomputable def entropyBits {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  -∑ i, z i * logb 2 (z i)

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The entropy `H_ε(z)` of the random variable `z` truncated to `±ε/2`, that is, rounded to the nearest
multiple `ε k` of `ε`, in natural units. -/
noncomputable def entropyAt (P : Measure Ω) (ε : ℝ) (z : Ω → ℝ) : ℝ :=
  ∑' k : ℤ, negMulLog (P.real {ω | round (z ω / ε) = k})

/-- The joint entropy `H_ε(e₁, …, e_N)` of random variables truncated to `±ε/2`. -/
noncomputable def jointEntropyAt (P : Measure Ω) (ε : ℝ) {N : ℕ} (e : Ω → Fin N → ℝ) : ℝ :=
  ∑' k : Fin N → ℤ, negMulLog (P.real {ω | ∀ i, round (e ω i / ε) = k i})

/-- The measure of independence `R_ε(e₁, …, e_N)` of (3.5): Kullback's information (2.2) for the joint
probabilities of the truncated variables and the products of their marginal probabilities. -/
noncomputable def dependenceAt (P : Measure Ω) (ε : ℝ) {N : ℕ} (e : Ω → Fin N → ℝ) : ℝ :=
  ∑' k : Fin N → ℤ, P.real {ω | ∀ i, round (e ω i / ε) = k i} *
    log (P.real {ω | ∀ i, round (e ω i / ε) = k i} / ∏ i, P.real {ω | round (e ω i / ε) = k i})

/-- The random variables `e₁, …, e_N` have a joint density of finite entropy, and the entropies of
their values rounded to integers are finite. -/
structure HasFiniteEntropies (P : Measure Ω) {N : ℕ} (e : Ω → Fin N → ℝ) : Prop where
  measurable : Measurable e
  exists_density : ∃ f : (Fin N → ℝ) → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧
    P.map e = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
    Integrable fun y ↦ negMulLog (f y)
  summable : ∀ i, Summable fun k : ℤ ↦ negMulLog (P.real {ω | round (e ω i) = k})

end

/-- The value `y_{t-1-i}` of a sequence that vanishes before its first term. For the paper's lags,
which start at `1`, the term `y_{t-i}` is `lag y t (i - 1)`. -/
def lag (y : ℕ → ℝ) (t i : ℕ) : ℝ :=
  if i < t then y (t - 1 - i) else 0

/-- The indices `0, 1, …, n + m` of the components of `ξ = (r, a₁, …, aₙ, b₁, …, b_m)` in (4.2):
`none` for the variance `ξ₀ = r`, `some (inl i)` for the `aᵢ` and `some (inr j)` for the `bⱼ`. -/
abbrev ParamIndex (n m : ℕ) : Type :=
  Option (Fin n ⊕ Fin m)

/-- The noise `e` that the linear model (4.1) with coefficients `c = (a, b)` assigns to the data `x`:
`e_t = x_t + a₁ x_{t-1} + ⋯ + aₙ x_{t-n} - b₁ e_{t-1} - ⋯ - b_m e_{t-m}`, with `x_t = e_t = 0` before
the first observation. -/
noncomputable def residual {n m : ℕ} (c : Fin n ⊕ Fin m → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  x t + ∑ i : Fin n, c (.inl i) * lag x t i -
    ∑ j : Fin m, c (.inr j) * (if _h : (j : ℕ) < t then residual c x (t - 1 - j) else 0)
termination_by t

/-- The total description length `L(x, θ)` of (4.4), in nats, for `N` observations written with the
model `θ = (n, m, ξ)`, the noise with precision `ε` and the parameters with precisions `δ`. -/
noncomputable def totalLength {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (ε : ℝ) (δ ξ : ParamIndex n m → ℝ) : ℝ :=
  N / 2 * log (2 * π * (ξ none / ε ^ 2)) +
    1 / 2 * ∑ t ∈ Finset.range N, residual (fun i ↦ ξ (some i)) x t ^ 2 / ξ none +
    ∑ i, log (|ξ i| / δ i) + log ((n + 1) * (m + 1))

/-- The variance `r̂ = (∑ e_t²) / (N + 2)` of (4.5), as a function of the coefficients. -/
noncomputable def varHat {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) : ℝ :=
  1 / (N + 2) * ∑ t ∈ Finset.range N, residual c x t ^ 2

/-- The second derivative `∂² f / ∂ξᵢ ∂ξⱼ` at `ξ`. -/
noncomputable def partial₂ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (ξ : ι → ℝ)
    (i j : ι) : ℝ :=
  iteratedFDeriv ℝ 2 f ξ ![Pi.single i 1, Pi.single j 1]

/-- The mean length of (4.8) as a function of the precisions `δ`: the length at `ξ` plus
`(N + 2) / 48 * (δ₀² / r̂² + ∑ᵢ (∂² ln r̂ / ∂ξᵢ²) δᵢ²)`. -/
noncomputable def meanLength {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (ε : ℝ) (ξ δ : ParamIndex n m → ℝ) : ℝ :=
  totalLength N x ε δ ξ + (N + 2) / 48 *
    (δ none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 +
      ∑ i, partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i * δ (some i) ^ 2)

/-- The precisions `δ̂` of (4.9). -/
noncomputable def optPrecision {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) :
    ParamIndex n m → ℝ
  | none => varHat N x c * √(24 / (N + 2))
  | some i => √(24 / ((N + 2) * partial₂ (fun c ↦ log (varHat N x c)) c i i))

/-- The final criterion `U(x, n, m, ξ)` of (4.10). -/
noncomputable def criterionU {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (c : Fin n ⊕ Fin m → ℝ) : ℝ :=
  N * log (varHat N x c) +
    ∑ i, log (c i ^ 2 * partial₂ (fun c ↦ log (varHat N x c)) c i i) +
    (n + m + 1) * log (N + 2) + 2 * log ((n + 1) * (m + 1))

-- END SHARED DEFINITIONS

end Rissanen1978
