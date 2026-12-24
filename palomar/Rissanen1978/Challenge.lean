module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Rissanen 1978: the statements of record

The main results of J. Rissanen, "Modeling by shortest data description", Automatica 14 (1978),
465-471, <https://doi.org/10.1016/0005-1098(78)90005-5>, with `sorry` proofs, importing only
Mathlib.

## Conventions

* Logarithms are natural, except in (2.4), where they are to the base 2: a length or an entropy in
  bits is the one here divided by `log 2`.
* `log 0 = -∞` and `0 log 0 = 0 log (0 / 0) = 0` in Theorem 1, whose sums are in `[-∞, ∞]`.
* The data are a sequence `x : ℕ → ℝ`, used at `t < N`: the paper's `x_t` is `x (t - 1)`.
* A number written with the precision `±ε/2`, `ε > 0`, is rounded to the nearest multiple of `ε`.
* Real division and logarithm are total in Lean: `a / 0 = 0`, `log 0 = 0`, `log (-a) = log a`. The
  theorems ask for positive precisions and variances, for positive entropies in the denominators of
  (3.6), and, from (4.6) on, for nonzero coefficients. The identity `equation4_4` admits coefficients
  that are zero, and its docstring says what their terms are.
* An infinite sum `∑'` that does not converge is `0` in Lean. The theorems assume finite entropies of
  the truncated variables, so that the sums in them converge.

## The theorems

* `theorem1` (p. 466, Gibbs): (2.1) and (2.2), with the case of equality.
* `equation2_4` (p. 467): `S = N! / (k₁! ⋯ kₙ!)` strings have the same numbers `kᵢ` of symbols as
  `x₁ … x_N`; for an ergodic source `(1/N) log₂ S → H(p₁, …, pₙ)` almost surely.
* `equation3_5` (p. 469): `R_ε = ∑ᵢ H_ε(eᵢ) - H_ε(e₁, …, e_N) ≥ 0`, zero only when the truncated
  variables are independent.
* `equation3_6` (p. 469): the ratio of the entropies of truncated noise and data goes to one, for
  the best precisions `μ > 0` of the data among those at which their entropy is positive.
* `minimization` (p. 469): for small `ε`, a model that minimizes the sum `∑ᵢ H_ε(eᵢ)` has a measure
  `R_ε` at most that of any given model, up to `η`. The paper states this for all invertible models,
  which is false; here they preserve volumes, as the linear ones do (`volumePreserving_residual`).
* `equation4_1` (p. 469): `residual` is the noise that the linear model (4.1) assigns to the data.
* `equation4_4` (p. 470): the objective `totalLength` is the sum of the ideal lengths `-log ε h(e_t)`
  of the Gaussian noise, `log (|ξᵢ| / δᵢ)` of the parameters, and that of the structure. This is an
  identity of formulas. The docstring of `totalLength` says when they can be read as lengths.
* `equation4_6` (p. 470): the variance `r̂` of (4.5) is the best one, and the objective is then
  (4.6), without the summand `-1/2` of the print.
* `equation4_8` (p. 470): at a local minimizer, the mean of the objective over uniform errors of the
  parameters is `meanLength`, the right side of the print, plus a second sum of the same order in the
  precisions, which the print leaves out, up to the third order.
* `equation4_9` (p. 470): the precisions that minimize `meanLength`, as in the paper. The theorem is
  not about the minimum of `meanLength` plus the second sum of `equation4_8`, or of the mean itself.
* `equation4_10` (p. 471): the least value of `meanLength`, again without the second sum, in terms
  of the final criterion `U`. The print leaves out the factor `2`, the constant
  `N + 2 + N log (2π / ε²)`, and `-(n + m + 1) (log 24 - 1)`, which depends on the structure. -/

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

/-- The entropy `H_ε(z)` of the random variable `z` truncated to `±ε/2`, that is, rounded to the
nearest multiple `ε k` of `ε`, in natural units. -/
noncomputable def entropyAt (P : Measure Ω) (ε : ℝ) (z : Ω → ℝ) : ℝ :=
  ∑' k : ℤ, negMulLog (P.real {ω | round (z ω / ε) = k})

/-- The joint entropy `H_ε(e₁, …, e_N)` of random variables truncated to `±ε/2`. -/
noncomputable def jointEntropyAt (P : Measure Ω) (ε : ℝ) {N : ℕ} (e : Ω → Fin N → ℝ) : ℝ :=
  ∑' k : Fin N → ℤ, negMulLog (P.real {ω | ∀ i, round (e ω i / ε) = k i})

/-- The measure of independence `R_ε(e₁, …, e_N)` of (3.5): Kullback's information (2.2) for the
joint probabilities of the truncated variables and the products of their marginal probabilities. -/
noncomputable def dependenceAt (P : Measure Ω) (ε : ℝ) {N : ℕ} (e : Ω → Fin N → ℝ) : ℝ :=
  ∑' k : Fin N → ℤ, P.real {ω | ∀ i, round (e ω i / ε) = k i} *
    log (P.real {ω | ∀ i, round (e ω i / ε) = k i} / ∏ i, P.real {ω | round (e ω i / ε) = k i})

/-- The random variables `e₁, …, e_N` have a joint density of finite entropy. -/
structure HasFiniteEntropy (P : Measure Ω) {N : ℕ} (e : Ω → Fin N → ℝ) : Prop where
  measurable : Measurable e
  exists_density : ∃ f : (Fin N → ℝ) → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧
    P.map e = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
    Integrable fun y ↦ negMulLog (f y)

end

/-- The value `y_{t-1-i}` of a sequence that vanishes before its first term. For the paper's lags,
which start at `1`, the term `y_{t-i}` is `lag y t (i - 1)`. -/
def lag (y : ℕ → ℝ) (t i : ℕ) : ℝ :=
  if i < t then y (t - 1 - i) else 0

/-- The indices `0, 1, …, n + m` of the components of `ξ = (r, a₁, …, aₙ, b₁, …, b_m)` in (4.2):
`none` for the variance `ξ₀ = r`, `some (inl i)` for the `aᵢ` and `some (inr j)` for the `bⱼ`. -/
abbrev ParamIndex (n m : ℕ) : Type :=
  Option (Fin n ⊕ Fin m)

/-- The noise `e` that the linear model (4.1) with coefficients `c = (a, b)` assigns to the data
`x`: `e_t = x_t + a₁ x_{t-1} + ⋯ + aₙ x_{t-n} - b₁ e_{t-1} - ⋯ - b_m e_{t-m}`, with `x_t = e_t = 0`
before the first observation. -/
noncomputable def residual {n m : ℕ} (c : Fin n ⊕ Fin m → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  x t + ∑ i : Fin n, c (.inl i) * lag x t i -
    ∑ j : Fin m, c (.inr j) * (if _h : (j : ℕ) < t then residual c x (t - 1 - j) else 0)
termination_by t

/-- The objective `L(x, θ)` of (4.4), in nats, for `N` observations, the model `θ = (n, m, ξ)`, the
precision `ε` of the noise and the precisions `δ` of the parameters. It is a real-valued formula. It
stands for the length of a description when `ε`, the variance `ξ₀` and the `δᵢ` are positive, `ε` is
small beside `√ξ₀`, so that `ε h(e_t)` with the Gaussian density `h` is nearly the probability of the
truncated value of `e_t`, and `δᵢ ≤ |ξᵢ|`. Even then the lengths are ideal: they need not be
integers, and `log (|ξᵢ| / δᵢ)` counts the digits of the number `|ξᵢ| / δᵢ`, without its sign and
without a mark for its end.

Outside this domain the formula still has a value: a noise term is negative where `ε h(e_t) > 1`, a
parameter term is negative for `0 < |ξᵢ| < δᵢ`, and a parameter term with `ξᵢ = 0` or `δᵢ = 0` is `0`,
since in Lean `a / 0 = 0` and `log 0 = 0`. For `ε = 0` the logarithm of the first summand is
`log 0 = 0`, and for `ξ₀ < 0` it is that of the absolute value. The theorems exclude both. -/
noncomputable def totalLength {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (ε : ℝ)
    (δ ξ : ParamIndex n m → ℝ) : ℝ :=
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

/-- The right side of (4.8) as printed, as a function of the precisions `δ`: `totalLength` at `ξ`
plus `(N + 2) / 48 * (δ₀² / r̂² + ∑ᵢ (∂² ln r̂ / ∂ξᵢ²) δᵢ²)`. The mean of the length over the errors of
the parameters has a further term of the second order in `δ`, which the print leaves out and
`equation4_8` states. The precisions (4.9) and the criterion (4.10) are those of `meanLength`,
without that term. -/
noncomputable def meanLength {n m : ℕ} (N : ℕ) (x : ℕ → ℝ) (ε : ℝ) (ξ δ : ParamIndex n m → ℝ) : ℝ :=
  totalLength N x ε δ ξ + (N + 2) / 48 *
    (δ none ^ 2 / varHat N x (fun i ↦ ξ (some i)) ^ 2 +
      ∑ i, partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i * δ (some i) ^ 2)

/-- The precisions `δ̂` of (4.9), the best ones for `meanLength`. -/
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

namespace Rissanen1978Challenge

open Rissanen1978 Real MeasureTheory Filter Topology ProbabilityTheory Finset

/-- **Theorem 1** (Gibbs). For nonnegative numbers with `∑ pᵢ = ∑ qᵢ`, (2.1)
`-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ` and (2.2) `∑ pᵢ log (pᵢ / qᵢ) ≥ 0`, with equality if and only if
`pᵢ = qᵢ` for all `i`. -/
theorem theorem1 {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, p i = ∑ i, q i) :
    -∑ i, (p i : EReal) * elog (p i) ≤ -∑ i, (p i : EReal) * elog (q i) ∧
      0 ≤ ∑ i, (p i : EReal) * elogDiv (p i) (q i) ∧
      (-∑ i, (p i : EReal) * elog (p i) = -∑ i, (p i : EReal) * elog (q i) ↔ p = q) ∧
      (∑ i, (p i : EReal) * elogDiv (p i) (q i) = 0 ↔ p = q) := by
  sorry

/-- **Equation (2.4)**. For a stationary ergodic source of `n` symbols, whose shift is ergodic for
the law `μ`, let `S` be the number of strings of `N` symbols in which each symbol occurs as often as
in `x₁ … x_N`; it is `N! / (k₁! ⋯ kₙ!)`. Almost surely `(1/N) log₂ S → H(p₁, …, pₙ)`, with `pᵢ` the
probability of the symbol `i`. -/
theorem equation2_4 {n : ℕ} {μ : Measure (ℕ → Fin n)} [IsProbabilityMeasure μ]
    (hμ : Ergodic (fun (x : ℕ → Fin n) t ↦ x (t + 1)) μ) :
    (∀ (N : ℕ) (x : ℕ → Fin n),
      (#{y : Fin N → Fin n | ∀ i, #{t | y t = i} = #{t : Fin N | x t = i}} : ℝ) =
        N.factorial / ∏ i, ((#{t : Fin N | x t = i}).factorial : ℝ)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ 1 / N *
        logb 2 #{y : Fin N → Fin n | ∀ i, #{t | y t = i} = #{t : Fin N | x t = i}}) atTop
          (𝓝 (entropyBits fun i ↦ μ.real {x | x 0 = i})) := by
  sorry

section Independence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}

/-- **Equation (3.5)**. For a precision `ε > 0` and variables `e₁, …, e_N` whose truncated values
have finite entropies, `R_ε(e₁, …, e_N) = ∑ᵢ H_ε(eᵢ) - H_ε(e₁, …, e_N) ≥ 0`, with equality if and
only if the joint probabilities of the truncated values are the products of the marginal ones. -/
theorem equation3_5 {e : Ω → Fin N → ℝ} (he : Measurable e) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, Summable fun k : ℤ ↦ negMulLog (P.real {ω | round (e ω i / ε) = k})) :
    dependenceAt P ε e = ∑ i, entropyAt P ε (fun ω ↦ e ω i) - jointEntropyAt P ε e ∧
      0 ≤ dependenceAt P ε e ∧
      (dependenceAt P ε e = 0 ↔ ∀ k : Fin N → ℤ, P.real {ω | ∀ i, round (e ω i / ε) = k i} =
        ∏ i, P.real {ω | round (e ω i / ε) = k i}) := by
  sorry

/-- **Equation (3.6)**. Let the noise `φ(x₁, …, x_N)` be a one-to-one function of the data, which
are not constant, and let all truncated vectors have finite entropies. The ratio
`H_ε(e₁, …, e_N) / H_μ(x₁, …, x_N)` is considered for the precisions `μ > 0` of the data at which
`H_μ(x₁, …, x_N) > 0`; there are some, since the data are not constant. When `μ` is determined among
them for each `ε` so that the ratio is as near to one as possible, up to an error `r ε` that goes to
zero, the ratio goes to one as `ε` goes to zero. -/
theorem equation3_6 {x : Ω → Fin N → ℝ} (hx : Measurable x) {φ : (Fin N → ℝ) → Fin N → ℝ}
    (hφ : Measurable φ) (hinj : Function.Injective φ) (hc : ¬∃ c, x =ᵐ[P] fun _ ↦ c)
    (hxf : ∀ ε > 0, Summable fun k : Fin N → ℤ ↦
      negMulLog (P.real {ω | ∀ i, round (x ω i / ε) = k i}))
    (hef : ∀ ε > 0, Summable fun k : Fin N → ℤ ↦
      negMulLog (P.real {ω | ∀ i, round (φ (x ω) i / ε) = k i}))
    {μ r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hμ : ∀ ε > 0, (0 < μ ε ∧ 0 < jointEntropyAt P (μ ε) x) ∧
      ∀ ν > 0, 0 < jointEntropyAt P ν x →
        |jointEntropyAt P ε (fun ω ↦ φ (x ω)) / jointEntropyAt P (μ ε) x - 1| ≤
          |jointEntropyAt P ε (fun ω ↦ φ (x ω)) / jointEntropyAt P ν x - 1| + r ε) :
    Tendsto (fun ε ↦ jointEntropyAt P ε (fun ω ↦ φ (x ω)) / jointEntropyAt P (μ ε) x) (𝓝[>] 0)
      (𝓝 1) := by
  sorry

/-- **The minimization of `R_ε`** (p. 469). Let the data have a joint density of finite entropy, let
`φ θ` be the correspondence between the data and the noise in the model `θ`, for models that
preserve volumes, and let the values of the noise, rounded to integers, have finite entropies. For
every model `θ'` and `η > 0`, all `ε` below a bound that depends on them have this property: a model
whose sum `∑ᵢ H_ε(eᵢ)` is at most that of `θ'`, such as one that minimizes the sum, has a measure
`R_ε(e₁, …, e_N)` at most that of `θ'` plus `η`. -/
theorem minimization {Θ : Type*} {x : Ω → Fin N → ℝ} (hx : HasFiniteEntropy P x)
    {φ : Θ → (Fin N → ℝ) ≃ᵐ (Fin N → ℝ)} (hφ : ∀ θ, MeasurePreserving (φ θ))
    (h : ∀ θ i, Summable fun k : ℤ ↦ negMulLog (P.real {ω | round (φ θ (x ω) i) = k}))
    (θ' : Θ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ θ,
      ∑ i, entropyAt P ε (fun ω ↦ φ θ (x ω) i) ≤ ∑ i, entropyAt P ε (fun ω ↦ φ θ' (x ω) i) →
        dependenceAt P ε (fun ω ↦ φ θ (x ω)) ≤ dependenceAt P ε (fun ω ↦ φ θ' (x ω)) + η := by
  sorry

end Independence

section Linear

variable {n m : ℕ}

/-- **Equation (4.1)**. `residual c x` is the only solution `e` of `x_t + a₁ x_{t-1} + ⋯ + aₙ
x_{t-n} = e_t + b₁ e_{t-1} + ⋯ + b_m e_{t-m}`, with `x_t = e_t = 0` before the first observation. -/
theorem equation4_1 (c : Fin n ⊕ Fin m → ℝ) (x e : ℕ → ℝ) :
    (∀ t, x t + ∑ i : Fin n, c (.inl i) * lag x t i = e t + ∑ j : Fin m, c (.inr j) * lag e t j) ↔
      e = residual c x := by
  sorry

/-- The linear models are among the models of `minimization`: the correspondence between
`(x₁, …, x_N)` and `(e₁, …, e_N)` is one-to-one and preserves volumes. -/
theorem volumePreserving_residual (c : Fin n ⊕ Fin m → ℝ) (N : ℕ) :
    ∃ φ : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ), MeasurePreserving φ ∧
      ∀ (x : ℕ → ℝ) (t : Fin N), φ (fun s ↦ x s) t = residual c x t := by
  sorry

variable {N : ℕ} {x : ℕ → ℝ} {ε : ℝ} {δ ξ : ParamIndex n m → ℝ}

/-- **Equations (3.3), (3.4), (4.3) and (4.4)**. For positive precisions and a positive variance, the
objective `totalLength` is `-∑ log ε h_r(e_t)`, for the Gaussian density `h_r` of variance `r = ξ₀`,
plus `∑ᵢ log (|ξᵢ| / δᵢ)` for the parameters and `log (n + 1)(m + 1)` for the structure. The identity
of the formulas also holds where they are not lengths: for `ε h_r(e_t) > 1`, a negative term, for
`|ξᵢ| < δᵢ`, whose terms the paper drops, and for `ξᵢ = 0`, whose term is `log 0 = 0`. -/
theorem equation4_4 (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (h0 : 0 < ξ none) :
    totalLength N x ε δ ξ =
      -∑ t ∈ range N, log (ε * gaussianPDFReal 0 (ξ none).toNNReal
        (residual (fun i ↦ ξ (some i)) x t)) +
        (log ((n + 1) * (m + 1)) + ∑ i, log (|ξ i| / δ i)) := by
  sorry

/-- **Equations (4.5) and (4.6)**. For given nonzero coefficients, with a noise that is not zero, the
objective is least for the variance `r̂ = (1 / (N + 2)) ∑ e_t²`, and for no other one, and its least
value is `(N + 2) / 2 * (1 + ln r̂) + ∑ ln (|ξᵢ| / δᵢ) + N / 2 * ln (2π / ε²) + ln (1 / δ₀) + ln (n +
1)(m + 1)`. -/
theorem equation4_6 (hε : 0 < ε) (hδ : ∀ i, 0 < δ i) (hi : ∀ i, ξ (some i) ≠ 0)
    (hS : 0 < ∑ t ∈ range N, residual (fun i ↦ ξ (some i)) x t ^ 2) :
    (∀ r > 0, r ≠ varHat N x (fun i ↦ ξ (some i)) →
      totalLength N x ε δ (Function.update ξ none (varHat N x fun i ↦ ξ (some i))) <
        totalLength N x ε δ (Function.update ξ none r)) ∧
    totalLength N x ε δ (Function.update ξ none (varHat N x fun i ↦ ξ (some i))) =
      (N + 2) / 2 * (1 + log (varHat N x fun i ↦ ξ (some i))) +
        ∑ i, log (|ξ (some i)| / δ (some i)) + N / 2 * log (2 * π / ε ^ 2) + log (1 / δ none) +
        log ((n + 1) * (m + 1)) := by
  sorry

/-- **Equation (4.8)**. Let `ξ̂` be a local minimizer of the objective. Its mean over independent
errors, each uniform on `[-δᵢ/2, δᵢ/2]`, is `meanLength`, the right side of the print, plus
`∑ᵢ δᵢ² / 24 * (2 / ((N + 2) ξ̂ᵢ²) - 1 / ξ̂ᵢ²)`, up to `O(‖δ‖³)`. -/
theorem equation4_8 (hε : 0 < ε) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0) :
    ∃ C > 0, ∃ η > 0, ∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) → ‖δ‖ ≤ η →
      IsLocalMin (totalLength N x ε δ) ξ →
      |(⨍ Δ in Set.Icc (fun i ↦ -(δ i / 2)) (fun i ↦ δ i / 2), totalLength N x ε δ (ξ + Δ)) -
        (meanLength N x ε ξ δ +
          ∑ i, δ (some i) ^ 2 / 24 * (2 / ((N + 2) * ξ (some i) ^ 2) - 1 / ξ (some i) ^ 2))| ≤
        C * ‖δ‖ ^ 3 := by
  sorry

/-- **Equation (4.9)**. The function `meanLength` is least, among all positive precisions, for
`δ̂₀ = r̂ √(24 / (N + 2))` and `δ̂ᵢ = √(24 / ((N + 2) ∂² ln r̂ / ∂ξᵢ²))`, and only for them. The
variance `r̂` and the second derivatives are positive, as they are at a local minimizer of the
objective. As in the paper, the function is the right side of (4.8) as printed, without the second
sum of `equation4_8`. -/
theorem equation4_9 (hε : 0 < ε) (h0 : 0 < ξ none) (hi : ∀ i, ξ (some i) ≠ 0)
    (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i) :
    (∀ i, 0 < optPrecision N x (fun i ↦ ξ (some i)) i) ∧
      ∀ δ : ParamIndex n m → ℝ, (∀ i, 0 < δ i) → δ ≠ optPrecision N x (fun i ↦ ξ (some i)) →
        meanLength N x ε ξ (optPrecision N x fun i ↦ ξ (some i)) < meanLength N x ε ξ δ := by
  sorry

/-- **Equation (4.10)**. Twice the least value of `meanLength`, again without the second sum of
`equation4_8`, is the criterion
`U = N ln r̂ + ∑ᵢ ln (ξ̂ᵢ² ∂² ln r̂ / ∂ξᵢ²) + (n + m + 1) ln (N + 2) + 2 ln (n + 1)(m + 1)`, plus
`N + 2 + N ln (2π / ε²)`, which does not depend on the model, minus `(n + m + 1) (ln 24 - 1)`. The
assumptions hold at a local minimizer of the objective with nonzero coefficients. -/
theorem equation4_10 (hε : 0 < ε) (h0 : ξ none = varHat N x fun i ↦ ξ (some i))
    (hi : ∀ i, ξ (some i) ≠ 0) (hr : 0 < varHat N x fun i ↦ ξ (some i))
    (hc : ∀ i, 0 < partial₂ (fun c ↦ log (varHat N x c)) (fun i ↦ ξ (some i)) i i) :
    2 * meanLength N x ε ξ (optPrecision N x fun i ↦ ξ (some i)) =
      criterionU N x (fun i ↦ ξ (some i)) + (N + 2 + N * log (2 * π / ε ^ 2)) -
        (n + m + 1) * (log 24 - 1) := by
  sorry

end Linear

end Rissanen1978Challenge
