module

public import Rissanen1978.Section2.TypeClass
public import Rissanen1978.Section3.Ratio
public import Rissanen1978.Section4.Criterion
public import Rissanen1978.Section4.Structure

/-! # Rissanen 1978: the theorems of the Challenge, proved

Each theorem of `Rissanen1978.Challenge`, word for word, with its proof from the library. The lemmas
before them translate the entropies of the Challenge, sums over the probabilities of events, into
those of the library, which are entropies of laws. -/

@[expose] public section

namespace Rissanen1978

open Real MeasureTheory InformationTheory

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

theorem map_round_real {z : Ω → ℝ} (hz : Measurable z) (ε : ℝ) (k : ℤ) :
    (P.map fun ω ↦ round (z ω / ε)).real {k} = P.real {ω | round (z ω / ε) = k} :=
  map_measureReal_apply ((measurable_round_div ε).comp hz) (measurableSet_singleton k)

theorem map_truncate_real {e : Ω → Fin N → ℝ} (he : Measurable e) (ε : ℝ) (k : Fin N → ℤ) :
    (P.map fun ω ↦ truncate ε (e ω)).real {k} = P.real {ω | ∀ i, round (e ω i / ε) = k i} := by
  rw [map_measureReal_apply (measurable_truncate_comp he ε) (measurableSet_singleton k)]
  congr 1
  ext ω
  exact funext_iff

theorem entropyAt_eq {z : Ω → ℝ} (hz : Measurable z) (ε : ℝ) :
    entropyAt P ε z = truncatedEntropy₁ ε z P := by
  simp only [entropyAt, truncatedEntropy₁, lawEntropy, map_round_real hz]

theorem jointEntropyAt_eq {e : Ω → Fin N → ℝ} (he : Measurable e) (ε : ℝ) :
    jointEntropyAt P ε e = truncatedEntropy ε e P := by
  simp only [jointEntropyAt, truncatedEntropy, lawEntropy, map_truncate_real he]

theorem dependenceAt_eq {e : Ω → Fin N → ℝ} (he : Measurable e) (ε : ℝ) :
    dependenceAt P ε e = truncatedDependence ε e P := by
  have hm : ∀ i, Measurable fun ω ↦ e ω i := fun i ↦ (measurable_pi_apply i).comp he
  simp only [dependenceAt, truncatedDependence, dependence, map_truncate_real he,
    marginal_map_truncate he, map_round_real (hm _)]

theorem finiteLawEntropy_truncate_iff {e : Ω → Fin N → ℝ} (he : Measurable e) (ε : ℝ) :
    FiniteLawEntropy (P.map fun ω ↦ truncate ε (e ω)) ↔
      Summable fun k : Fin N → ℤ ↦ negMulLog (P.real {ω | ∀ i, round (e ω i / ε) = k i}) := by
  simp only [FiniteLawEntropy, map_truncate_real he]

theorem finiteLawEntropy_round_iff {z : Ω → ℝ} (hz : Measurable z) (ε : ℝ) :
    FiniteLawEntropy (P.map fun ω ↦ round (z ω / ε)) ↔
      Summable fun k : ℤ ↦ negMulLog (P.real {ω | round (z ω / ε) = k}) := by
  simp only [FiniteLawEntropy, map_round_real hz]

theorem finiteLawEntropy_round_one_iff {z : Ω → ℝ} (hz : Measurable z) :
    FiniteLawEntropy (P.map fun ω ↦ round (z ω)) ↔
      Summable fun k : ℤ ↦ negMulLog (P.real {ω | round (z ω) = k}) := by
  simpa using finiteLawEntropy_round_iff (P := P) hz 1

theorem HasFiniteEntropy.exists_hasEntropy {e : Ω → Fin N → ℝ} (h : HasFiniteEntropy P e) :
    ∃ f, HasEntropy e f P := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h.exists_density
  exact ⟨f, h.measurable, ⟨h2, h1.aemeasurable, h3⟩, h4⟩

end Bridge

end Rissanen1978

namespace Rissanen1978Challenge

open Rissanen1978 InformationTheory Real MeasureTheory Filter Topology ProbabilityTheory Finset

/-- **Theorem 1** (Gibbs). For nonnegative numbers with `∑ pᵢ = ∑ qᵢ`, (2.1)
`-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ` and (2.2) `∑ pᵢ log (pᵢ / qᵢ) ≥ 0`, with equality if and only if
`pᵢ = qᵢ` for all `i`. -/
theorem theorem1 {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, p i = ∑ i, q i) :
    -∑ i, (p i : EReal) * elog (p i) ≤ -∑ i, (p i : EReal) * elog (q i) ∧
      0 ≤ ∑ i, (p i : EReal) * elogDiv (p i) (q i) ∧
      (-∑ i, (p i : EReal) * elog (p i) = -∑ i, (p i : EReal) * elog (q i) ↔ p = q) ∧
      (∑ i, (p i : EReal) * elogDiv (p i) (q i) = 0 ↔ p = q) := by
  exact Rissanen1978.theorem1 p q hp hq h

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
  refine ⟨fun N x ↦ ?_, equation2_4_ergodic hμ⟩
  have h1 := card_stringsWith (sum_symbolCount fun t : Fin N ↦ x t)
  have h2 := Nat.prod_factorial_dvd_factorial_sum univ (symbolCount fun t : Fin N ↦ x t)
  rw [sum_symbolCount] at h2
  have h3 : (∏ i, ((symbolCount (fun t : Fin N ↦ x t) i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ by positivity
  change (#(stringsWith N (symbolCount fun t : Fin N ↦ x t)) : ℝ) =
    N.factorial / ∏ i, ((symbolCount (fun t : Fin N ↦ x t) i).factorial : ℝ)
  rw [h1, Nat.cast_div h2 (by exact_mod_cast h3)]
  push_cast
  rfl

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
  have _ := hε
  have hm : ∀ i, Measurable fun ω ↦ e ω i := fun i ↦ (measurable_pi_apply i).comp he
  have h1 : ∀ i, FiniteLawEntropy (P.map fun ω ↦ round (e ω i / ε)) := fun i ↦
    (finiteLawEntropy_round_iff (hm i) ε).2 (h i)
  have := isProbabilityMeasure_map_truncate_comp (P := P) he ε
  have h2 := dependence_nonneg_and_eq_zero_iff (P := P.map fun ω ↦ truncate ε (e ω)) fun i ↦ by
    rw [marginal_map_truncate he]; exact h1 i
  simp only [dependenceAt_eq he, jointEntropyAt_eq he, entropyAt_eq (hm _)]
  refine ⟨(truncatedDependence_eq he h1).2, h2.1, h2.2.trans ?_⟩
  rw [eq_pi_marginal_iff]
  simp only [marginal_map_truncate he, map_truncate_real he, map_round_real (hm _)]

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
  have he : Measurable fun ω ↦ φ (x ω) := hφ.comp hx
  simp only [jointEntropyAt_eq he, jointEntropyAt_eq hx] at hμ ⊢
  refine (Rissanen1978.equation3_6 hx hφ hinj
    (fun ε hε ↦ (finiteLawEntropy_truncate_iff hx ε).2 (hxf ε hε))
    (fun ε hε ↦ (finiteLawEntropy_truncate_iff he ε).2 (hef ε hε)) hc).2 μ r hr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hμ ε hε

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
  obtain ⟨f, hf⟩ := hx.exists_hasEntropy
  have hm : ∀ θ, Measurable fun ω ↦ φ θ (x ω) := fun θ ↦ (φ θ).measurable.comp hx.measurable
  have hm1 : ∀ θ i, Measurable fun ω ↦ φ θ (x ω) i := fun θ i ↦ (measurable_pi_apply i).comp (hm θ)
  simp only [entropyAt_eq (hm1 _ _), dependenceAt_eq (hm _)]
  exact (Rissanen1978.minimization hf hφ fun θ i ↦
    (finiteLawEntropy_round_one_iff (hm1 θ i)).2 (h θ i)).2.1 θ' η hη

end Independence

section Linear

variable {n m : ℕ}

/-- **Equation (4.1)**. `residual c x` is the only solution `e` of `x_t + a₁ x_{t-1} + ⋯ + aₙ
x_{t-n} = e_t + b₁ e_{t-1} + ⋯ + b_m e_{t-m}`, with `x_t = e_t = 0` before the first observation. -/
theorem equation4_1 (c : Fin n ⊕ Fin m → ℝ) (x e : ℕ → ℝ) :
    (∀ t, x t + ∑ i : Fin n, c (.inl i) * lag x t i = e t + ∑ j : Fin m, c (.inr j) * lag e t j) ↔
      e = residual c x := by
  exact Rissanen1978.equation4_1 c x e

/-- The linear models are among the models of `minimization`: the correspondence between
`(x₁, …, x_N)` and `(e₁, …, e_N)` is one-to-one and preserves volumes. -/
theorem volumePreserving_residual (c : Fin n ⊕ Fin m → ℝ) (N : ℕ) :
    ∃ φ : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ), MeasurePreserving φ ∧
      ∀ (x : ℕ → ℝ) (t : Fin N), φ (fun s ↦ x s) t = residual c x t := by
  have hv := DynamicModel.volumePreserving_linear c
  refine ⟨hv.noiseMeasurableEquiv N, hv.measurePreserving_noiseEquiv N, fun x t ↦ ?_⟩
  rw [← DynamicModel.noise_linear]
  exact (DynamicModel.linear c).noiseEquiv_apply N x t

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
  have _ := hδ
  have hr : (ξ none).toNNReal ≠ 0 := by simpa using h0
  have h1 := equation4_3 N (residual (fun i ↦ ξ (some i)) x) hε hr
  rw [coe_toNNReal _ h0.le] at h1
  rw [← sum_neg_distrib, h1, totalLength]
  ring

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
  have _ := hi
  exact ⟨fun r hr ↦ (Rissanen1978.equation4_5 N x hε hδ ξ hS hr).2.2,
    Rissanen1978.equation4_6 N x hε hδ ξ hS⟩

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
  exact Rissanen1978.equation4_8 N x hε h0 hi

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
  have _ := hε
  exact Rissanen1978.equation4_9 h0.ne' hi hr hc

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
  exact Rissanen1978.equation4_10 hε h0 hi hr hc

end Linear

end Rissanen1978Challenge
