# Audit of the paper and the formalization

Paper: J. Rissanen, *Modeling by shortest data description*, Automatica 14 (1978), no. 5, pp. 465-471,
<https://doi.org/10.1016/0005-1098(78)90005-5>. The audit was made against the pages of the journal.
Page, section and equation numbers are the journal's.

Status of the formalization:

- Stated and proved are Theorem 1, equations (2.1) to (2.4), (3.2) to (3.6) and (4.1) to (4.10), and the claims of the
  running text that Section 8 lists. Of Akaike's criterion (1.1), only the relation of its first term to the likelihood is
  proved. Section 9 lists what is left out, such as the derivation of that criterion.
- The claim that the least length gives the least measure of independence in the limit of long data (E6) is proved in two
  corrected forms. For a fixed precision the models are autoregressive. In the other order of the limits the theorems,
  [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243) and [`minimizing_parameter_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L132), assume that the length is approximated by the entropies of
  the noise. This is verified for stationary ergodic data and models with `m = 0`, each used with the density of its
  stationary noise. For models with past noise (`m > 0`) and for vector processes it remains an assumption.
- The length (4.4) is a formal objective, a real-valued formula that is the length of a description only under the conditions
  of Section 6. The precisions (4.9) minimize the right side of (4.8) as printed, and the criterion (4.10) gives its least
  value, up to a factor, constants and a term that the print omits (E10). The right side of (4.8) is not the mean of the
  length up to the third order (E8).
- The results that the paper takes from other work, or uses without a reference, are proved
  (Section 2). No theorem has a cited result as a hypothesis. The approximation of the length by the entropies, above, is a
  claim of the paper itself.
- No `sorry` occurs outside the Challenge, whose statements are proved in the Solution, and no axiom
  is declared. [`scripts/Audit.lean`](../../scripts/Audit.lean) prints, for every claim of Section 8, the results from prior work
  on which it depends, and checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound) and [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice).
- The Challenge, [`palomar/Rissanen1978/Challenge.lean`](../../palomar/Rissanen1978/Challenge.lean), imports only Mathlib. It states Theorem 1,
  equations (2.4), (3.5), (3.6), (4.1), (4.4), (4.6) and (4.8) to (4.10), the claim on the minimization
  of `R_ε` (p. 469), and that the models (4.1) preserve volumes. [`palomar/Rissanen1978/comparator.json`](../../palomar/Rissanen1978/comparator.json)
  configures Comparator for it.
- Where a statement of the paper is false as printed, a corrected form is proved, or a theorem that shows why it fails,
  with a counterexample where the difference is one of substance (Sections 3, 4 and 6).
- The proofs follow the paper's. Section 7 lists the departures and the reason for each.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False statement, true for a class of models that contains those of Section 4 | the measure of independence `R_ε` and the sum of the entropies have nearly the same minimizing parameters (E5) |
| False statement, also for the linear models (4.1); true among finitely many autoregressive models in the comparison with the stable ones whose density is positive at the first values of the noise | the parameters of the least length minimize the measure of independence in the limit of many observations (E6) |
| False conclusion | the penalty of the final criterion for a redundant coefficient grows with the number of data (E12) |
| False statements, true in a corrected form | the final criterion (4.10) as the least value of the right side of (4.8): a term in the number of parameters is missing (E10); the minimum (4.6) (E7); the second derivatives before (4.7), and with them (4.7) and (4.8) (E8); the impossibility of a minimal description with the wrong model, in the limit of long strings (E2) |
| Missing hypotheses | the condition for equality in (2.1) for countably many numbers (E1); the conditions of (3.5), (3.6) and (4.8) (Section 4) |
| Imprecise statements | the minimizing parameters, which are local minimizers only and need not exist (E9); the prior distribution `1/j` (E4); the rejection of redundant parameters (E3); the rule for small coefficients, which lengthens the description for the structures `(n, 0)` (E11) |
| Misprints | E13 |

Theorem 1 and equations (2.3), (2.4), (3.2), (3.3), (4.1) to (4.5) and (4.9) hold as printed, (3.6) for data that are
not constant and have finite entropies (Section 4), and (3.5) up to a sign in one of its lines (E13). The effect of
E7 is a constant, and that of E8 is of a smaller order than the terms kept. E10 can change the choice of the structure
when a coefficient is of the order `1/√N`.

## 2. Results from prior work and how the paper uses them

### Proved in `External/` and `Basic/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Decoding is possible only if `∑ 2 ^ (-lᵢ) ≤ 1` | p. 466, reference [10] | J. J. Rissanen, *Generalized Kraft inequality and arithmetic coding* (1976), <https://doi.org/10.1147/rd.203.0198> | [`External.Rissanen1976.kraft_of_decodable`](../../Rissanen1978/External/Rissanen1976/ArithmeticCode.lean#L212) | the Kraft-McMillan inequality of Mathlib |
| Arithmetic coding: lengths that are not integers | p. 466, reference [10] | the same | [`External.Rissanen1976.arithmeticCode_spec`](../../Rissanen1978/External/Rissanen1976/ArithmeticCode.lean#L184) | disjoint intervals of the strings, as in the Shannon-Fano-Elias code; the source's own argument was not available |
| The entropy of truncated variables: `H_ε + N log ε → h` for a density of entropy `h` | not used by the paper; the corrected claims of p. 469 need it | A. Rényi, *On the dimension and entropy of probability distributions* (1959), <https://doi.org/10.1007/BF02063299> | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) | Lebesgue's differentiation theorem on the cells and Fatou's lemma |
| The entropy per value of the output of a filter: that of the input plus the mean of `log` of the absolute frequency response | not used by the paper; the corrected claim on the limit `N = ∞`, p. 469, needs it | C. E. Shannon, *A mathematical theory of communication* (1948), Theorem 14, <https://doi.org/10.1002/j.1538-7305.1948.tb00917.x> | [`InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/OutputDensity.lean#L298) | proved in the library `InformationTheory`, which this project requires, with the factor `1/(2W)` in place of the printed `1/W` |

Rényi's theorem is used for the corrected claim on the minimization of `R_ε` (E5), for the approximation of the
length (E6), for the models of increasing complexity (p. 468), and to show that `μ = ε` will do in (3.6) when the
variables have densities. Shannon's theorem is used for the autoregressive models of E6. The paper uses the results of [10]
through their statements only. The article [10] could be
consulted only through its abstract, and Rényi's article only through later accounts of its theorem (Section 10).

### Assumed

None.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Stirling's formula | p. 467 | `Stirling.le_factorial_stirling` and the bounds [`log_factorial_bounds`](../../Rissanen1978/Section2/TypeClass.lean#L94) |
| The frequencies of the symbols of an independent source converge | p. 466 | the strong law of large numbers of Mathlib, in [`frequency_tendsto_of_independent`](../../Rissanen1978/Section2/SymbolCodes.lean#L188) |
| The ergodic theorem | p. 467, `kᵢ/N → pᵢ`; p. 469, the approximation of the length | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371) |
| Taylor's formula of the second order | p. 470 | [`ContDiffAt.exists_abs_sub_le_of_fderiv_eq_zero`](../../Rissanen1978/Basic/Analysis/SecondOrderTaylor.lean#L38) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Gibbs's theorem [7] | Theorem 1 | correct for finitely many numbers; the extension to countably many needs a condition for equality in (2.1) (E1) |
| Kraft's inequality and arithmetic coding [10] | pp. 466 and 467 | correct |
| Akaike's criterion [2], [3] | (1.1) | correct, with the factor 2 of the log-likelihood left out in the words (E13) |
| Schwarz's criterion [4] | p. 471 | correct |

The references [1], [5], [6], [8], [9], [11], [12] and [13] give context, and no argument uses more
than their notions.

## 3. Errors and gaps in the paper

### E1. Section 2, p. 466: Theorem 1 for countably many numbers

"We need this theorem extended to countably many of the `pᵢ`'s. The same proof is applicable provided
that `∑ pᵢ < ∞`." The inequalities extend, and so does the condition for equality in (2.2). The
condition for equality in (2.1) does not: when the entropy `-∑ pᵢ log pᵢ` is infinite, both sides of
(2.1) are infinite for every `q`. An example has `2^(2^k)` numbers equal to `2^(-(2^k + k + 1))` for each
`k ≥ 0`.

[`theorem1_countable`](../../Rissanen1978/Section2/Gibbs.lean#L201) has the condition that the entropy is finite in the one clause that needs it, and
[`theorem1_countable_counterexample`](../../Rissanen1978/Section2/InfiniteEntropy.lean#L81) is the example. In Section 3 the paper applies the extension to
(2.2) only, which needs no condition ([`dependence_nonneg_and_eq_zero_iff`](../../Rissanen1978/Section3/Independence.lean#L126)).

### E2. Section 2, p. 467: describing strings with the wrong model

The encoder who assigns the first binary numbers to the strings with the numbers `kᵢ' = qᵢ N` of his
model "will have to spend longer codes for some of the 'right' strings with an increased mean per symbol
length as the result", and "it is impossible to describe strings in the minimal way unless the model
agrees with the true probabilities".

For each length `N` this is correct ([`wrongModel_mean_lt`](../../Rissanen1978/Section2/WrongModel.lean#L51), [`minimal_for_at_most_one`](../../Rissanen1978/Section2/WrongModel.lean#L68)). The section,
however, reads (2.1) as "a limiting mean per symbol length inequality", and in the limit `N → ∞` the
conclusion fails in two ways:

- if the right strings receive the numbers that follow those of the wrong ones, their mean length per
  symbol tends to the larger of `H(p)` and `H(q)` ([`wrongModel_tendsto`](../../Rissanen1978/Section2/WrongModel.lean#L101)), and nothing is lost when
  `H(q) ≤ H(p)`;
- one code, chosen without any knowledge of the source, has the limit `H(p)` for every `p`
  ([`universal_code`](../../Rissanen1978/Section2/WrongModel.lean#L220)): it numbers the strings in the order of the size of their classes, of which there
  are at most `(N + 1)^n`.

The first interpretation of (2.1), in which the encoder allots `-log₂ qᵢ` bits to each symbol, is not
affected ([`perSymbolLength_model`](../../Rissanen1978/Section2/SymbolCodes.lean#L84)).

### E3. Section 2, p. 467: redundant parameters

"[M]ulti-variable linear systems have non-redundantly parameterized canonical forms, which the minimum
description length principle automatically forces one to select […] Indeed, if there are redundant parameters
then their description costs bits without reducing the right hand side of (2.1)." When parameters are added
to a description and change nothing else, the length increases ([`redundant_parameters`](../../Rissanen1978/Section3/Length.lean#L123)). A redundant
parameterization can also be another one, with other values of the parameters, and it can then have the
shorter description by (3.4). The model `x_t + x_{t-1} + x_{t-2} + x_{t-3} = e_t` of the structure `(3, 0)` and
the model `x_t - x_{t-4} = e_t - e_{t-1}` of the structure `(4, 1)`, which has a common factor, describe the same
relation. With the same precision `δ < 2/5` for all the parameters, the second one is shorter, because three of
its coefficients are zero and their terms are dropped ([`redundant_shorter`](../../Rissanen1978/Section4/Structure.lean#L237)).

### E4. Section 3, p. 468: the prior distribution `1/j`

The length `log |ξᵢ| / δᵢ` of a parameter "corresponds […] to an assumed a priori distribution […] which
for the integer `j` assigns the probability `1/j`". The numbers `1/j` have an infinite sum, so that they
are not probabilities. In terms of codes, no decodable code of the positive integers has codewords of
at most `log₂ j + C` bits, for any constant `C` ([`no_prior_one_div`](../../Rissanen1978/Section3/Length.lean#L160)). The length `L(θ)` is therefore too
small by an amount that is not bounded, beside the signs that the paper mentions. J. Rissanen gave a
length without this defect in *A universal prior for integers and estimation by minimum description
length* (1983).

The formalization states the length (3.4) as the paper defines it.

### E5. Section 3, p. 469: the minimization of the measure of independence

"Because `H_μ(x₁, …, x_N)` is not dependent on the model we conclude that for small `ε`, `R_ε(e₁, …, e_N)` is
minimized with good approximation by the same parameter values as the sum `∑ H_ε(eᵢ)`." By (3.5) the two
differ by `H_ε(e₁, …, e_N)`, and the paper replaces this entropy by `ρ_ε H_μ(x₁, …, x_N)` with `ρ_ε → 1`. The
replacement does not remove the dependence on the model. The number `μ` is "determined so that the ratio […] is
as near to one as possible", for the noise of the model in question, so that `μ` and `H_μ(x₁, …, x_N)` depend on
the model. With one `μ` for all the models, such as `μ = ε`, the ratio still tends to one when the variables have
densities and finite entropies ([`tendsto_ratio_of_density`](../../Rissanen1978/Section3/Ratio.lean#L239)), but as both entropies tend to infinity, a ratio near one leaves a
difference that depends on the model: `H_ε(e₁, …, e_N) - H_ε(x₁, …, x_N)` tends to
`h(e₁, …, e_N) - h(x₁, …, x_N)`, the mean of the logarithm of the Jacobian of the function from `x` to `e`. The sum
`∑ H_ε(eᵢ)` varies with the model by amounts of the same order.

The claim fails for the models (3.2) in general. [`minimization_counterexample`](../../Rissanen1978/Section3/Counterexample.lean#L252) compares, for two
observations, the models

- `x_t = 2 e_t`, and
- `x_t = e_t + 1` if `x_{t-1} ≥ 1`, and `x_t = e_t` otherwise.

For data whose noise in the second model is uniform on `[0, 2) × [0, 1)`, as `ε → 0` the sum of the
entropies is smaller for the first model by `log 2`, and `R_ε` is smaller for the second one by `log 2`. In the
second model the noise is independent, so that `R_ε` is `0` for every `ε`.

The claim is true for the models for which the function from `x` to `e` preserves volumes, in the comparison with
each fixed model, and uniformly for finitely many models ([`minimization`](../../Rissanen1978/Section3/Truncation.lean#L182), [`minimization_models`](../../Rissanen1978/Section3/Truncation.lean#L233)). These include the
models in which `x_t` is `e_t` plus a function of the past, such as the linear models (4.1)
([`DynamicModel.volumePreserving_linear`](../../Rissanen1978/Section3/Model.lean#L147)). The results of Section 4 are not affected. In
general, `∑ H_ε(eᵢ)` has to be corrected by the mean of the logarithm of the Jacobian, which is also what
the length of the data written with one precision `μ` requires.

### E6. Section 3, p. 469: the least length in the limit of many observations

"This sum, when divided by `N`, approximates almost surely as `N → ∞` the first and the dominant term in
the length expression (3.3), and therefore the minimizing parameter of the length (3.3) also minimizes in
the limit `N = ∞` the measure of independence `(1/N) R_ε(e₁, …, e_N)`."

*The first part.* The paper gives no argument and states no conditions. The claim needs

- a law of large numbers for the noise that each model assigns to the data, also for the wrong models;
- that the density `p_β` of the model is the density of that noise: otherwise the limit is
  `-∫ p log p_β` and not the entropy ([`noiseLength_limit_wrongModel`](../../Rissanen1978/Section3/Limit.lean#L128)), so that the parameters `β` have to
  be optimal for each `α`;
- small `ε`, when `p` is the density of `e_t` as in (3.4): `-log ε p(e_t)` has the mean `h(p) - log ε`, and
  `H_ε(e_t)` exceeds it by an amount that tends to zero with `ε`. When `ε p(e_t)` stands for the probability of the
  truncated value, as in (3.5), the mean is `H_ε(e_t)` itself.

[`noiseLength_limit`](../../Rissanen1978/Section3/Limit.lean#L111) proves it for stationary ergodic noise.

*The second part* is false, also for the linear models (4.1). For each `N` the function from the data to the noise
preserves volumes, so that for small `ε` the entropy `H_ε(e₁, …, e_N)` is nearly the same for all these models. But how
small `ε` has to be depends on `N`. For a fixed `ε` and `N → ∞`, the limit of `(1/N) H_ε(e₁, …, e_N)` can depend on the
model, because the stationary noise of a model can have more entropy per value than the data.
[`minimizing_parameter_fixed_counterexample`](../../Rissanen1978/Section3/UnstableModel.lean#L621) compares the models

- `x_t = e_t`, and
- `x_t = 2 x_{t-1} + e_t`,

for the data `x_t = -∑_{j ≥ 1} 2^(-j) u_{t+j}`, where the `u_t` are independent and uniform on `[-1/2, 1/2]`. The noise of the
second model is `e_t = u_t`, except at the first time. The data lie in the same interval without being uniform, so
that their entropy is smaller than that of `u_t`. For all small `ε`, almost surely for all large `N`, the first model
therefore has the shorter length, and the second one has the smaller `(1/N) R_ε`, by at least a number `c > 0` that does
not depend on `ε` and `N`. The claim fails for these data also when the coefficient of `x_{t-1}` ranges over all real
numbers: the length is then least near `x_t = 0.49 x_{t-1} + e_t`, for which `(1/N) R_ε` tends to about 0.17 as `N → ∞`
and `ε → 0`, against 0 for the second model (computed, not formalized).

What holds in place of the claim, for finitely many models:

- At a fixed small precision, a model whose length is at most that of a model `θ'` has a measure of independence at
  most that of `θ'`, up to the excess `c` of the entropy per value of the stationary noise of `θ'` over that of the
  data, and an arbitrarily small number ([`minimizing_parameter_fixed`](../../Rissanen1978/Section3/FixedPrecision.lean#L66), for stationary ergodic data and models with `m = 0`
  that preserve volumes).
- For an autoregressive model the excess is zero when `1 + a₁ z + ⋯ + aₙ zⁿ` has no zero in the open unit disc. This
  holds for the stable models, which have no zero in the closed disc, and also for models such as
  `x_t = x_{t-1} + e_t`. The model with the least length is therefore at most as dependent as each of these models, up to
  an arbitrarily small number, in the order of the limits of the paper ([`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292), for data with a
  finite second moment and an entropy per value that is not `-∞`). For a polynomial with zeros `z_j` in the open disc,
  Shannon's theorem and Jensen's formula give the excess `∑ log (1/|z_j|)`, which is `log 2` in the example; this is not
  formalized.
- In both, the comparison is for the data at which the density of `θ'` is positive at the first values of its noise. For
  a normal density these are all data. The initial conditions `x_i = 0` give these values another distribution than the
  later ones, and a value at which the density vanishes makes the length infinite. Take the stationary data `x_t = x_{t-1}/2 + u_t`, with `u_t` as above. The noise of
  the model `x_t = x_{t-1}/2 + e_t` is independent. But its first value `e₁ = x₁` lies outside `[-1/2, 1/2]` with a
  probability of about 0.14, and the model `x_t = e_t` then has the shorter length for every `N` (by hand, not
  formalized).
- In the other order of the limits, with the precision of the measure below a bound that depends on `N`, the claim
  holds for finitely many models that preserve volumes, if the first term of the length is approximated by the entropies as in
  the first part ([`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243)). The hypotheses are that this term is at least about the mean of the
  entropies for each model, and that for the best `β` it approximates this mean and the density is positive at the
  values of the noise. For stationary ergodic data and the models with `m = 0`, [`noiseLength_lower_of_stationary`](../../Rissanen1978/Section3/Limit.lean#L375) proves
  the first one for densities that are positive everywhere, and [`noiseLength_approx_of_stationary`](../../Rissanen1978/Section3/Limit.lean#L362) the approximation for
  the density of the stationary noise. That this density is positive at the first values of the noise is a condition
  here too. For the models with `m > 0` and for vector processes the hypotheses are not verified (Section 9).

### E7. Equation (4.6), p. 470

The right side has a summand `-1/2` that does not belong there. At `r̂ = (1/(N+2)) ∑ e_t²` the second term of
(4.4) is `(N + 2)/2`, and the length is

`(N+2)/2 · (1 + ln r̂) + ∑ ln (|ξᵢ|/δᵢ) + (N/2) ln (2π/ε²) + ln (1/δ₀) + ln (n+1)(m+1)`

([`equation4_6`](../../Rissanen1978/Section4/Minimum.lean#L164), [`equation4_6_printed_ne`](../../Rissanen1978/Section4/Minimum.lean#L180)). The error is a constant and has no effect on what follows.
The formula is for coefficients that are not zero (E9).

### E8. The second derivatives, p. 470, and equations (4.7) and (4.8)

"Within an error of order `O(Δ/N)` we may replace `L` by the first two terms in (4.4) when calculating
the double derivatives". The remainders do not depend on the errors `Δ`. Relative to the first two terms of (4.4), those of `∂²L/∂ξ₀²` and
`∂²L/∂ξᵢ²` are of the order of one in `N`, and the mixed derivative is not zero. At minimizing parameters ([`secondDerivatives`](../../Rissanen1978/Section4/Minimum.lean#L275)),

- `∂²L/∂ξ₀² = (N + 2) / (2 r̂²)`, with no remainder. The first two terms of (4.4) alone would give
  `(N + 4) / (2 r̂²)`;
- `∂²L/∂ξᵢ∂ξⱼ = (N + 2)/2 · ∂² ln r̂/∂ξᵢ∂ξⱼ + 2 / ((N + 2) ξ̂ᵢ ξ̂ⱼ) - [i = j] / ξ̂ᵢ²`, with a remainder of the
  order `1/N` for `i ≠ j` and of the order of one for `i = j`;
- `∂²L/∂ξ₀∂ξᵢ = 1 / (r̂ ξ̂ᵢ)`, which is never zero ([`partial₂_none_some_ne_zero`](../../Rissanen1978/Section4/Minimum.lean#L316)). It comes from the
  coefficients minimizing the sum of (4.6), in which the terms `ln |ξᵢ|` shift them from the least
  squares.

Equation (4.7) then has the additional terms
`(Δ₀/r̂) ∑ Δᵢ/ξ̂ᵢ + (∑ Δᵢ/ξ̂ᵢ)² / (N + 2) - ½ ∑ Δᵢ²/ξ̂ᵢ²` ([`equation4_7`](../../Rissanen1978/Section4/Criterion.lean#L86)). In the mean over independent errors
the mixed terms vanish, and (4.8) lacks `∑ δᵢ²/24 · (2 / ((N + 2) ξ̂ᵢ²) - 1/ξ̂ᵢ²)` ([`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121)). At the
precisions (4.9) and for `δ̂ᵢ ≤ |ξ̂ᵢ|`, this is at most `1/24` for each coefficient, and it is of the order
`1/N` when the coefficients and the derivatives `∂² ln r̂/∂ξᵢ²` stay away from zero.

Equations (4.9) and (4.10) concern the right side of (4.8) as printed, [`meanLength`](../../palomar/Rissanen1978/Challenge.lean#L154), without this sum. The sum changes the
terms of the second order in the precisions of the coefficients, so that the precisions (4.9) do not minimize the
length with it. When it is kept, `κᵢ = ∂² ln r̂/∂ξᵢ²` is replaced by

`κᵢ' = (2/(N + 2)) ∂²L/∂ξᵢ² = κᵢ (1 - N / (12 (N + 2) ρᵢ²))`, with `ρᵢ = |ξ̂ᵢ|/δ̂ᵢ`

([`correctedCurvature_eq`](../../Rissanen1978/Section4/Criterion.lean#L451), [`correctedCurvature_eq_mul`](../../Rissanen1978/Section4/Criterion.lean#L523)). If these numbers are positive, the best precisions of the coefficients are
`√(24 / ((N + 2) κᵢ'))`, larger than those of (4.9), and that of the variance is the same ([`equation4_9_corrected`](../../Rissanen1978/Section4/Criterion.lean#L473)). The least
value is that of (4.10) with `κᵢ'` for `κᵢ` ([`equation4_10_corrected`](../../Rissanen1978/Section4/Criterion.lean#L508)), so that the criterion changes by
`∑ ln (1 - N / (12 (N + 2) ρᵢ²))`. For a coefficient of at least the size of its precision, `ρᵢ ≥ 1`, its term is between
`ln (11/12) ≈ -0.09` and `0`.

Neither (4.9) and (4.10) nor their forms with the second sum are theorems on the least value of the mean itself: [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121) bounds the remainder by a multiple of the
third power of the precisions, with a constant that depends on `N` and on the data.
The second sum completes the terms of the second order in the precisions for a given `N`. At the precisions (4.9)
the terms of the fourth order, which (4.8) leaves out too, are also of the order `1/N`: the variance alone adds
about `2.7 / (N + 2)`.

### E9. Section 4, p. 470: the minimizing parameters

"Let `ξ̂ᵢ` be the minimizing parameters for a given pair `n` and `m`." The length (4.6) has no least value when
there is a coefficient: the term `ln |ξᵢ|/δᵢ` tends to `-∞` as `ξᵢ → 0`
([`totalLength_withBestVar_not_bddBelow`](../../Rissanen1978/Section4/Example.lean#L84)). The criterion (4.10) as a function of all the parameters, by whose
minimization "we may also determine all the parameters" (p. 471), can also be unbounded below
([`criterionU_not_bddBelow`](../../Rissanen1978/Section4/Example.lean#L258)). The rule that a term with `|ξᵢ|/δᵢ < 1` is dropped (p. 468) removes this
defect of the length, but not from the formulas (4.4) and (4.6), and it makes the length not
differentiable. At a coefficient that is exactly zero the formal objective has a finite value, since `log 0 = 0` in Lean:
the term counts as dropped. This value is not the limit of the values nearby, and the Challenge states (4.6) for
coefficients that are not zero.

The formalization takes `ξ̂` to be a local minimizer with nonzero coefficients. The derivation of (4.7) to
(4.10) uses no more, and [`isLocalMin_totalLength_example`](../../Rissanen1978/Section4/Example.lean#L192) gives an instance. Such a minimizer does not always
exist. For one autoregressive coefficient it exists only if the correlation of successive data has at least the
absolute value `2 √(N + 3) / (N + 4)`, about `2/√N` ([`correlation_of_isLocalMin`](../../Rissanen1978/Section4/SmallCoefficient.lean#L175)). For white noise and large `N`
this has a probability of about 5 percent. When a parameter is redundant, which is the case that the criterion
has to recognize, `ξ̂` and with it (4.7) to (4.10) are therefore usually not defined.

### E10. Equation (4.10), p. 471: the final criterion

"The corresponding minimum gives our final criterion". Twice the minimum of the right side of (4.8), as
printed, over the precisions is

`U(x, n, m, ξ̂) + N + 2 + N ln (2π/ε²) - (n + m + 1)(ln 24 - 1)`

([`equation4_10`](../../Rissanen1978/Section4/Criterion.lean#L410)). The factor 2 and the terms in `N` and `ε` have no effect on the choice of a model.
With the second sum of E8 the second derivatives in `U` change, and the last term stays the same. The last
term depends on the structure: the precisions (4.9) contribute `-ln 24` for each parameter through
`ln (1/δ̂ᵢ²)`, and the bracket of (4.8) contributes `1`. The criterion that the derivation gives has the
penalty `ln (N + 2) - (ln 24 - 1)` for each parameter in place of `ln (N + 2)`, where `ln 24 - 1 ≈ 2.18`. The
omitted term is larger than `2 ln (n + 1)(m + 1)`, which the paper keeps and calls unimportant: already for the
structure `(1, 0)` the two are `4.36` and `1.39`. The difference does not grow with `N`. It is of the size of the whole
charge of a coefficient of the order `1/√N` (E12), for every `N`:

- with `U` as printed, a coefficient that is kept, `|ξ̂ᵢ| ≥ δ̂ᵢ`, adds at least `ln 24 ≈ 3.18`, more than the `2`
  of Akaike's criterion ([`akaike_lt_criterionU`](../../Rissanen1978/Section4/Comparison.lean#L114));
- with the term restored, it adds `1 + 2 ln (|ξ̂ᵢ|/δ̂ᵢ)`, which is less than `2` for `|ξ̂ᵢ| < √e δ̂ᵢ`
  ([`criterionU_corrected_eq_ratio`](../../Rissanen1978/Section4/Comparison.lean#L244)).

The third term of (4.10) alone exceeds Akaike's `2k` from `N = 6` on ([`akaike_penalty_lt`](../../Rissanen1978/Section4/Comparison.lean#L133)), and with the
term restored from `N = 64` on ([`akaike_penalty_lt_corrected`](../../Rissanen1978/Section4/Comparison.lean#L220)). What the second and
the third term together charge for a redundant coefficient is another matter (E12).

### E11. Section 4, p. 471: small coefficients

When the precision (4.9) exceeds the coefficient, "`ξ̂ᵢ` is to be written as 0, and the corresponding term in the
sum in (4.10) is to be dropped. Moreover, the number of parameters in the third term is to be reduced by one."
The paper does not say that the variance `r̂` changes with the coefficient, and the rule does not follow from the
principle: for a coefficient of a structure `(n, 0)` it lengthens the description. Let `ρ = |ξ̂ᵢ|/δ̂ᵢ`. For such a
coefficient, with the other coefficients unchanged, writing `0` lengthens the description of the noise by
`(N + 2)/2 · ln (1 + (2 + 12 ρ²)/(N + 2) + 2/(N + 2)²)`, which is about `1 + 6 ρ²` and always more than `1/2`. Keeping
the coefficient costs `ln ρ + 1/2` in the right side of (4.8), at most `1/2` for `ρ ≤ 1`
([`length_of_zero_coefficient`](../../Rissanen1978/Section4/SmallCoefficient.lean#L88)). This cost is that of (4.8), for errors that are uniform; a coefficient with `ρ < 1/2` that is
rounded to the nearest multiple of `δ̂ᵢ` becomes `0` in any case.

For a moving-average coefficient the rule can do either. With `N = 5`, the data `(1, 0, 0, 1, -1)` and the structure `(0, 1)`,
the only minimizer is `b ≈ 0.920`, with `ρ ≈ 0.64`. There `∑ e_t² ≈ 4.06`, and it is `3` for `b = 0`, so that writing `0`
shortens the description. This example is computed and not formalized.

That the ratio can be less than one, as the paper says, is shown by an example ([`example_ratio_lt_one`](../../Rissanen1978/Section4/Example.lean#L242)). Taken
literally, the reason that the paper gives, that `∂² ln r̂/∂ξᵢ²` is independent of `|ξ̂ᵢ|`, does not hold in general
([`partial₂_log_varHat_two`](../../Rissanen1978/Section4/Example.lean#L155)); the conclusion does not depend on it.

### E12. Conclusions, p. 471: the penalty for too many parameters

The criterion "also has terms that penalize an over parameterization. These terms differ from the corresponding
term in Akaike's criterion, and they penalize the over parameterization more strongly, in particular, for large
samples." The third term of (4.10) grows with `N` ([`akaike_penalty_lt`](../../Rissanen1978/Section4/Comparison.lean#L133)), but when a coefficient is redundant the second
term falls by as much, since `ξ̂ᵢ²` is then of the order `1/N`. Together the two terms charge a coefficient
`ln (24 ρ²)`, with `ρ = |ξ̂ᵢ|/δ̂ᵢ` ([`criterionU_eq_ratio`](../../Rissanen1978/Section4/Comparison.lean#L81)), which does not grow with `N` for a redundant coefficient. For
`N ≥ 10` this is always less than what an autoregressive coefficient saves in the first term
([`penalty_lt_gain`](../../Rissanen1978/Section4/SmallCoefficient.lean#L270), for the structures `(n, 0)`). So, for `N ≥ 10`, whenever minimizing parameters of the structure
`(1, 0)` exist (E9), (4.10) prefers it to `(0, 0)`, whatever the data ([`criterionU_lt_of_isLocalMin`](../../Rissanen1978/Section4/SmallCoefficient.lean#L309)). For small `N` it
need not: for the data `(1, 1, 1)` the minimizing coefficient is about `-0.88`, and (4.10) is larger for `(1, 0)` by about
0.84.

For white noise the structure `(1, 0)` is therefore preferred with a probability that does not tend to zero as `N → ∞`.
The limits below follow from the central limit theorem and are not formalized. Such minimizing parameters exist with a
probability that tends to that of `|Z| ≥ 2` for a normal variable `Z`, about 4.6 percent. With the rule that small
coefficients are written as `0` (E11) the coefficient is kept with a probability that tends to about 0.02 percent. When
the least squares estimate is used for `ξ̂₁` instead, the two limits are about 37 percent, because (4.10) is small also for
`ξ̂₁` near `0`, and 0.05 percent. For Akaike's criterion the limit is 15.7 percent.

With the rule the penalty is thus stronger than Akaike's, but not increasingly so for large samples. In no reading is the
correct structure estimated consistently, which is the defect that the paper finds in the maximum likelihood criterion
(p. 468). The first and the third term alone, Schwarz's criterion, do estimate it consistently (E. J. Hannan 1980,
Section 10). The term restored in E10 makes the penalty smaller still: with the least squares estimate, `(1, 0)` would be
preferred for white noise with a probability that tends to one. D. P. Foster and R. A. Stine (1999) describe the
effect for a code of this kind (Section 10).

### E13. Misprints

| Where | Printed | Should be | Lean |
| --- | --- | --- | --- |
| p. 465 | `E_x B(f·), g(·))` | `E_x B(f(·), g(·))` | |
| (1.1), p. 465 | "`N log r` is the minimized log-likelihood function (with opposite sign and within a constant)" | twice this function | [`equation1_1`](../../Rissanen1978/Section4/Comparison.lean#L41) |
| p. 466 | "a shorted description length" | "a shortest description length" | |
| p. 467 | `(P(x₁, x₂, …,)` | `P(x₁, x₂, …)` | |
| p. 467 | "Boltzman" | "Boltzmann" | |
| (3.4), p. 468 | `L(e/θ) = ∑ log ε^q p_β(e_t)` | `-∑ log ε^q p_β(e_t)`, as in (4.3) | [`noiseLength_nonneg`](../../Rissanen1978/Section3/Length.lean#L97) |
| p. 468 | "`±10⁻³/2`, i.e., with two decimal digits" | three decimal digits | [`precision_three_digits`](../../Rissanen1978/Section3/Length.lean#L194) |
| (3.5), p. 469, the line before the last | `-∑ ε^N p(e₁, …, e_N) log ε^N p(e₁, …, e_N)` as the last summand | the same with the sign `+` | [`equation3_5_density`](../../Rissanen1978/Section3/Independence.lean#L155) |
| p. 470 | "a codeword of length `-ln h_r(e_t)`" | `-ln ε h_r(e_t)`, as in (4.3) | [`equation4_3`](../../Rissanen1978/Section4/Minimum.lean#L21) |
| p. 470 | "`Δᵢ = ξᵢ - ξ̂ᵢ` lies in the interval `[ξ̂ᵢ - δᵢ/2, ξ̂ᵢ + δᵢ/2]`" | `[-δᵢ/2, δᵢ/2]`, as in (4.8) | [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121) |
| p. 470 | "`Δ = maxᵢ(Δᵢ)`" | `maxᵢ \|Δᵢ\|` | [`equation4_7`](../../Rissanen1978/Section4/Criterion.lean#L86) |
| (4.8), p. 470 | `∂₀²/r̂²` | `δ₀²/r̂²` | [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121) |
| p. 471 | "`∂² ln r̂/ξ̂ᵢ²`" | `∂² ln r̂/∂ξ̂ᵢ²` | |
| p. 471 | "the number of bus" | "the number of bits" | |
| p. 471 | "the negative of the likelihood function as the dominant term" | the negative of the log-likelihood function | [`first_term_dominates`](../../Rissanen1978/Section4/Comparison.lean#L197) |

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 1 for countably many numbers, equality in (2.1), p. 466 | the entropy of `p` is finite | [`theorem1_countable_counterexample`](../../Rissanen1978/Section2/InfiniteEntropy.lean#L81) | in the clause concerned of [`theorem1_countable`](../../Rissanen1978/Section2/Gibbs.lean#L201) |
| (3.5), p. 469 | the truncated variables have finite entropies | otherwise the right side can be `∞ - ∞` | `FiniteLawEntropy` for each variable in [`equation3_5`](../../Rissanen1978/Section3/Independence.lean#L93) |
| (3.6), p. 469 | the truncated vectors have finite entropies, the data are not constant, and `μ` is chosen among the positive precisions at which the data have a positive entropy | otherwise the ratio is not defined: it can be `∞/∞` or `0/0` for every `μ`, and its denominator vanishes when `μ` is so large that all the data are rounded to the same value | in [`equation3_6`](../../Rissanen1978/Section3/Ratio.lean#L149) |
| the parameters that minimize `R_ε` and `∑ H_ε(eᵢ)`, p. 469 | the models preserve volumes | [`minimization_counterexample`](../../Rissanen1978/Section3/Counterexample.lean#L252) | `MeasurePreserving (φ θ)` in [`minimization`](../../Rissanen1978/Section3/Truncation.lean#L182), [`DynamicModel.VolumePreserving`](../../Rissanen1978/Section3/Model.lean#L130) in [`minimization_models`](../../Rissanen1978/Section3/Truncation.lean#L233) |
| the least length and `(1/N) R_ε` in the limit `N = ∞`, p. 469 | the polynomial `1 + a₁ z + ⋯ + aₙ zⁿ` of the model of the comparison has no zero in the open unit disc | [`minimizing_parameter_fixed_counterexample`](../../Rissanen1978/Section3/UnstableModel.lean#L621) | in [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) |
| the same | the density of the model of the comparison is positive at the first values of its noise | the data `x_t = x_{t-1}/2 + u_t` of E6, by hand | in [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) |
| the same | the data are stationary and ergodic with a finite second moment and an entropy per value that is not `-∞`; there are finitely many models, each with the density of its stationary noise | the paper states no conditions; these are what its limits and Shannon's theorem use, and they are not claimed to be necessary | in [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) |
| (4.8), p. 470 | the errors `Δᵢ` are independent, or at least uncorrelated; the paper assumes each to be uniform | with `Δᵢ = Δ₀ δᵢ/δ₀`, the mixed terms of (4.7) have a mean that is not zero | the mean over the box of all errors in [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| (2.4) | the source is ergodic: only the convergence `kᵢ/N → pᵢ` is used | [`equation2_4`](../../Rissanen1978/Section2/TypeClass.lean#L202); [`equation2_4_ergodic`](../../Rissanen1978/Section2/TypeClass.lean#L218) for an ergodic source |

## 6. How the formalization reads the paper

General choices:

- The data `x₁, x₂, …` are a sequence `x : ℕ → ℝ`, with `x t` for `x_{t+1}`. The initial conditions
  `x_i = e_i = 0` for `i < 1` are in the definition `lag`.
- The parameters `(ξ₀, ξ₁, …)` of the structure `(n, m)` are indexed by `ParamIndex n m`: `none` for the
  variance `ξ₀ = r`, `some (.inl i)` for the coefficients `a`, `some (.inr j)` for the coefficients `b`.
- Logarithms are natural in Sections 3 and 4, and binary in Section 2 where the paper counts bits.
- Division and the logarithm of real numbers are total functions in Lean, with `a / 0 = 0`, `log 0 = 0` and `log (-a) = log a`. The
  theorems of the Challenge exclude the arguments at which these values would matter: the precisions and variances are
  positive, the entropies in the denominators of (3.6) are positive, and the coefficients are not zero from (4.6) on.
  The exception is the identity [`Rissanen1978Challenge.equation4_4`](../../palomar/Rissanen1978/Challenge.lean#L282), which admits coefficients that are zero; their terms
  are `log 0 = 0`.
  Some lemmas of the library are more general. For the precision `ε = 0` every number is rounded to `0`, all entropies vanish,
  and (3.5) says nothing about the variables. A negative precision `-ε` gives the multiples of `ε` in the opposite order, and
  rounds a number halfway between two multiples down instead of up.
- In Theorem 1 the logarithms have values in the extended real numbers, with `log 0 = -∞`, so that (2.1)
  and (2.2) are meant literally when some `qᵢ` is zero.
- The lengths that are compared in the limit `N = ∞` are extended numbers too ([`extNoiseLength`](../../Rissanen1978/Section3/Length.lean#L40)): a model whose density
  vanishes at a value of the noise has an infinite length. As a real number ([`noiseLength`](../../Rissanen1978/Section3/Length.lean#L22), [`noiseLength_limit`](../../Rissanen1978/Section3/Limit.lean#L111)), with
  `log 0 = 0`, the length is that of the paper when the density is positive at the values of the noise.

Section 2:

- A binary number has the length `Nat.size` of its binary expansion, `0` being written with no digit. The
  paper's bounds on the lengths of a one-to-one code (p. 467) hold for binary numbers, which is how the paper
  explains them ("the first 16 integers in binary"): [`oneToOne_numbers`](../../Rissanen1978/Section2/OneToOne.lean#L56). If the codewords are arbitrary words
  of binary digits, one bit less can suffice ([`oneToOne_words`](../../Rissanen1978/Section2/OneToOne.lean#L166), [`oneToOne_words_example`](../../Rissanen1978/Section2/OneToOne.lean#L186)). The strict inequality
  of [`wrongModel_mean_lt`](../../Rissanen1978/Section2/WrongModel.lean#L51) depends on this reading when both classes consist of one string: with `0` counted as one
  digit, `0` and `1` have the same length.
- "About half", "about `log₂ S`" and "and so on" are explicit bounds: at least the fraction `1 - 2^(-j)` of the
  codewords have at least `log₂ S - j` bits, and the mean is between `log₂ S - 2` and `log₂ S + 1` for the first
  `S` numbers.
- `O(log N / N)` before (2.4) is the bound `2 (n + 1) log₂ N / N`, for `N ≥ 2`.

Section 3:

- The model (3.2) is `DynamicModel n m`: for all past values, an invertible function of `e_t`.
- A variable "truncated to `±ε/2`" is rounded to the nearest multiple of `ε`.
- "The description length of any joint distribution" (p. 468) is the length of the shortest word that a given decoder turns
  into it ([`descriptionLength`](../../Rissanen1978/Section3/Marginals.lean#L45)), for any decoder.
- (3.6) is stated for a noise that is a one-to-one measurable function of the data ([`equation3_6`](../../Rissanen1978/Section3/Ratio.lean#L149)), and for the
  models (3.2) ([`equation3_6_model`](../../Rissanen1978/Section3/Ratio.lean#L214)). The ratio is defined for the precisions `μ > 0` at which the
  data have a positive entropy, and there are some since the data are not constant. That `μ` makes the ratio "as near to one as
  possible" means that it is one of them, and that no other one gives a ratio nearer to one by more than an error that
  tends to zero with `ε`, since a best `μ` need not exist.
- In the claims on the minimization of `R_ε` the data have a joint density of finite entropy ([`HasEntropy`](../../Rissanen1978/Section3/Truncation.lean#L60);
  [`HasFiniteEntropy`](../../palomar/Rissanen1978/Challenge.lean#L96) in the Challenge), and each value of the noise, rounded to an integer, has a finite entropy, so that
  the noise is regular ([`IsRegular`](../../Rissanen1978/Section3/Truncation.lean#L67)). If a variable rounded to integers has infinite entropy, so has the variable
  truncated with any precision.
- "Minimized with good approximation by the same parameter values": for each model `θ'`, each `η > 0` and all small
  `ε`, every model whose sum `∑ H_ε(eᵢ)` is at most that of `θ'` has an `R_ε` at most that of `θ'` plus `η`. For
  finitely many models the converse holds too ([`minimization`](../../Rissanen1978/Section3/Truncation.lean#L182)). How small `ε` has to be depends on `θ'`, so that for
  infinitely many models the statement does not compare with the least value of `R_ε` at the same `ε`.
- "Minimizes in the limit `N = ∞`": for each `η > 0` and all small `ε`, almost surely for all large `N`, the model with the
  least length has a measure `(1/N) R_ε` at most that of each of the other models plus `η`. The length and the measure
  have the same `ε`, as in the paper. The density in the length is taken at the exact value of the noise, and the
  precision enters through the factor `ε`. [`minimizing_parameter_fixed`](../../Rissanen1978/Section3/FixedPrecision.lean#L66) has the excess `c` of E6 in addition, and
  [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) compares with the models whose polynomial has no zero in the open unit disc. Both ask
  that the density of the model of the comparison is positive at the first values of its noise.
  In [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243) the length has a fixed precision `ε`, and the measure is taken for each large `N` at all
  precisions `δ` below a bound that depends on `N`. In all these statements the second term of the length is any
  function `ℓ θ N` that is small compared with `N`, and there are finitely many models.
- "The arguments are clearly valid for vector processes as well" (p. 469): each component is truncated to `±ε/2`, and
  `R_ε` compares the joint distribution of the vectors `e₁, …, e_N` with the product of the distributions of the
  single vectors ([`vectorDependence_eq`](../../Rissanen1978/Section3/Vector.lean#L33), [`minimization_vector`](../../Rissanen1978/Section3/Vector.lean#L72), [`noiseLength_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L111),
  [`minimizing_parameter_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L132)). (3.6) for vectors is a case of [`equation3_6`](../../Rissanen1978/Section3/Ratio.lean#L149).
- Terms of `L(θ)` with `|ξᵢ|/δᵢ < 1` are dropped by taking the positive part of the logarithm ([`paramLength`](../../Rissanen1978/Section3/Length.lean#L29)).
- "By increasing the complexity of the model" the first term approaches the entropy (p. 468): the models are
  histograms, with the probabilities of their cells as parameters ([`histogram_limit`](../../Rissanen1978/Section3/Histogram.lean#L53)).
- "The correct structure cannot be estimated consistently by the maximum likelihood criterion" (p. 468): for
  white noise with any absolutely continuous distribution, almost surely the structure `(1, 0)` has a smaller sum
  of squares than the true structure `(0, 0)` ([`ae_exists_sumSq_lt`](../../Rissanen1978/Section4/Structure.lean#L176)), for each number `N ≥ 2` of observations.

Section 4:

- The length (4.4) is a formal objective, the real-valued function [`totalLength`](../../palomar/Rissanen1978/Challenge.lean#L134). Its terms are `-ln (ε h(e_t))` with the normal
  density `h` of variance `r` for each value of the noise, and `ln (|ξᵢ|/δᵢ)` for each parameter. It can be read as the length of
  a description when `ε`, `r` and the `δᵢ` are positive, `ε` is small beside `√r`, and `δᵢ ≤ |ξᵢ|`:
  - The terms of the noise are nonnegative for all its values if and only if `ε² ≤ 2πr` ([`noiseTerm_nonneg_iff`](../../Rissanen1978/Section4/Structure.lean#L42)). For
    `ε² > 2πr` a value near zero has a negative term. The number `ε h(ε k)` is near the probability that a value is rounded to
    `ε k` only when `ε` is small beside `√r`. The sum of these numbers over the integers `k` is larger than `1`, at most `1.09` for
    `ε² ≤ 2πr`, and tends to `1` as `ε²/r → 0` (by Poisson's summation formula, not formalized).
  - The term of a parameter `ξᵢ ≠ 0` is nonnegative if and only if `δᵢ ≤ |ξᵢ|` ([`paramTerm_nonneg_iff`](../../Rissanen1978/Section4/Structure.lean#L64)).

  Even then the lengths are ideal: they need not be integers, and those of the parameters belong to no decodable code of all
  the parameters (E4). The identity [`Rissanen1978Challenge.equation4_4`](../../palomar/Rissanen1978/Challenge.lean#L282) holds for all
  positive `ε`, `r` and `δᵢ`, and so also where the terms are negative. That of the library, [`equation4_4`](../../Rissanen1978/Section4/Structure.lean#L28), is for
  `δᵢ ≤ |ξᵢ|`, when no term of the parameters is dropped.
- `ξ̂` is a local minimizer of (4.4) in all the parameters, with nonzero coefficients. This is the paper's
  minimization in two steps, first over `r` and then over the other parameters
  ([`isLocalMin_totalLength_withBestVar_iff`](../../Rissanen1978/Section4/Example.lean#L52)).
- The remainders `O(Δ³)` have constants that do not depend on the precisions `δ`; they may depend on `N` and on
  the data, as in the paper.
- (4.9) and (4.10) concern the right side of (4.8) as printed, the function [`meanLength`](../../palomar/Rissanen1978/Challenge.lean#L154) of the precisions, as in the paper. They are
  statements neither on the function with the second sum of [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121), for which [`equation4_9_corrected`](../../Rissanen1978/Section4/Criterion.lean#L473) and [`equation4_10_corrected`](../../Rissanen1978/Section4/Criterion.lean#L508)
  are, nor on the mean of the length itself (E8).

The corrections, all in Section 3 above: the signs in (3.4) and (3.5), the summand `-1/2` in (4.6), the remainders of the
second derivatives, of (4.7) and of (4.8), the term in the number of parameters in (4.10), models that preserve
volumes in the claim on `R_ε`, and in the limit `N = ∞` the comparison with the models whose polynomial has no zero in the
open unit disc and whose density is positive at the first values of the noise, among finitely many autoregressive ones.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | Finding |
| --- | --- | --- | --- | --- |
| the minimization of `R_ε`, [`minimization`](../../Rissanen1978/Section3/Truncation.lean#L182) | the ratio (3.6) tends to one, and `H_μ(x₁, …, x_N)` does not depend on the model | the difference of the joint entropies of the noises of two models tends to zero, by Rényi's theorem and the preservation of volumes | the `μ` of (3.6) depends on the model, a ratio near one does not control a difference, and the claim is false without the preservation of volumes | E5 |
| the least length in the limit `N = ∞`, [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) | the claim on the minimization of `R_ε` for one `N`, and the approximation of the length by the entropies | in addition, the stationary noise of a model whose polynomial has no zero in the open unit disc has no more entropy per value than the data, by Shannon's theorem on the entropy behind a filter, and the entropy of a long block is at most the sum of those of shorter ones | how small `ε` has to be for one `N` depends on `N`, and the claim is false without a condition on the models | E6 |
| the second derivatives, [`secondDerivatives`](../../Rissanen1978/Section4/Minimum.lean#L275) | the first two terms of (4.4) are differentiated instead of `L` | `L` is differentiated | the paper's step gives `(N + 4)/(2 r̂²)` for the first derivative, and not the value that it states | E8 |
| maximum likelihood does not find the structure, [`ae_exists_sumSq_lt`](../../Rissanen1978/Section4/Structure.lean#L176) | in general terms: more parameters bring the first term as near to the entropy as one likes | for the models (4.1), an autoregressive term decreases the sum of squares unless the correlation of successive data vanishes, which has probability zero | the paper's reason is not an argument for the models at hand | |

Gibbs's theorem is proved by the paper's method. The Lagrangian `-∑ pᵢ log qᵢ + λ(∑ qᵢ - ∑ pᵢ)` is stationary only
for `λ = 1` and `q = p` ([`lagrangian_stationary`](../../Rissanen1978/Section2/Gibbs.lean#L42)), which is how the multiplier is found. With this multiplier the
Lagrangian is a sum of terms each of which is least at `qᵢ = pᵢ`: this step, which the paper leaves out, shows that the
stationary point is the minimum, and it covers the case `qᵢ = 0`.

For (3.6) the paper says only that `f_α` is one-to-one. The formal proof makes this an argument: for a one-to-one
function the truncated noise is a function of the data and the truncated data one of the noise, so that the entropies of
both have the same limit in `[0, ∞]`, and a precision three times as fine increases an entropy by at most `N log 3`, so
that a suitable `μ` exists for every small `ε`.

In the other order of the limits, [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243) combines the two approximations of E5 and E6 for each `N`, as
the paper does. It uses the limit `∑ h(eᵢ) - h(e₁, …, e_N)` of `R_ε` as `ε → 0` ([`tendsto_truncatedDependence`](../../Rissanen1978/Section3/Truncation.lean#L254)), in which the second
term is the same for all models that preserve volumes.

The other proofs follow the paper's computations, or supply an argument where the paper gives none (E6, the claims on
one-to-one codes, the comparisons at the end of Section 4).

## 8. What each result depends on

The table is generated from the output of [`scripts/Audit.lean`](../../scripts/Audit.lean). Results from prior work are those of Section 2 and
the ergodic theorem of the library `InformationTheory`.

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| (1.1), Akaike's criterion | [`equation1_1`](../../Rissanen1978/Section4/Comparison.lean#L41) | none |
| pp. 465 and 469, likelihood and least squares for a given variance | [`neg_logLikelihood_le_iff`](../../Rissanen1978/Section4/Comparison.lean#L27) | none |
| Theorem 1, (2.1) and (2.2) | [`lagrangian_stationary`](../../Rissanen1978/Section2/Gibbs.lean#L42), [`theorem1`](../../Rissanen1978/Section2/Gibbs.lean#L254) | none |
| p. 466, countably many numbers | [`theorem1_countable`](../../Rissanen1978/Section2/Gibbs.lean#L201), [`theorem1_countable_counterexample`](../../Rissanen1978/Section2/InfiniteEntropy.lean#L81) | none |
| (2.3) | [`equation2_3`](../../Rissanen1978/Section2/Gibbs.lean#L276) | none |
| p. 466, the length per symbol | [`perSymbolLength_tendsto`](../../Rissanen1978/Section2/SymbolCodes.lean#L49), [`perSymbolLength_model`](../../Rissanen1978/Section2/SymbolCodes.lean#L84) | [`External.Rissanen1976.arithmeticCode_spec`](../../Rissanen1978/External/Rissanen1976/ArithmeticCode.lean#L184) |
| p. 466, the length per symbol | [`frequency_tendsto_of_independent`](../../Rissanen1978/Section2/SymbolCodes.lean#L188) | none |
| p. 466, the entropy as the least mean length | [`entropyBits_le_sum_mul_length`](../../Rissanen1978/Section2/SymbolCodes.lean#L101), [`kraft_eq_of_best`](../../Rissanen1978/Section2/SymbolCodes.lean#L141) | none |
| p. 466, the entropy as the least mean length | [`entropyBits_le_of_decodable`](../../Rissanen1978/Section2/SymbolCodes.lean#L168) | [`External.Rissanen1976.kraft_of_decodable`](../../Rissanen1978/External/Rissanen1976/ArithmeticCode.lean#L212) |
| p. 466, the number of strings | [`card_stringsWith`](../../Rissanen1978/Section2/TypeClass.lean#L64) | none |
| p. 467, one-to-one codes | [`oneToOne_numbers`](../../Rissanen1978/Section2/OneToOne.lean#L56), [`oneToOne_words`](../../Rissanen1978/Section2/OneToOne.lean#L166), [`oneToOne_words_example`](../../Rissanen1978/Section2/OneToOne.lean#L186) | none |
| p. 467, the first 16 integers | [`first_sixteen_integers`](../../Rissanen1978/Section2/OneToOne.lean#L207) | none |
| p. 467, Stirling's formula | [`abs_logb_card_stringsWith_sub_le`](../../Rissanen1978/Section2/TypeClass.lean#L113) | none |
| (2.4) | [`frequency_tendsto_of_ergodic`](../../Rissanen1978/Section2/SymbolCodes.lean#L221), [`equation2_4_ergodic`](../../Rissanen1978/Section2/TypeClass.lean#L218) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371) |
| (2.4) | [`equation2_4`](../../Rissanen1978/Section2/TypeClass.lean#L202) | none |
| p. 467, the first `S` numbers | [`firstNumbers_mean_le`](../../Rissanen1978/Section2/OneToOne.lean#L237), [`minMeanSize_tendsto`](../../Rissanen1978/Section2/TypeClass.lean#L285) | none |
| p. 467, the wrong strings | [`wrongModel_mean_lt`](../../Rissanen1978/Section2/WrongModel.lean#L51) | none |
| p. 467, no minimal description with the wrong model | [`minimal_for_at_most_one`](../../Rissanen1978/Section2/WrongModel.lean#L68), [`wrongModel_tendsto`](../../Rissanen1978/Section2/WrongModel.lean#L101), [`universal_code`](../../Rissanen1978/Section2/WrongModel.lean#L220) | none |
| p. 467, redundant parameters | [`redundant_parameters`](../../Rissanen1978/Section3/Length.lean#L123) | none |
| p. 467, another redundant parameterization | [`redundant_shorter`](../../Rissanen1978/Section4/Structure.lean#L237) | none |
| (3.2) | [`equation3_2`](../../Rissanen1978/Section3/Model.lean#L72) | none |
| p. 468, the model determines the joint distribution | [`marginals_determine_joint`](../../Rissanen1978/Section3/Marginals.lean#L35) | none |
| p. 468, the length of its description | [`descriptionLength_marginals`](../../Rissanen1978/Section3/Marginals.lean#L57) | none |
| (3.3) | [`equation3_3`](../../Rissanen1978/Section3/Length.lean#L86) | none |
| (3.4) | [`noiseLength_nonneg`](../../Rissanen1978/Section3/Length.lean#L97), [`paramLength_eq`](../../Rissanen1978/Section3/Length.lean#L113) | none |
| p. 468, the prior distribution | [`no_prior_one_div`](../../Rissanen1978/Section3/Length.lean#L160) | [`External.Rissanen1976.kraft_of_decodable`](../../Rissanen1978/External/Rissanen1976/ArithmeticCode.lean#L212) |
| p. 468, decimal digits | [`precision_three_digits`](../../Rissanen1978/Section3/Length.lean#L194) | none |
| p. 468, complex models reach the entropy | [`histogram_limit`](../../Rissanen1978/Section3/Histogram.lean#L53) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 468, maximum likelihood and the structure | [`exists_sumSq_lt`](../../Rissanen1978/Section4/Structure.lean#L118), [`ae_exists_sumSq_lt`](../../Rissanen1978/Section4/Structure.lean#L176) | none |
| (3.5) | [`equation3_5`](../../Rissanen1978/Section3/Independence.lean#L93), [`equation3_5_density`](../../Rissanen1978/Section3/Independence.lean#L155) | none |
| p. 469, `R_ε` vanishes for independent truncated variables only | [`dependence_nonneg_and_eq_zero_iff`](../../Rissanen1978/Section3/Independence.lean#L126), [`eq_pi_marginal_iff`](../../Rissanen1978/Section3/Independence.lean#L113) | none |
| (3.6) | [`equation3_6`](../../Rissanen1978/Section3/Ratio.lean#L149), [`equation3_6_model`](../../Rissanen1978/Section3/Ratio.lean#L214) | none |
| (3.6) | [`tendsto_ratio_of_density`](../../Rissanen1978/Section3/Ratio.lean#L239) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, `R_ε` by the ratio | [`truncatedDependence_div`](../../Rissanen1978/Section3/Ratio.lean#L252) | none |
| p. 469, the minimization of `R_ε` | [`minimization`](../../Rissanen1978/Section3/Truncation.lean#L182), [`minimization_models`](../../Rissanen1978/Section3/Truncation.lean#L233), [`tendsto_truncatedDependence`](../../Rissanen1978/Section3/Truncation.lean#L254) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, a counterexample for general models | [`minimization_counterexample`](../../Rissanen1978/Section3/Counterexample.lean#L252) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, the length and the entropies | [`noiseLength_limit`](../../Rissanen1978/Section3/Limit.lean#L111) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, the length and the entropies | [`noiseLength_limit_wrongModel`](../../Rissanen1978/Section3/Limit.lean#L128) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371) |
| p. 469, the least length in the limit | [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490), [`InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/OutputDensity.lean#L298) |
| p. 469, the least length in the limit | [`minimizing_parameter_fixed`](../../Rissanen1978/Section3/FixedPrecision.lean#L66) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, the least length in the limit | [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, the least length in the limit | [`noiseLength_approx_of_stationary`](../../Rissanen1978/Section3/Limit.lean#L362), [`noiseLength_lower_of_stationary`](../../Rissanen1978/Section3/Limit.lean#L375) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371) |
| p. 469, a counterexample with an unstable model | [`minimizing_parameter_fixed_counterexample`](../../Rissanen1978/Section3/UnstableModel.lean#L621) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371) |
| p. 469, vector processes | [`vectorDependence_eq`](../../Rissanen1978/Section3/Vector.lean#L33) | none |
| p. 469, vector processes | [`minimization_vector`](../../Rissanen1978/Section3/Vector.lean#L72), [`minimizing_parameter_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L132) | [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| p. 469, vector processes | [`noiseLength_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L111) | [`InformationTheory.tendsto_birkhoffAverage_of_ergodic`](https://github.com/vltanh/lean4-information-theory/blob/04c0dceb045979230ebe0ac962ab197be92edbf0/InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`InformationTheory.tendsto_lawEntropy_truncate`](../../Rissanen1978/Basic/InformationTheory/Quantization.lean#L490) |
| (4.1) | [`equation4_1`](../../Rissanen1978/Section4/Residual.lean#L27), [`DynamicModel.volumePreserving_linear`](../../Rissanen1978/Section3/Model.lean#L147) | none |
| (4.3) | [`equation4_3`](../../Rissanen1978/Section4/Minimum.lean#L21), [`totalLength_sub_totalLength_precision`](../../Rissanen1978/Section4/Minimum.lean#L38) | none |
| (4.4) | [`equation4_4`](../../Rissanen1978/Section4/Structure.lean#L28), [`noiseTerm_nonneg_iff`](../../Rissanen1978/Section4/Structure.lean#L42), [`paramTerm_nonneg_iff`](../../Rissanen1978/Section4/Structure.lean#L64) | none |
| (4.5) | [`equation4_5`](../../Rissanen1978/Section4/Minimum.lean#L109) | none |
| (4.6) | [`equation4_6`](../../Rissanen1978/Section4/Minimum.lean#L164), [`equation4_6_printed_ne`](../../Rissanen1978/Section4/Minimum.lean#L180), [`isLocalMin_totalLength_withBestVar_iff`](../../Rissanen1978/Section4/Example.lean#L52), [`totalLength_withBestVar_not_bddBelow`](../../Rissanen1978/Section4/Example.lean#L84), [`isLocalMin_totalLength_example`](../../Rissanen1978/Section4/Example.lean#L192), [`correlation_of_isLocalMin`](../../Rissanen1978/Section4/SmallCoefficient.lean#L175) | none |
| p. 470, the second derivatives | [`secondDerivatives`](../../Rissanen1978/Section4/Minimum.lean#L275), [`partial₂_none_some_ne_zero`](../../Rissanen1978/Section4/Minimum.lean#L316), [`partial₂_log_varHat_pos`](../../Rissanen1978/Section4/Minimum.lean#L323) | none |
| (4.7) | [`equation4_7`](../../Rissanen1978/Section4/Criterion.lean#L86) | none |
| (4.8) | [`equation4_8`](../../Rissanen1978/Section4/Criterion.lean#L121) | none |
| (4.9) | [`equation4_9`](../../Rissanen1978/Section4/Criterion.lean#L396), [`equation4_9_corrected`](../../Rissanen1978/Section4/Criterion.lean#L473) | none |
| (4.10) | [`equation4_10`](../../Rissanen1978/Section4/Criterion.lean#L410), [`equation4_10_corrected`](../../Rissanen1978/Section4/Criterion.lean#L508), [`correctedCurvature_eq_mul`](../../Rissanen1978/Section4/Criterion.lean#L523), [`criterionU_not_bddBelow`](../../Rissanen1978/Section4/Example.lean#L258) | none |
| p. 471, small coefficients | [`example_ratio_lt_one`](../../Rissanen1978/Section4/Example.lean#L242), [`length_of_zero_coefficient`](../../Rissanen1978/Section4/SmallCoefficient.lean#L88) | none |
| p. 471, the comparison with Akaike's criterion | [`criterionU_eq_ratio`](../../Rissanen1978/Section4/Comparison.lean#L81), [`akaike_lt_criterionU`](../../Rissanen1978/Section4/Comparison.lean#L114), [`akaike_penalty_lt`](../../Rissanen1978/Section4/Comparison.lean#L133), [`criterionU_corrected_eq_ratio`](../../Rissanen1978/Section4/Comparison.lean#L244), [`akaike_penalty_lt_corrected`](../../Rissanen1978/Section4/Comparison.lean#L220), [`penalty_lt_gain`](../../Rissanen1978/Section4/SmallCoefficient.lean#L270), [`criterionU_lt_of_isLocalMin`](../../Rissanen1978/Section4/SmallCoefficient.lean#L309) | none |
| p. 471, the dominant term | [`first_term_dominates`](../../Rissanen1978/Section4/Comparison.lean#L197) | none |
| p. 471, the last term | [`last_term_negligible`](../../Rissanen1978/Section4/Comparison.lean#L155) | none |
| p. 471, Schwarz's criterion | [`schwarz_difference`](../../Rissanen1978/Section4/Comparison.lean#L167) | none |
| p. 471, the usual criteria | [`iInf_sumSq_le`](../../Rissanen1978/Section4/Structure.lean#L97) | none |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with those that the paper's argument uses
([`docs/Rissanen1978/paper_routes.tsv`](paper_routes.tsv)). They agree except for the differences recorded in
[`docs/Rissanen1978/route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

- The approximation of the first term of the length by the entropies (p. 469) for the noise of models with `m > 0` and
  of vector models, which [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243) and its form for vectors take as a hypothesis (E6), and the
  theorems on the least length for infinitely many parameters.
- The comparison of the models at a fixed precision (E6) for models with `m > 0` and for vector processes. For vectors
  the claim is formalized in the other order of the limits only ([`minimizing_parameter_limit_vector`](../../Rissanen1978/Section3/Vector.lean#L132)).
- The precisions that minimize the mean of the length itself, and its least value. (4.9) and (4.10) concern its
  expansion up to the second order in the precisions (E8).
- The derivation of Akaike's criterion from the maximization of `E B(f, g)` and the bias of the estimates
  (pp. 465 and 468), which the paper reports from [2] and [3].
- The general form (3.1) of the models with an input process `u`, which the paper drops, and the general case of
  vector processes in Section 4 (p. 469), "handled similarly".
- The alternative a priori distributions for the parameters, of which the paper says "We do not describe this process
  in detail" (p. 468).
- The remarks with no precise statement: which measure of independence one should use, the merits of the principles,
  the cost of describing the algorithms (pp. 468 and 469).
- The statement that the criterion of [5] and [6] "fails utterly in estimation of the order of an autoregressive model"
  (p. 466).
- The canonical forms of multivariable linear systems (p. 467), of which the paper states only that their
  parameters are not redundant (E3).

## 10. The paper in the literature

The literature was searched on 2026-12-21, on the web and in Crossref and GitHub. Works of which only the abstract, the
bibliographic record or another author's account was available are marked so. From the many works that cite the
paper, this section keeps those that concern its principle, its criterion or one of its claims.

### Before the paper

*The principle of the shortest description.*

- C. S. Wallace and D. M. Boulton, *An information measure for classification*, Computer J. 11 (1968),
  <https://doi.org/10.1093/comjnl/11.2.185>, the paper's reference [12], have a large part of the method for the
  classification of independent data. "[T]he best classification is that which results in the briefest recording of
  all the attribute information". The message gives the parameters first and then the data, both to a finite
  precision. The errors of the parameters are uniform, the precision is chosen to make the mean length least, and the
  number of classes is the one with the shortest message. For a standard deviation `σ` they find the precision
  `σ √(6/(n - 1))`, which is the paper's `δ̂₀` for `r = σ²`, up to the number of data. They keep the constant for each
  parameter that (4.10) leaves out (E10). The paper says that their criterion is "of the same general type as that of
  ours" and that the choice of the precisions follows their suggestion (p. 470). It adds dynamic models, the precision
  from the second derivatives of `ln r̂`, and the measure of independence, and it states the principle for models of any
  kind.
- C. S. Wallace and D. M. Boulton, *An invariant Bayes method for point estimation*, Classif. Soc. Bull. 3 (1975), 11-34
  (not seen), has the theory of the minimum message length for estimation, according to D. L. Dowe (2008, below).
- R. J. Solomonoff (1964), <https://doi.org/10.1016/S0019-9958(64)90223-2>, A. N. Kolmogorov (1965, the paper's
  reference [1]; the translation of 1968 is <https://doi.org/10.1080/00207166808803030>), and G. J. Chaitin (1966),
  <https://doi.org/10.1145/321356.321363> (records and abstract seen), on the length of the shortest program.
  According to P. Grünwald (2004, below), Kolmogorov's article was an inspiration for the paper, and Rissanen did not
  know Solomonoff's work then.
- H. Akaike (1974), <https://doi.org/10.1109/TAC.1974.1100705> (abstract seen), has the criterion (1.1), which the
  paper cites from [2] and [3].

*Information.*

- J. W. Gibbs, *Elementary Principles in Statistical Mechanics* (1902), Chapter XI,
  <https://www.gutenberg.org/ebooks/50992>, proves the inequality of Theorem 1 for densities, term by term.
- C. E. Shannon (1948), <https://doi.org/10.1002/j.1538-7305.1948.tb01338.x>, proves that the entropy of two variables
  is at most the sum of their entropies (Section 6). In Section 20, in Part III of the article,
  <https://doi.org/10.1002/j.1538-7305.1948.tb00917.x>, he states that a change of coordinates changes the entropy of a
  density by the mean logarithm of the Jacobian, which is the fact behind E5. His Theorem 14, in the same part, gives the
  change of the entropy per value under a filter, which is the fact behind E6.
- S. Watanabe (1960), <https://doi.org/10.1147/rd.41.0066> (abstract seen), defines the total correlation, the sum
  of the entropies of the parts less that of the whole. This is the measure `R_ε`. The paper does not cite the article, but it cites his book [7] for Theorem 1.
- A. Rényi (1959), <https://doi.org/10.1007/BF02063299> (seen through I. Csiszár's survey), has the limit of the
  entropy of truncated variables (Section 2). His condition that the variable rounded to integers has a finite entropy cannot be
  dropped: T. Koch (2016), <https://arxiv.org/abs/1504.08245>, gives a density of finite entropy without it.
- P. Elias (1975), <https://doi.org/10.1109/TIT.1975.1055349> (abstract seen), has prefix codes of all the integers
  whose mean length is at most a constant times the least one, for every source in which smaller integers are more
  probable. They satisfy Kraft's inequality, which the lengths
  `log j` do not (E4).
- J. J. Rissanen (1976), the paper's reference [10], is in Section 2.

### Concurrent work

- G. Schwarz, *Estimating the dimension of a model*, Ann. Statist. 6 (1978),
  <https://doi.org/10.1214/aos/1176344136>, received in August 1976, a month after the paper, and cited as [4]. The rule
  "Choose the model for which `log M_j(X₁, …, X_n) - ½ k_j log n` is largest" gives the leading terms of the Bayes
  solution for independent observations from exponential families. The first and the third term of (4.10) are the
  same rule, for dynamic models, as the paper says (p. 471).
- H. Akaike, *On entropy maximization principle* (1977), the paper's reference [3] (not seen), has the criterion with
  the penalty `log N` for each parameter, according to E. J. Hannan (1980, p. 1072, below). The paper cites the article
  for (1.1), and names only Schwarz for this penalty.
- R. L. Kashyap, *A Bayesian comparison of different classes of dynamic models using empirical data*, IEEE Trans.
  Automat. Control 22 (1977), <https://doi.org/10.1109/TAC.1977.1101594> (abstract seen), compares classes of
  difference equations by their posterior probabilities, with a consistent rule.
- H. Akaike (1978), <https://doi.org/10.1007/BF02480194> (abstract seen), gives a minimax property of the selection by
  his criterion in a simple example, and (1979), <https://doi.org/10.1093/biomet/66.2.237> (abstract seen), a Bayesian
  extension of it for autoregressions.

### Since the paper

No erratum of the paper was found.

*Corrections by the author.*

- J. Rissanen, *A universal prior for integers and estimation by minimum description length*, Ann. Statist. 11 (1983),
  <https://doi.org/10.1214/aos/1176346150>, corrects two points.
  - The numbers `1/n` "are not summable, and they therefore do not define a proper prior distribution" (p. 419).
    He replaces them by a multiple of `2^(-log* n)` (E4).
  - The choice of the precisions has "the defect that the resulting estimation criterion lacks the necessary
    invariance properties" (p. 425): (4.10) depends on the coordinates chosen for the parameters. The criterion of
    1983 is invariant under linear transformations, and it keeps a term that depends only on the number of
    parameters. The author excepts Wallace and Boulton from the remark, "who discuss a different case where no such
    defects occur".
- J. Rissanen (1986), <https://doi.org/10.1214/aos/1176350051>, gives the lengths of 1978 and 1983 as
  `-log f(x) + (k/2) log n` "to within terms of order `log n`" (p. 1084). J. Rissanen (1996),
  <https://doi.org/10.1109/18.481776> (abstract seen), takes the Fisher information into account and removes "an
  inherent redundancy in earlier two-part codes".

*The constant for each parameter (E10).* No publication was found that gives the constant missing from (4.10).

- P. Grünwald, *A tutorial introduction to the minimum description length principle* (2004),
  <https://arxiv.org/abs/math/0406077>, writes that the paper ignores terms of the order of one, "which […] can be quite
  important".
- C. S. Wallace and P. R. Freeman (1987), <https://doi.org/10.1111/j.2517-6161.1987.tb01695.x>, and J. Takeuchi (1997),
  <https://doi.org/10.1109/18.605579>, keep constants of this kind (abstracts seen, and the formulas through
  Lanterman).
- A. D. Lanterman, *Schwarz, Wallace, and Rissanen: intertwining themes in theories of model selection*, Int. Statist.
  Rev. 69 (2001), <https://doi.org/10.1111/j.1751-5823.2001.tb00456.x> (preprint seen), compares the criteria. The
  length that it takes from Takeuchi has the constant `(d/2)(1 - ln 12)` for `d` parameters, which agrees with that of
  E10. According to him, the choice of the precisions in the paper "took the approach of Wallace & Boulton (1968)".

*Consistency and the penalty (E12).* No publication was found that says of (4.10) that its penalty for a redundant
parameter does not grow with the number of data. The articles of Rissanen of 1979, 1980 and 1989 on the question could
not be read.

- D. P. Foster and R. A. Stine, *Local asymptotic coding and the minimum description length*, IEEE Trans. Inform.
  Theory 45 (1999), <https://doi.org/10.1109/18.761287> (preprint seen), say it of the code of 1983 for one parameter: "a
  strict code-length interpretation of the MDL principle implies that the parameter penalty is fixed on the z-score scale
  and does not grow with the sample size `n`". They cite the articles of 1983, 1986 and 1989, not the paper.
- J. Rissanen (1983, p. 428) reports that the criterion of that article is consistent for time series "when only the
  first two terms are retained", which leaves out the term that corresponds to the second one of (4.10).
- E. J. Hannan and B. G. Quinn (1979), <https://doi.org/10.1111/j.2517-6161.1979.tb01072.x> (abstract and references
  seen), who cite the paper, have a strongly consistent estimate of the order of an autoregression by the law of the
  iterated logarithm. According to the abstract it underestimates the order less than other such procedures.
- E. J. Hannan, *The estimation of the order of an ARMA process*, Ann. Statist. 8 (1980),
  <https://doi.org/10.1214/aos/1176345144>, proves that the minimizer of `log σ̂² + (p + q) log N / N` is strongly
  consistent when the orders are bounded, the two polynomials have no common zero, the zeros of the moving average
  polynomial are bounded away from the unit circle, the innovations are martingale differences with constant conditional
  variance, and they are independent or have a moment of an order above 4. These are the first and the third term of
  (4.10). The term with the second derivatives is not mentioned.
- J. Rissanen (1979), <https://doi.org/10.1007/BFb0002644> (record seen), and *Consistent order estimates of
  autoregressive processes by shortest description of data*, in Analysis and Optimisation of Stochastic Systems (1980,
  not seen), are on the same question.
- E. J. Hannan and J. Rissanen (1982), <https://doi.org/10.1093/biomet/69.1.81> (abstract seen), with a correction in
  1983, <https://doi.org/10.1093/biomet/70.1.303-b> (record seen), have a recursive estimate of the two orders.
- A. R. Barron and T. M. Cover (1991), <https://doi.org/10.1109/18.86996> (abstract seen), bound the rate of
  convergence of estimates of the shortest description.

*The measure of independence (E5, E6).* No publication was found that discusses the claims of p. 469. The preservation of
volumes, which they need, is stated in the later work on independent components:

- L. Parra, *Symplectic nonlinear component analysis* (NIPS 1995): for reversible maps "volume conservation implies
  conservation of entropy", and the minimization of the mutual information "reduces then to the minimization of the
  single coordinate output entropies".
- G. Deco and W. Brauer (NIPS 1994) use maps with Jacobian determinant one, and G. Deco and B. Schürmann (1995),
  <https://doi.org/10.1103/PhysRevE.51.1780> (abstract seen), triangular ones for time series, which is the
  situation of the paper.
- P. Comon (1994), <https://doi.org/10.1016/0165-1684(94)90029-9>, reduces the question to orthogonal maps.

*Minimum message length and minimum description length.* Wallace and Boulton's work is ten years older, and the
accounts of its relation to the paper differ.

- Rissanen (1983, pp. 421-422) writes that "a clear formal declaration of the principle itself as a means to do
  estimation does not seem to have been made prior to" the paper.
- According to Grünwald (2004), he became aware of Wallace's work before the publication and "developed his ideas
  mostly independently". Wallace said in a lecture of 2003, <https://allisons.org/ll/MML/20031120e/>, that Rissanen "had
  come up with the same idea independently", and that he had written to Rissanen about a term with the wrong sign in a
  first article and had sent him some of his work.
- D. L. Dowe (2008), <https://doi.org/10.1093/comjnl/bxm117>, stresses the priority of Wallace and Boulton.

*Surveys.* A. Barron, J. Rissanen and B. Yu (1998), <https://doi.org/10.1109/18.720554> (abstract seen); M. H. Hansen and B.
Yu (2001), <https://doi.org/10.1198/016214501753168398> (abstract seen); P. Grünwald and T. Roos (2019),
<https://arxiv.org/abs/1908.08484>, according to whom the paper "coined the term MDL".

### Formalizations

No formalization of the paper or of its criterion was found. None of the following is used here, except Mathlib and the
library `InformationTheory`.

- Gibbs's inequality: Mathlib (`InformationTheory.klDiv`); infotheo, <https://github.com/affeldt-aist/infotheo>, in Rocq;
  the library `HOL-Probability` of Isabelle.
- Kraft's inequality: Mathlib (`InformationTheory/Coding`), which this project uses; infotheo; Q. Hibon and L. C. Paulson's
  *Source Coding Theorem*, <https://www.isa-afp.org/entries/Source_Coding_Theorem.html>, in Isabelle; E. Catt and M. Norrish
  (2021), <https://doi.org/10.1145/3437992.3439921>, in HOL4.
- The library of <https://github.com/google-deepmind/formal-papers>, which its README describes as generated by AI, has
  the Shannon-Fano-Elias code, the counting of types, the entropy of densities and the total correlation of discrete
  variables in Lean.
- Rényi's theorem: <https://github.com/google-deepmind/formal-papers-2026>, which its README describes as generated by AI,
  has the case of a bounded density on the line with compact support that is continuous almost everywhere
  (`tendsto_quantizeLaw_shannonEntropy_sub_log`), and the information dimension of absolutely continuous laws
  (`hasRenyiInfoDim_one_of_ac_of_le_one`).
- Description length: a bound for the minimum description length rule of learning theory in
  <https://github.com/cslib-community/cslib-frontier> (`MachineLearning/PACLearning/MDL.lean`); two-part lengths and the
  asymptotic evidence of a class of discrete models in <https://github.com/google-deepmind/formal-papers-2023> and
  <https://github.com/google-deepmind/formal-papers-2026>; Rissanen's iterated logarithm, without the sum of
  `2^(-log* n)`, in <https://github.com/google-deepmind/formal-papers-2021>.
- Criteria for the order: the definitions for the mixed models (4.1) in <https://github.com/StatLean/Stat-Lean>
  (`TimeSeries/ARMA/OrderSelection.lean`), which says that the consistency is not proved there, and selectors for linear
  regression in <https://github.com/TauCetiProject/TauCeti>.
- C. E. Shannon's paper of 1948 is formalized in <https://github.com/vltanh/lean4-shannon1948>, on the same library
  `InformationTheory` as this project.

## 11. What's next

### Open directions

- **The least length for all models of the type (4.1).** [`minimizing_parameter_stable`](../../Rissanen1978/Section3/Stable.lean#L292) compares with the
  autoregressive models whose polynomial has no zero in the open unit disc. For a structure `(n, m)` the filter from the data to the noise is `a(z)/b(z)`, and the excess of
  the entropy should be the sum of `log (1/|z_j|)` over the zeros of `a` in the unit disc when `b` has none there (E6). A
  statement for all the real parameters of a structure, instead of finitely many models, also needs a precision `ε` that
  serves for all of them and a law of large numbers that is uniform in them. For normal data the condition on the zeros
  should not be needed, if the set of models contains with each model the one in which the zeros in the unit disc are
  reflected in the circle: the noises of the two have the same distribution up to a factor, hence nearly the same
  `(1/N) R_ε` for small `ε`, and the second model has the shorter length.
- **Existence of the minimizing parameters.** [`correlation_of_isLocalMin`](../../Rissanen1978/Section4/SmallCoefficient.lean#L175) has a necessary condition for one
  autoregressive coefficient. A necessary and sufficient condition for a structure `(n, m)`, and a derivation of the
  criterion that also covers the parameters for which there is no local minimizer, would say what (4.10) means for a
  structure with redundant parameters (E9).
- **Consistency.** Hannan's theorem covers the first and the third term of (4.10). With the second term the penalty of
  a redundant coefficient is bounded in probability, so that the criterion as printed is not consistent (E12). What can
  be proved is the probability of the wrong choice in the limit, for the readings of the rule for small coefficients
  (E11), and the consistency for a code in which the cost of a coefficient that is not written as zero grows with `N`.
- **The missing term.** The term restored in E10 changes the difference between the criteria of two structures by the
  same amount for each parameter, for every `N`. The two forms of the criterion, and Akaike's, can be compared for a given
  `N` with the exact lengths (4.4).

### Simpler proofs

- **Theorem 1.** The Lagrangian is not needed. The inequality `ln t ≤ t - 1`, with equality for `t = 1` only, for
  `t = qᵢ/pᵢ` gives `pᵢ log (pᵢ/qᵢ) - pᵢ + qᵢ ≥ 0` for each term with `pᵢ > 0`. For `pᵢ = 0` the term is `qᵢ ≥ 0`. The sum over `i` is (2.2) with its condition for
  equality. This is Gibbs's own argument, and it covers countably many numbers as it stands. In Lean it is
  [`gap_nonneg`](../../Rissanen1978/Section2/Gibbs.lean#L73), the step that shows that the stationary point of the Lagrangian is the minimum (Section 7).
- **(4.9).** The right side of (4.8) is a sum of functions `k δ² - ln δ` of one precision each. The inequality
  `ln t ≤ t - 1` for `t = 2 k δ²` gives the minimum and its uniqueness at once, without derivatives
  ([`neg_log_add_mul_sq_lt`](../../Rissanen1978/Section4/Criterion.lean#L233)).

### The formalization

- The measure of independence for general models (E5). For the models (3.2), `∑ H_ε(eᵢ)` less the mean logarithm of the
  Jacobian of the function from `x` to `e` has nearly the minimizers of `R_ε`. This needs the change of variables for a
  triangular map that is increasing and absolutely continuous in its last variable, which is known (V. I. Bogachev,
  A. V. Kolesnikov and K. V. Medvedev, *Triangular transformations of measures*, Sb. Math. 196 (2005), Lemma 2.3, preprint
  <https://www.math.uni-bielefeld.de/~bibos/preprints/04-10-159.pdf>) and is not in Mathlib.
- The approximation of the length for models with `m > 0`, a hypothesis of [`minimizing_parameter_limit`](../../Rissanen1978/Section3/Limit.lean#L243). The noise
  computed from the initial conditions `e_i = 0` is not stationary. When the zeros of `b` are in the stable region it
  approaches the stationary solution geometrically, since two solutions differ by a solution of the homogeneous
  recurrence.
- Section 4 for vector processes, and the models with an input process (Section 9), which need the likelihood of a
  normal distribution with an unknown covariance matrix.
- The length for the integers of Rissanen's article of 1983, which would replace the prior distribution `1/j` in
  (3.4) (E4). Mathlib has Kraft's inequality for prefix-free codes with countably many words. The convergence of the
  sum of `2^(-log* n)` is missing.
- `Basic/InformationTheory/` holds general results that could go to Mathlib or to the library `InformationTheory`:
  Rényi's theorem, the entropy of a function of a discrete variable, and the limit of the entropies of truncated
  variables under a one-to-one function. They use the entropy of a density and the notion of a density of a random
  vector from the library `InformationTheory`.
- `External/Rissanen1976/` has the code with lengths that are not integers. The arithmetic code of the source, whose
  lengths are rational numbers with `∑ 2^(-lᵢ) ≤ 2^(-ε)`, is not formalized.
