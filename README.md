# Rissanen 1978, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-rissanen1978/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-rissanen1978/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of J. Rissanen (1978), "Modeling by shortest data description", Automatica 14,
465-471, <https://doi.org/10.1016/0005-1098(78)90005-5>, the paper that introduced the minimum description
length principle under this name.

The paper estimates a model of a time series, its real parameters and also their number, by a single
principle: choose the model with which the observed data, together with the parameters of the model, can
be written with the fewest digits. It bases the principle on Gibbs's inequality, relates the length of the
data to the independence of the noise that the model leaves, and derives a criterion for linear models with
Gaussian noise, in which each parameter is written with the precision that makes the total length least.

Formalized are Gibbs's theorem and the claims on code lengths of Section 2, the claims on the length of the data and the
independence of the noise of Section 3, and equations (4.1) to (4.10), with the results from other work that their
proofs use. Where a claim is false as printed, a corrected form is proved, or a theorem that shows why it fails, with
counterexamples where the difference is of substance. The derivation of Akaike's criterion, the models with an input
process and the criterion for vector processes are not formalized. The table below has the limits of each part.

- **The shortest length and the independence of the noise.** For a long string of data, the model with the shortest
  description need not leave the most independent noise, even among linear models. For stationary ergodic data and
  finitely many autoregressive models, each used with the density of its stationary noise, that noise is, up to an
  arbitrarily small number, at most as dependent as the noise of each stable model whose density is positive at the first
  values of its noise, as a normal density is ([`minimizing_parameter_stable`](Rissanen1978/Section3/Stable.lean#L292)). The theorems [`minimizing_parameter_limit`](Rissanen1978/Section3/Limit.lean#L243) and
  [`minimizing_parameter_limit_vector`](Rissanen1978/Section3/Vector.lean#L132) also cover models in which past values of the noise enter (`m > 0` in (4.1)) and vector
  processes. They assume that the length is approximated by the entropies of the noise. This is proved for stationary
  ergodic data and models without past noise, each used with the density of its stationary noise. For models with past noise
  and for vector processes it is not proved.
- **The length (4.4) is a formal objective**, a real-valued formula in the data, the parameters and the precisions. It can
  be read as the length of a description when the precision `ε` of the noise, the variance `r` and the precisions `δᵢ` of the
  parameters are positive, `ε` is small beside `√r`, and `δᵢ ≤ |ξᵢ|` for each parameter `ξᵢ`, and then as an ideal length,
  which need not be an integer. The Lean identity [`Rissanen1978Challenge.equation4_4`](palomar/Rissanen1978/Challenge.lean#L282) holds for all positive `ε`, `r` and `δᵢ`. Its terms are negative where
  `ε` times the density exceeds one, or where `0 < |ξᵢ| < δᵢ`, and the term of a coefficient that is zero is `log 0 = 0`.
- **The precisions (4.9)** minimize the right side of (4.8) as printed, [`meanLength`](palomar/Rissanen1978/Challenge.lean#L154). **The criterion (4.10)** gives its least value,
  up to a factor, constants and the term `-(n + m + 1)(ln 24 - 1)`, which the print omits. The mean
  of the length over the errors of the parameters has another term of the second order in the precisions, which changes the
  best precisions of the coefficients. [`equation4_8`](Rissanen1978/Section4/Criterion.lean#L121) gives this term, and [`equation4_9_corrected`](Rissanen1978/Section4/Criterion.lean#L473) and [`equation4_10_corrected`](Rissanen1978/Section4/Criterion.lean#L508)
  the best precisions and the criterion with it. The precisions that minimize the mean itself are not determined.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, p. 465: the criterion of Akaike | only the relation of its first term to the likelihood is proved; the derivation of the criterion is not formalized |
| Section 2, pp. 466 and 467: Gibbs's theorem, code lengths, equations (2.1) to (2.4) | proved; the equality in (2.1) for countably many numbers (E1) and the limit of long strings with the wrong model (E2) in corrected form |
| Section 3, pp. 467 to 469: dynamic models, the length (3.3), (3.4), the measure of independence (3.5), (3.6), also for vectors | proved, (3.6) for the positive precisions at which the data have a positive entropy; the minimization of the measure of independence for models that preserve volumes, false as printed (E5) |
| Section 3, p. 469: the least length in the limit of long data | false as printed (E6); proved for stationary ergodic data and finitely many autoregressive models, each with the density of its stationary noise, in the comparison with the stable ones whose density is positive at the first values of the noise. In the other order of the limits, proved for finitely many models that preserve volumes, also for vectors, under the assumption that the length is approximated by the entropies. The assumption is verified for stationary ergodic data and models without past noise, each with the density of its stationary noise, and not for models with past noise or for vectors |
| Section 4, pp. 469 to 471: linear models, equations (4.1) to (4.10) | proved for the formal objective (4.4); (4.6) (E7), the second derivatives with (4.7) and (4.8) (E8), and (4.10) (E10) in corrected form; (4.9) and (4.10) for the right side of (4.8) as printed |

All that is left out, with the remarks that have no precise statement, is listed in the report ([`docs/Rissanen1978/REPORT.md`](docs/Rissanen1978/REPORT.md), Section 9).

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Rissanen1978/Challenge.lean`](palomar/Rissanen1978/Challenge.lean), which states them in
Mathlib's vocabulary.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1, p. 466 | [`theorem1`](Rissanen1978/Section2/Gibbs.lean#L254) ★, [`theorem1_countable`](Rissanen1978/Section2/Gibbs.lean#L201) | Gibbs's theorem: `-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ`, with equality only for `p = q` |
| p. 466 | [`perSymbolLength_model`](Rissanen1978/Section2/SymbolCodes.lean#L84), [`entropyBits_le_of_decodable`](Rissanen1978/Section2/SymbolCodes.lean#L168) | the length per symbol of the code built from a model, and the mean length of any decodable code of the symbols, is at least the entropy of the source |
| (2.4), p. 467 | [`equation2_4`](Rissanen1978/Section2/TypeClass.lean#L202) ★, [`minMeanSize_tendsto`](Rissanen1978/Section2/TypeClass.lean#L285) | the strings with given frequencies need about `H(p)` bits per symbol with the best one-to-one code |
| p. 467 | [`wrongModel_mean_lt`](Rissanen1978/Section2/WrongModel.lean#L51), [`wrongModel_tendsto`](Rissanen1978/Section2/WrongModel.lean#L101), [`universal_code`](Rissanen1978/Section2/WrongModel.lean#L220) | a code made for the wrong model is longer for each length `N`; in the limit it need not be |
| (3.2), p. 467 | [`equation3_2`](Rissanen1978/Section3/Model.lean#L72) | an invertible model is a one-to-one correspondence between the data and the noise |
| (3.5), p. 469 | [`equation3_5`](Rissanen1978/Section3/Independence.lean#L93) ★ | for a precision `ε > 0`, Kullback's information of the truncated noise is `∑ H_ε(eᵢ) - H_ε(e₁, …, e_N)` |
| (3.6), p. 469 | [`equation3_6`](Rissanen1978/Section3/Ratio.lean#L149) ★ | for a noise that is a one-to-one function of the data, the entropies of the truncated noise and of the suitably truncated data have a ratio that tends to one; the data are truncated to a positive precision at which their entropy is positive |
| p. 469 | [`minimization`](Rissanen1978/Section3/Truncation.lean#L182) ★, [`minimization_counterexample`](Rissanen1978/Section3/Counterexample.lean#L252) | for models that preserve volumes, a model that minimizes the sum of the entropies has nearly the least measure of independence, in the comparison with each fixed model; this fails for general models |
| p. 469 | [`minimizing_parameter_stable`](Rissanen1978/Section3/Stable.lean#L292), [`minimizing_parameter_fixed_counterexample`](Rissanen1978/Section3/UnstableModel.lean#L621) | for many observations of a stationary ergodic process, among finitely many autoregressive models, the one with the shortest length is at most as dependent as every stable one whose density is positive at the first values of its noise, up to any `η > 0`; this can fail for unstable ones |
| p. 469 | [`noiseLength_limit`](Rissanen1978/Section3/Limit.lean#L111), [`minimizing_parameter_limit`](Rissanen1978/Section3/Limit.lean#L243) | for a stationary ergodic noise the first term of the length per observation tends to `h(p) - log ε`, nearly the entropy of a truncated value for small `ε`; among finitely many models that preserve volumes, if the length is approximated by the entropies in this way, the model with the shortest length has nearly the least measure of independence at all precisions below a bound that depends on the number of observations |
| p. 469 | [`minimization_vector`](Rissanen1978/Section3/Vector.lean#L72), [`minimizing_parameter_limit_vector`](Rissanen1978/Section3/Vector.lean#L132) | for vector processes, the claim on the minimization of the measure of independence, and that on the shortest length in the other order of the limits, under the same assumption on the length |
| (4.1), (4.4), pp. 469 and 470 | [`equation4_1`](Rissanen1978/Section4/Residual.lean#L27) ★, [`equation4_4`](Rissanen1978/Section4/Structure.lean#L28) ★ | the noise of a linear model, and the objective (4.4) as the sum of the terms of the noise, the parameters and the structure |
| (4.5), (4.6), p. 470 | [`equation4_5`](Rissanen1978/Section4/Minimum.lean#L109), [`equation4_6`](Rissanen1978/Section4/Minimum.lean#L164) ★ | the best variance `r̂`, and the value of the objective for it, for coefficients that are not zero |
| (4.7), (4.8), p. 470 | [`equation4_7`](Rissanen1978/Section4/Criterion.lean#L86), [`equation4_8`](Rissanen1978/Section4/Criterion.lean#L121) ★ | the objective for truncated parameters, and its mean over the errors, up to the third order in the precisions |
| (4.9), p. 470 | [`equation4_9`](Rissanen1978/Section4/Criterion.lean#L396) ★, [`equation4_9_corrected`](Rissanen1978/Section4/Criterion.lean#L473) | the precisions of the parameters that make the right side of (4.8) least, as printed, and with the term of the second order that the print leaves out |
| (4.10), p. 471 | [`equation4_10`](Rissanen1978/Section4/Criterion.lean#L410) ★, [`equation4_10_corrected`](Rissanen1978/Section4/Criterion.lean#L508) | the least value of the right side of (4.8) as the criterion `U`, and the term that `U` lacks; the same with the omitted term of the second order |
| p. 471 | [`length_of_zero_coefficient`](Rissanen1978/Section4/SmallCoefficient.lean#L88) | writing a small coefficient of a structure `(n, 0)` as zero, the others unchanged, lengthens the description |
| p. 471 | [`first_term_dominates`](Rissanen1978/Section4/Comparison.lean#L197), [`schwarz_difference`](Rissanen1978/Section4/Comparison.lean#L167) | the criterion divided by `N` approaches its first term, unless the products in its second term decrease or grow exponentially; its first and third terms together differ from Schwarz's criterion with the same variance by an amount that tends to zero |
| p. 471 | [`akaike_penalty_lt`](Rissanen1978/Section4/Comparison.lean#L133), [`akaike_penalty_lt_corrected`](Rissanen1978/Section4/Comparison.lean#L220) | the third term of `U` alone exceeds Akaike's penalty from `N = 6` on, and from `N = 64` on with the missing term |
| p. 471 | [`criterionU_lt_of_isLocalMin`](Rissanen1978/Section4/SmallCoefficient.lean#L309) | for at least ten observations, `U` prefers one autoregressive coefficient to none whenever the coefficient has a minimizing value, whatever the data |

The claims that the library states, with their labels, are in [`docs/Rissanen1978/paper_routes.tsv`](docs/Rissanen1978/paper_routes.tsv), and the readings of the
statements are in [`docs/Rissanen1978/REPORT.md`](docs/Rissanen1978/REPORT.md), Section 6.

## What the audit found

| | Finding |
| --- | --- |
| E5 | The measure of independence and the sum of the entropies need not have the same minimizing parameters. The two differ by the entropy of the whole noise, whose part that depends on the model is the mean of the logarithm of the Jacobian. The linear models of Section 4 preserve volumes, and for them the claim holds in the comparison with each fixed model |
| E6 | For many observations, the model with the shortest description need not have the most independent noise, even among linear models: `x_t = e_t` can have a shorter length than `x_t = 2 x_{t-1} + e_t` for data for which the noise of the second model is independent. Among finitely many autoregressive models, the claim holds in the comparison with the stable ones whose density is positive at the first values of the noise, as a normal density is |
| E12 | The conclusions suggest that the penalty of (4.10) for a redundant coefficient grows with the number of data. It does not: the second term cancels the growth of the third. For white noise the probability of too large a structure therefore does not tend to zero (by the central limit theorem, not formalized). With the rule for small coefficients the penalty is stronger than Akaike's, by a margin that does not grow |
| E10 | The final criterion (4.10) omits the term `-(n + m + 1)(ln 24 - 1)`, which depends on the structure. The penalty of each parameter is too large by about 2.18, for every number of data, which matters for coefficients of the size of their precision |
| E2 | A model that disagrees with the source costs nothing in the limit of the length per symbol when its entropy is not larger, and one code is minimal in the limit for all sources |
| E8 | The second derivatives of the length differ from those of its first two terms by amounts of the order of one, not `Δ/N`, and the mixed derivative is not zero. The mean (4.8) therefore has a further term of the second order in the precisions, and (4.9) and (4.10) are derived without it |
| E9 | The length has no least value when there is a coefficient, and the criterion need not have one; the minimizing parameters are local minimizers, which need not exist |
| E11 | The rule to write small coefficients as zero does not follow from the principle: for the structures `(n, 0)` it lengthens the description |
| E1 | For countably many numbers, equality in (2.1) characterizes `p = q` only when the entropy is finite |
| E4 | The prior probabilities `1/j` of the integers have an infinite sum, as the author noted in 1983 |
| E7 | Equation (4.6) has an extraneous `-1/2` |

The full list, with the misprints, is in [`docs/Rissanen1978/REPORT.md`](docs/Rissanen1978/REPORT.md), Section 3. The formal proofs follow the paper's, except
at the steps listed with their reasons in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's argument uses; the
  differences, with their reasons, are in [`docs/Rissanen1978/route_differences.tsv`](docs/Rissanen1978/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs and the findings were checked against the journal's pages by AI reviewers other
  than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | analysis, measure theory, the Kraft-McMillan inequality |
| [lean4-information-theory](https://github.com/vltanh/lean4-information-theory) (`InformationTheory`) | the entropy of densities, the ergodic theorem for averages along an orbit, Shannon's code, Shannon's theorem on the entropy behind a filter |

## Palomar

The submission is in [`palomar/Rissanen1978/`](palomar/Rissanen1978): [`Challenge.lean`](palomar/Rissanen1978/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Rissanen1978/Solution.lean) proves them from the library, and [`comparator.json`](palomar/Rissanen1978/comparator.json) configures Comparator. To run
it:

```sh
lake env lake comparator --config=palomar/Rissanen1978/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Rissanen1978/`](Rissanen1978) | the paper's library: `Defs` (the definitions of the Challenge) and `Section2` to `Section4` |
| [`Rissanen1978/Basic/`](Rissanen1978/Basic) | general mathematics: the entropy of truncated variables (Rényi's theorem, and its limit under one-to-one functions), Taylor's formula, means over boxes, words of binary digits |
| [`Rissanen1978/External/`](Rissanen1978/External) | the cited results on arithmetic coding |
| [`palomar/Rissanen1978/`](palomar/Rissanen1978) | the Palomar submission |
| [`docs/Rissanen1978/`](docs/Rissanen1978) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature, and formalizations of related results: [`docs/Rissanen1978/REPORT.md`](docs/Rissanen1978/REPORT.md),
  Section 10; what could come next: Section 11.
- C. S. Wallace and D. M. Boulton (1968), <https://doi.org/10.1093/comjnl/11.2.185>, have the shortest two-part
  description, with parameters of the best precision, for the classification of independent data.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le,
  who maintains it. Details in [`docs/Rissanen1978/CREDITS.md`](docs/Rissanen1978/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
