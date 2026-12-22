# Rissanen 1976: arithmetic coding

J. J. Rissanen, *Generalized Kraft Inequality and Arithmetic Coding*, IBM Journal of Research and
Development 20 (1976), 198-203, <https://doi.org/10.1147/rd.203.0198>: reference [10] of the paper.

The paper takes two facts from it (pp. 466 and 467):

| Fact | Lean | Argument |
| --- | --- | --- |
| Decoding is possible only if the lengths `lᵢ` of the codewords satisfy `∑ 2 ^ (-lᵢ) ≤ 1` | [`External.Rissanen1976.kraft_of_decodable`](ArithmeticCode.lean#L212) | the Kraft-McMillan inequality of Mathlib, `InformationTheory.kraft_mcmillan_inequality` |
| The symbols can be allotted lengths `lᵢ` that are not integers, by a code of the string that is a sum of suitably shifted terms, one for each symbol, which overlap | [`External.Rissanen1976.arithmeticCode_spec`](ArithmeticCode.lean#L184) | below |

The code of a string `x₁ … x_N` is built from the number
`C(x) = ∑ₜ 2 ^ (-(l_{x₁} + ⋯ + l_{x_{t-1}})) Q_{xₜ}`, with `Qᵢ = ∑_{j < i} 2 ^ (-lⱼ)`: the term of the
symbol `xₜ` is shifted by the length of the string before it. When `∑ 2 ^ (-lᵢ) ≤ 1`, the intervals
`[C(x), C(x) + 2 ^ (-l(x)))`, where `l(x) = l_{x₁} + ⋯ + l_{x_N}`, are disjoint for different strings of
the same length. The codeword of `x` is the first `⌈l(x)⌉ + 1` binary digits of a number of its
interval, chosen so that the dyadic interval of the codeword lies in that of the string. The code is
then one-to-one and prefix-free, and its codewords have fewer than `l(x) + 2` bits, which for the
length per symbol is as good as `l(x)`.

The last step is the argument of the Shannon-Fano-Elias code (T. M. Cover and J. A. Thomas, *Elements
of Information Theory*, Section 5.9). The source's own argument, for terms of finite precision, was
not consulted: only the abstract of the article was available. The paper uses the statement, not the
proof.
