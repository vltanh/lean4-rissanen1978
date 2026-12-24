# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, and whose standing
  choices for such work are the closest correct version of a claim that is false as printed, and fidelity to the
  paper before anything else.
- Formalization: Claude Code 2.1.354, and 2.1.357 for the revision, in the VS Code extension, in one session. The model of the main session
  and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`); Claude Haiku 5.5 (`claude-haiku-5-5`) read a web
  page.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.2, and 4.8.3 for the
  revision.
- Review: no person has reviewed the proofs. Sub-agents other than the writer (Claude Opus 5.6) checked the
  statements, the proofs, the findings and the account of the literature.

## First formalization (2026-12-21)

How it was made:

- The main session read the pages of the journal, which has no TeX source for the paper, wrote the inventory of its
  claims, and checked the formulas of Sections 2 and 4 numerically.
- The main session wrote the statements and the proofs: Section 4, Section 2, Rényi's theorem, Section 3, and then the
  Challenge and the Solution.
- A sub-agent compared the statements and the Challenge with the journal, and another the proofs with the paper's
  arguments and the first list of findings with its pages. Their work changed statements and findings: (3.6)
  is proved for every noise that is a one-to-one function of the data, the minimization of `R_ε` for any set of
  models, and the claims for vector processes were added.
- A sub-agent surveyed the literature, and the main session wrote the report.
- While looking for questions that the paper leaves open, the main session found and proved that the criterion
  (4.10) keeps every autoregressive coefficient of a structure `(1, 0)` that has a minimizing value (E12).
- Two more sub-agents checked the report: one the findings, the departures, the README and the statements that changed
  after the first review, the other the account of the literature against its sources. The first one pointed out that
  the paper lets `N` grow for a fixed precision. The main session then found the counterexample to the claim in this
  order of the limits, and proved the claim for the comparison with stable models (E6).
- Another sub-agent checked these theorems, in two rounds, with the findings on them and on the criterion (4.10). It found
  that a density that vanishes at a value of the noise makes the length infinite, and its Lean proofs gave the condition on
  the open unit disc in place of the closed one, and the weaker hypotheses on the densities.
- One sub-agent read a web page, and one checked ideas for further work.
- The main session ran the build, the audit, the route check and Comparator on the final commits.

Figures, from the start (2026-12-21 21:09 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-21 23:44 PST):

| | |
| --- | --- |
| Elapsed time | 2.6 h |
| Sub-agents | 8, at most 3 at once |
| Working time of the sub-agents, summed | 1.8 h |
| Tool calls | 544 by sub-agents, 441 by the main session |
| Tokens of the sub-agents | 0.49M output, 2.84M input, 35M cache reads |
| Tokens of the main session | 0.93M output, 2.97M input, 62M cache reads |
| Model calls | Claude Opus 5.6: 497; Claude Haiku 5.5: 2 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came
after that commit: these credits, the metadata of the submission and the last checks.

## Revision after Palomar's editorial review (2026-12-23)

The maintainer passed on the review, which asked for bounded claims of coverage, for a description of (4.4), (4.9) and
(4.10) as what is proved, and for the domains of the formulas.

How it was made:

- The main session changed the statements of the Challenge: a positive precision in (3.5), positive precisions of the data
  at which their entropy is positive in (3.6), positive precisions in (4.4), nonzero coefficients in (4.6), and a positive
  variance and precision in (4.9). It proved the best precisions and the criterion with the second sum of (4.8), and the
  conditions under which the terms of (4.4) are nonnegative, and rewrote the abstract, the scope, and the passages
  concerned of the README and the report.
- A sub-agent checked the revision against the review, the code and pages 468 to 471 of the journal. It found no error in
  the statements. Its corrections to the documents were applied: the approximation of the length by the entropies is
  proved only for models used with the density of their own stationary noise, and the condition `ε² ≤ 2πr` makes the
  terms of the noise nonnegative without making them near the lengths of a code.
- The main session ran the build, the audit, the route check and Comparator on the revision.

Figures, from the start (2026-12-23 18:25 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-23 18:41 PST):

| | |
| --- | --- |
| Elapsed time | 0.3 h |
| Sub-agents | 1 |
| Working time of the sub-agent | 0.1 h |
| Tool calls | 34 by the sub-agent, 37 by the main session |
| Tokens of the sub-agent | 0.04M output, 0.24M input, 2M cache reads |
| Tokens of the main session | 0.08M output, 0.28M input, 5M cache reads |
| Model calls | Claude Opus 5.6: 40 |
