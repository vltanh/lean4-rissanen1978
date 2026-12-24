module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the library, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Rissanen1978/`
-- (`Basic/`, `External/` and the sections), the paper's Solution in `palomar/`, and the modules of
-- the package `InformationTheory` that these import, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Rissanen1978 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | LC_ALL=C sort
import all InformationTheory.Coding.ShannonCode
import all InformationTheory.Differential.Basic
import all InformationTheory.Differential.Gaussian
import all InformationTheory.Ensembles.AEP
import all InformationTheory.Ensembles.Basic
import all InformationTheory.Ensembles.BlockMixture
import all InformationTheory.Ensembles.Density
import all InformationTheory.Ensembles.Equipartition
import all InformationTheory.Ensembles.EquipartitionCells
import all InformationTheory.Ensembles.ErgodicTheorem
import all InformationTheory.Ensembles.Filter
import all InformationTheory.Ensembles.FilterDensity
import all InformationTheory.Ensembles.FilterEntropy
import all InformationTheory.Ensembles.FiniteFilter
import all InformationTheory.Ensembles.GaussianDuality
import all InformationTheory.Ensembles.MeanErgodic
import all InformationTheory.Ensembles.Mixing
import all InformationTheory.Ensembles.OutputDensity
import all InformationTheory.Ensembles.PositiveForm
import all InformationTheory.Ensembles.Samples
import all InformationTheory.Ensembles.SingularPart
import all InformationTheory.Ensembles.SingularSequence
import all InformationTheory.Ensembles.SpectralMeasure
import all InformationTheory.Ensembles.SymbolApprox
import all InformationTheory.Entropy.Basic
import all InformationTheory.Entropy.Properties
import all InformationTheory.EntropyPower.Basic
import all InformationTheory.EntropyPower.Minkowski
import all InformationTheory.EntropyPower.SecondMoment
import all InformationTheory.EntropyPower.Superadditivity
import all InformationTheory.EntropyPower.Tensorization
import all InformationTheory.EntropyPower.Transport
import all InformationTheory.MutualInfo.Basic
import all InformationTheory.RateDistortion.CodingBlocks
import all InformationTheory.Sampling.Basic
import all InformationTheory.Sources.StationaryLaw
import all Rissanen1978.Basic.Analysis.BoxAverage
import all Rissanen1978.Basic.Analysis.SecondOrderTaylor
import all Rissanen1978.Basic.Coding.BinaryWord
import all Rissanen1978.Basic.EReal.Sums
import all Rissanen1978.Basic.InformationTheory.BoundedDensity
import all Rissanen1978.Basic.InformationTheory.DiscreteLaw
import all Rissanen1978.Basic.InformationTheory.EntropyLimit
import all Rissanen1978.Basic.InformationTheory.LogLipschitz
import all Rissanen1978.Basic.InformationTheory.Quantization
import all Rissanen1978.Basic.InformationTheory.Truncation
import all Rissanen1978.Basic.InformationTheory.UniformLaw
import all Rissanen1978.Defs
import all Rissanen1978.External.Rissanen1976.ArithmeticCode
import all Rissanen1978.Section2.Gibbs
import all Rissanen1978.Section2.InfiniteEntropy
import all Rissanen1978.Section2.OneToOne
import all Rissanen1978.Section2.SymbolCodes
import all Rissanen1978.Section2.TypeClass
import all Rissanen1978.Section2.WrongModel
import all Rissanen1978.Section3.Blocks
import all Rissanen1978.Section3.Counterexample
import all Rissanen1978.Section3.FixedPrecision
import all Rissanen1978.Section3.Histogram
import all Rissanen1978.Section3.Independence
import all Rissanen1978.Section3.Length
import all Rissanen1978.Section3.Limit
import all Rissanen1978.Section3.Marginals
import all Rissanen1978.Section3.Model
import all Rissanen1978.Section3.Ratio
import all Rissanen1978.Section3.Stable
import all Rissanen1978.Section3.Truncation
import all Rissanen1978.Section3.UnstableModel
import all Rissanen1978.Section3.Vector
import all Rissanen1978.Section4.Comparison
import all Rissanen1978.Section4.Criterion
import all Rissanen1978.Section4.Example
import all Rissanen1978.Section4.LengthCalculus
import all Rissanen1978.Section4.Minimum
import all Rissanen1978.Section4.Residual
import all Rissanen1978.Section4.SmallCoefficient
import all Rissanen1978.Section4.Structure
import all Rissanen1978.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every claim of the paper that the library states, this prints the axioms its theorems depend on
and the results from prior work that they use. It then checks every declaration of the library, of the modules of the
package `InformationTheory` that it imports, and the theorems that Palomar's comparator checks. The
run fails if any of them depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound` (a `sorry` shows up as the axiom `sorryAx`). Its table of
results is the source of the report's dependency table.

It also writes the *route* of each of these claims to `.lake/route_deps.tsv`: the other claims that its
proof uses, found by following the proof through the helper lemmas of the library and stopping at
the theorems of the lists below. `scripts/route_check.py` compares these routes with the results
that the paper's proofs use, `docs/Rissanen1978/paper_routes.tsv`:

    python3 scripts/route_check.py check docs/Rissanen1978/paper_routes.tsv \
      --deps .lake/route_deps.tsv --accept docs/Rissanen1978/route_differences.tsv

The label of a theorem is the one its docstring names in backticks, and otherwise the one of the
lists. The audit warns of a theorem whose docstring has a label and that `paperResults` does not
list.

Keep one `import all` line per module, each on its own line: a module that is missing is still
imported through the others, but without its proofs, and the audit then misses the axioms and the
routes inside them.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with their labels: the theorems of `External/`, Rényi's theorem of
`Basic/`, and the ergodic theorem and Shannon's theorem on the entropy behind a filter of the
package `InformationTheory`. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("ext:arithmetic-code", ``Rissanen1978.External.Rissanen1976.arithmeticCode_spec),
   ("ext:kraft", ``Rissanen1978.External.Rissanen1976.kraft_of_decodable),
   ("ext:ergodic-theorem", ``InformationTheory.tendsto_birkhoffAverage_of_ergodic),
   ("ext:renyi1959", ``InformationTheory.tendsto_lawEntropy_truncate),
   ("ext:shannon1948", ``InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput)]

/-- The claims of the paper that the library states, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("eq:1.1", ``Rissanen1978.equation1_1),
   ("rem:least-squares", ``Rissanen1978.neg_logLikelihood_le_iff),
   ("thm:1", ``Rissanen1978.lagrangian_stationary),
   ("thm:1", ``Rissanen1978.theorem1),
   ("rem:countable", ``Rissanen1978.theorem1_countable),
   ("rem:countable", ``Rissanen1978.theorem1_countable_counterexample),
   ("eq:2.3", ``Rissanen1978.equation2_3),
   ("rem:per-symbol", ``Rissanen1978.perSymbolLength_tendsto),
   ("rem:per-symbol", ``Rissanen1978.perSymbolLength_model),
   ("rem:per-symbol", ``Rissanen1978.frequency_tendsto_of_independent),
   ("eq:2.4", ``Rissanen1978.frequency_tendsto_of_ergodic),
   ("rem:kraft", ``Rissanen1978.entropyBits_le_sum_mul_length),
   ("rem:kraft", ``Rissanen1978.kraft_eq_of_best),
   ("rem:kraft", ``Rissanen1978.entropyBits_le_of_decodable),
   ("rem:count", ``Rissanen1978.card_stringsWith),
   ("rem:one-to-one", ``Rissanen1978.oneToOne_numbers),
   ("rem:one-to-one", ``Rissanen1978.oneToOne_words),
   ("rem:one-to-one", ``Rissanen1978.oneToOne_words_example),
   ("rem:sixteen", ``Rissanen1978.first_sixteen_integers),
   ("eq:stirling", ``Rissanen1978.abs_logb_card_stringsWith_sub_le),
   ("eq:2.4", ``Rissanen1978.equation2_4),
   ("eq:2.4", ``Rissanen1978.equation2_4_ergodic),
   ("rem:first-S", ``Rissanen1978.firstNumbers_mean_le),
   ("rem:first-S", ``Rissanen1978.minMeanSize_tendsto),
   ("rem:wrong-strings", ``Rissanen1978.wrongModel_mean_lt),
   ("rem:impossible", ``Rissanen1978.minimal_for_at_most_one),
   ("rem:impossible", ``Rissanen1978.wrongModel_tendsto),
   ("rem:impossible", ``Rissanen1978.universal_code),
   ("eq:3.2", ``Rissanen1978.equation3_2),
   ("rem:marginals", ``Rissanen1978.marginals_determine_joint),
   ("rem:marginals-length", ``Rissanen1978.descriptionLength_marginals),
   ("eq:3.3", ``Rissanen1978.equation3_3),
   ("eq:3.4", ``Rissanen1978.noiseLength_nonneg),
   ("eq:3.4", ``Rissanen1978.paramLength_eq),
   ("rem:redundant", ``Rissanen1978.redundant_parameters),
   ("rem:prior", ``Rissanen1978.no_prior_one_div),
   ("rem:digits", ``Rissanen1978.precision_three_digits),
   ("rem:overfit", ``Rissanen1978.histogram_limit),
   ("eq:3.5", ``Rissanen1978.equation3_5),
   ("eq:3.5", ``Rissanen1978.equation3_5_density),
   ("rem:independent", ``Rissanen1978.dependence_nonneg_and_eq_zero_iff),
   ("rem:independent", ``Rissanen1978.eq_pi_marginal_iff),
   ("eq:3.6", ``Rissanen1978.equation3_6),
   ("eq:3.6", ``Rissanen1978.equation3_6_model),
   ("eq:3.6", ``Rissanen1978.tendsto_ratio_of_density),
   ("rem:ratio", ``Rissanen1978.truncatedDependence_div),
   ("rem:min", ``Rissanen1978.minimization),
   ("rem:min", ``Rissanen1978.minimization_models),
   ("rem:min", ``Rissanen1978.tendsto_truncatedDependence),
   ("rem:min-counterexample", ``Rissanen1978.minimization_counterexample),
   ("rem:limit", ``Rissanen1978.noiseLength_limit),
   ("rem:limit", ``Rissanen1978.noiseLength_limit_wrongModel),
   ("rem:limit-minimizer", ``Rissanen1978.minimizing_parameter_stable),
   ("rem:limit-minimizer", ``Rissanen1978.minimizing_parameter_fixed),
   ("rem:limit-minimizer", ``Rissanen1978.minimizing_parameter_limit),
   ("rem:limit-minimizer", ``Rissanen1978.noiseLength_approx_of_stationary),
   ("rem:limit-minimizer", ``Rissanen1978.noiseLength_lower_of_stationary),
   ("rem:limit-counterexample", ``Rissanen1978.minimizing_parameter_fixed_counterexample),
   ("rem:vector", ``Rissanen1978.vectorDependence_eq),
   ("rem:vector", ``Rissanen1978.minimization_vector),
   ("rem:vector", ``Rissanen1978.noiseLength_limit_vector),
   ("rem:vector", ``Rissanen1978.minimizing_parameter_limit_vector),
   ("eq:4.1", ``Rissanen1978.equation4_1),
   ("eq:4.1", ``Rissanen1978.DynamicModel.volumePreserving_linear),
   ("eq:4.3", ``Rissanen1978.equation4_3),
   ("eq:4.3", ``Rissanen1978.totalLength_sub_totalLength_precision),
   ("eq:4.4", ``Rissanen1978.equation4_4),
   ("eq:4.4", ``Rissanen1978.noiseTerm_nonneg_iff),
   ("eq:4.4", ``Rissanen1978.paramTerm_nonneg_iff),
   ("eq:4.5", ``Rissanen1978.equation4_5),
   ("eq:4.6", ``Rissanen1978.equation4_6),
   ("eq:4.6", ``Rissanen1978.equation4_6_printed_ne),
   ("eq:4.6", ``Rissanen1978.isLocalMin_totalLength_withBestVar_iff),
   ("eq:4.6", ``Rissanen1978.totalLength_withBestVar_not_bddBelow),
   ("eq:hessian", ``Rissanen1978.secondDerivatives),
   ("eq:hessian", ``Rissanen1978.partial₂_none_some_ne_zero),
   ("eq:hessian", ``Rissanen1978.partial₂_log_varHat_pos),
   ("eq:4.7", ``Rissanen1978.equation4_7),
   ("eq:4.8", ``Rissanen1978.equation4_8),
   ("eq:4.9", ``Rissanen1978.equation4_9),
   ("eq:4.9", ``Rissanen1978.equation4_9_corrected),
   ("eq:4.6", ``Rissanen1978.isLocalMin_totalLength_example),
   ("rem:ratio-lt-one", ``Rissanen1978.example_ratio_lt_one),
   ("rem:ratio-lt-one", ``Rissanen1978.length_of_zero_coefficient),
   ("eq:4.6", ``Rissanen1978.correlation_of_isLocalMin),
   ("eq:4.10", ``Rissanen1978.equation4_10),
   ("eq:4.10", ``Rissanen1978.equation4_10_corrected),
   ("eq:4.10", ``Rissanen1978.correctedCurvature_eq_mul),
   ("eq:4.10", ``Rissanen1978.criterionU_not_bddBelow),
   ("rem:akaike", ``Rissanen1978.criterionU_eq_ratio),
   ("rem:akaike", ``Rissanen1978.akaike_lt_criterionU),
   ("rem:akaike", ``Rissanen1978.akaike_penalty_lt),
   ("rem:akaike", ``Rissanen1978.criterionU_corrected_eq_ratio),
   ("rem:akaike", ``Rissanen1978.akaike_penalty_lt_corrected),
   ("rem:akaike", ``Rissanen1978.penalty_lt_gain),
   ("rem:akaike", ``Rissanen1978.criterionU_lt_of_isLocalMin),
   ("rem:dominant", ``Rissanen1978.first_term_dominates),
   ("rem:last-term", ``Rissanen1978.last_term_negligible),
   ("rem:schwarz", ``Rissanen1978.schwarz_difference),
   ("rem:usual-criteria", ``Rissanen1978.iInf_sumSq_le),
   ("rem:overfit-structure", ``Rissanen1978.exists_sumSq_lt),
   ("rem:overfit-structure", ``Rissanen1978.ae_exists_sumSq_lt),
   ("rem:redundant-counterexample", ``Rissanen1978.redundant_shorter)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Rissanen1978/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Rissanen1978Challenge.theorem1,
   ``Rissanen1978Challenge.equation2_4,
   ``Rissanen1978Challenge.equation3_5,
   ``Rissanen1978Challenge.equation3_6,
   ``Rissanen1978Challenge.minimization,
   ``Rissanen1978Challenge.equation4_1,
   ``Rissanen1978Challenge.volumePreserving_residual,
   ``Rissanen1978Challenge.equation4_4,
   ``Rissanen1978Challenge.equation4_6,
   ``Rissanen1978Challenge.equation4_8,
   ``Rissanen1978Challenge.equation4_9,
   ``Rissanen1978Challenge.equation4_10]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the paper's library: under the root `Rissanen1978` (`Basic/`,
`External/`, the sections), but neither the Challenge nor the Solution. -/
meta def isPaperModule (m : Name) : Bool :=
  (`Rissanen1978).isPrefixOf m && m != `Rissanen1978.Challenge && m != `Rissanen1978.Solution

/-- Whether `m` is a module of the libraries: of the paper's library, its Solution, or under the
root of the library that this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  isPaperModule m || m == `Rissanen1978.Solution ||
    (`InformationTheory).isPrefixOf m

/-- The constants declared in the modules that satisfy `p`. -/
meta def constantsOf (env : Environment) (p : Name → Bool) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if p m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The listed results that the proof of `root` uses: those reached from it through constants of
the library, without looking inside the proofs of listed results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- Whether `s` has the form of a label of the paper's claims, as `thm:1`, `eq:3.5`,
`rem:kraft` or `ext:renyi1959`. -/
meta def isLabel (s : String) : Bool :=
  match s.splitOn ":" with
  | kind :: _ :: _ =>
    ["thm", "ext", "eq", "rem"].contains kind ||
      ["s", "app"].any fun p => kind.startsWith p && (kind.drop p.length).isNat
  | _ => false

/-- The labels that the docstring of `c` names: its code spans of the form of a label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.any (fun ch => ch.isWhitespace || ch == ',') && isLabel part then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := constantsOf env isLibraryModule
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ (externalResults).map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then
      unless bad.contains c do bad := bad.push c
  -- The routes: for each listed result, its labels and the listed results it uses.
  let listed := paperResults ++ externalResults
  let results : NameSet := listed.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in listed do
    let labels ← docLabels env n
    let labels := if labels.isEmpty then #[label] else labels
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  -- The theorems of the paper's library with a label that `paperResults` does not list.
  let mut unlisted : Array String := #[]
  for c in constantsOf env isPaperModule do
    if results.contains c || c.isInternalDetail then continue
    let labels ← docLabels env c
    unless labels.isEmpty do unlisted := unlisted.push s!"{labels[0]!}\t{c}"
  unless unlisted.isEmpty do
    logWarning ("theorems with a label that `paperResults` does not list:\n" ++
      "\n".intercalate unlisted.toList)
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the libraries: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
