module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of
-- `Peixoto2014Hierarchical/` and the paper's Solution in `palomar/`, and every module of the
-- libraries this repository requires, but no Challenge, which holds a copy of its paper's
-- definitions under the library's names. Generate the lines of `Peixoto2014Hierarchical/` and
-- `palomar/` with
--   { find Peixoto2014Hierarchical -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciCommunityDetection
import all NetSciSbm
import all NetSciSbm.Blocks.Move
import all NetSciSbm.Count.Basic
import all NetSciSbm.Count.Configurations
import all NetSciSbm.Count.Directed
import all NetSciSbm.Count.Multigraphs
import all NetSciSbm.Count.SimpleGraphs
import all NetSciSbm.ForMathlib.Algebra.OrderedPairs
import all NetSciSbm.ForMathlib.Analysis.LogFactorial
import all NetSciSbm.ForMathlib.Combinatorics.BinaryEntropy
import all NetSciSbm.ForMathlib.Combinatorics.Compositions
import all NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
import all NetSciSbm.ForMathlib.Combinatorics.Multichoose
import all NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
import all NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
import all NetSciSbm.ForMathlib.Probability.MetropolisHastings
import all NetSciSbm.ForMathlib.Topology.HasSumPi
import all NetSciSbm.Likelihood.Microcanonical
import all NetSciSbm.Likelihood.Poisson
import all NetSciSbm.Prior.Partition
import all NetSciSbm.Prior.Simplex
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all Karrer2011.Basic.Analysis.SpecialFunctions.LogTangent
import all Karrer2011.Basic.Probability.Gamma
import all Karrer2011.Basic.Probability.PoissonPi
import all Karrer2011.Bridge
import all Karrer2011.Conclusions
import all Karrer2011.ConjugatePrior
import all Karrer2011.Defs
import all Karrer2011.DegreeCorrected
import all Karrer2011.Generation
import all Karrer2011.Heuristic
import all Karrer2011.Introduction
import all Karrer2011.Model
import all Karrer2011.Regroup
import all Karrer2011.Results
import all Karrer2011.Solution
import all Karrer2011.StandardSBM
import all Karrer2011.VertexMove
import all Peixoto2012.Basic.Analysis.SpecialFunctions.BinaryEntropy
import all Peixoto2012.Canonical
import all Peixoto2012.Defs
import all Peixoto2012.Detection.Bias
import all Peixoto2012.Detection.Greedy
import all Peixoto2012.Detection.LogLikelihood
import all Peixoto2012.Detection.Sampler
import all Peixoto2012.External.BickelChen2009.Basic
import all Peixoto2012.External.King2004.Basic
import all Peixoto2012.External.Taylor1981.Basic
import all Peixoto2012.External.TrevesPanzeri1995.Basic
import all Peixoto2012.HardConstraints.Configurations
import all Peixoto2012.HardConstraints.Expansions
import all Peixoto2012.HardConstraints.Heuristic
import all Peixoto2012.HardConstraints.Probabilities
import all Peixoto2012.KarrerNewman
import all Peixoto2012.Multigraphs.Count
import all Peixoto2012.Multigraphs.SoftDegree
import all Peixoto2012.Multigraphs.SoftMaximum
import all Peixoto2012.Multigraphs.Standard
import all Peixoto2012.SimpleGraphs.Count
import all Peixoto2012.SimpleGraphs.SoftDegree
import all Peixoto2012.SimpleGraphs.SoftMaximum
import all Peixoto2012.SimpleGraphs.Standard
import all Peixoto2012.Solution
import all Peixoto2014Hierarchical.Algorithm
import all Peixoto2014Hierarchical.AppendixA
import all Peixoto2014Hierarchical.AppendixB
import all Peixoto2014Hierarchical.AppendixC
import all Peixoto2014Hierarchical.Basic.Probability.Distributions.PoissonEntropy
import all Peixoto2014Hierarchical.Benchmarks
import all Peixoto2014Hierarchical.Bridges
import all Peixoto2014Hierarchical.Counts
import all Peixoto2014Hierarchical.Defs
import all Peixoto2014Hierarchical.Entropies
import all Peixoto2014Hierarchical.External.Peixoto2013.DescriptionLength
import all Peixoto2014Hierarchical.Model
import all Peixoto2014Hierarchical.ModelSelection
import all Peixoto2014Hierarchical.ResolutionLimit.Merge
import all Peixoto2014Hierarchical.ResolutionLimit.PlantedPartition
import all Peixoto2014Hierarchical.ResolutionLimit.Scaling
import all Peixoto2014Hierarchical.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq", ``NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq),
   ("NetworkScience.Multigraph.card_blockEdges_eq", ``NetworkScience.Multigraph.card_blockEdges_eq),
   ("NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq", ``NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq),
   ("NetworkScience.Multigraph.Directed.card_blockEdges_eq", ``NetworkScience.Multigraph.Directed.card_blockEdges_eq),
   ("Peixoto2012.equation7", ``Peixoto2012.equation7),
   ("Peixoto2012.equation7_directed", ``Peixoto2012.equation7_directed),
   ("Peixoto2012.equation8", ``Peixoto2012.equation8),
   ("Peixoto2012.equation9", ``Peixoto2012.equation9)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("peixoto2014-hierarchical:c:consistency", ``Peixoto2014Hierarchical.sum_blockSizes),
   ("peixoto2014-hierarchical:c:consistency", ``Peixoto2014Hierarchical.sum_blockMatrix),
   ("peixoto2014-hierarchical:c:consistency", ``Peixoto2014Hierarchical.levelTotals),
   ("peixoto2014-hierarchical:c:trivial-min", ``Peixoto2014Hierarchical.nestedEntropy_singletons_le),
   ("peixoto2014-hierarchical:eq:sm", ``Peixoto2014Hierarchical.card_multigraphs),
   ("peixoto2014-hierarchical:c:omega-t", ``Peixoto2014Hierarchical.card_simpleGraphs),
   ("peixoto2014-hierarchical:c:sizes-count", ``Peixoto2014Hierarchical.card_sizeVectors),
   ("peixoto2014-hierarchical:c:partition-count", ``Peixoto2014Hierarchical.card_labellings_of_sizes),
   ("peixoto2014-hierarchical:eq:dli", ``Peixoto2014Hierarchical.partitionDL_eq_log_card),
   ("peixoto2014-hierarchical:c:uniform-code", ``Peixoto2014Hierarchical.log_card_labellings),
   ("peixoto2014-hierarchical:eq:dli-approx", ``Peixoto2014Hierarchical.partitionDL_bounds),
   ("peixoto2014-hierarchical:eq:dli-approx", ``Peixoto2014Hierarchical.log_multichoose_le),
   ("peixoto2014-hierarchical:c:uniform-recover", ``Peixoto2014Hierarchical.partitionDL_of_uniform),
   ("peixoto2014-hierarchical:c:much-smaller", ``Peixoto2014Hierarchical.partitionDL_skewed_div_tendsto),
   ("peixoto2014-hierarchical:c:poisson", ``Peixoto2014Hierarchical.degreeDL_poisson),
   ("peixoto2014-hierarchical:c:poisson-equal", ``Peixoto2014Hierarchical.sparse_dc_poisson),
   ("peixoto2014-hierarchical:c:dc-shorter", ``Peixoto2014Hierarchical.sparse_dc_eq_sub_kl),
   ("peixoto2014-hierarchical:c:dc-shorter", ``Peixoto2014Hierarchical.sparse_dc_lt),
   ("peixoto2014-hierarchical:c:lt-lt-lc", ``Peixoto2014Hierarchical.degreeDL_poisson_pos),
   ("peixoto2014-hierarchical:c:upper-bound-2013", ``Peixoto2014Hierarchical.degreeDL_le_peixoto2013),
   ("peixoto2014-hierarchical:c:sc-constant", ``Peixoto2014Hierarchical.sparseEntropyC_sub),
   ("peixoto2014-hierarchical:eq:dl_flat", ``Peixoto2014Hierarchical.descriptionLength_flat),
   ("peixoto2014-hierarchical:c:only-difference", ``Peixoto2014Hierarchical.flatModelDL_sub_peixoto2013),
   ("peixoto2014-hierarchical:c:min-nested-le-flat", ``Peixoto2014Hierarchical.iInf_descriptionLength_le_iInf_flat),
   ("peixoto2014-hierarchical:c:pp-total", ``Peixoto2014Hierarchical.sum_ppMatrix),
   ("peixoto2014-hierarchical:c:pp-c1", ``Peixoto2014Hierarchical.ppThreshold_one),
   ("peixoto2014-hierarchical:c:pp-entropy", ``Peixoto2014Hierarchical.sparseEntropyT_pp),
   ("peixoto2014-hierarchical:c:pp-entropy", ``Peixoto2014Hierarchical.sparseEntropyT_pp_subdivided),
   ("peixoto2014-hierarchical:c:strong-threshold", ``Peixoto2014Hierarchical.strong_threshold),
   ("peixoto2014-hierarchical:c:merge", ``Peixoto2014Hierarchical.descriptionLength_merge),
   ("peixoto2014-hierarchical:c:merge-E", ``Peixoto2014Hierarchical.descriptionLength_merge_eq),
   ("peixoto2014-hierarchical:c:merge-printed", ``Peixoto2014Hierarchical.mergeDelta_lt_printed),
   ("peixoto2014-hierarchical:c:merge-approx", ``Peixoto2014Hierarchical.mergeDelta_approx),
   ("peixoto2014-hierarchical:c:merge-threshold", ``Peixoto2014Hierarchical.mergeDelta_neg_of),
   ("peixoto2014-hierarchical:c:merge-threshold", ``Peixoto2014Hierarchical.mergeDelta_pos_of),
   ("peixoto2014-hierarchical:c:dS-merge", ``Peixoto2014Hierarchical.mergeEntropy_tendsto),
   ("peixoto2014-hierarchical:c:dS-merge", ``Peixoto2014Hierarchical.log_two_mul_le_mergeEntropyLimit),
   ("peixoto2014-hierarchical:c:merge-flat", ``Peixoto2014Hierarchical.flatModelDL_merge),
   ("peixoto2014-hierarchical:c:merge-flat-dense", ``Peixoto2014Hierarchical.flatMergeDelta_strictAnti_edges),
   ("peixoto2014-hierarchical:c:merge-flat-dense", ``Peixoto2014Hierarchical.flatMergeDelta_strictAnti_nodes),
   ("peixoto2014-hierarchical:eq:bstar", ``Peixoto2014Hierarchical.printedDL_minimizer_tendsto),
   ("peixoto2014-hierarchical:eq:bstar", ``Peixoto2014Hierarchical.printedDL_exists_isMinOn),
   ("peixoto2014-hierarchical:c:dl-opt-exact", ``Peixoto2014Hierarchical.regularModelDL_expansion),
   ("peixoto2014-hierarchical:c:dl-opt-printed", ``Peixoto2014Hierarchical.printedDL_sub_regularModelDL_tendsto),
   ("peixoto2014-hierarchical:c:bstar-exact", ``Peixoto2014Hierarchical.regular_minimizer_theta),
   ("peixoto2014-hierarchical:c:moves-construct", ``Peixoto2014Hierarchical.Move.reachable),
   ("peixoto2014-hierarchical:c:moves-construct", ``Peixoto2014Hierarchical.Move.reachable_nonincreasing),
   ("peixoto2014-hierarchical:c:resize-local", ``Peixoto2014Hierarchical.descriptionLength_resize),
   ("peixoto2014-hierarchical:c:resize-local", ``Peixoto2014Hierarchical.descriptionLength_resize_top),
   ("peixoto2014-hierarchical:c:resize-local", ``Peixoto2014Hierarchical.levelDL_resize),
   ("peixoto2014-hierarchical:c:same-networks", ``Peixoto2014Hierarchical.descriptionLength_sub_of_same_lowest),
   ("peixoto2014-hierarchical:eq:st", ``Peixoto2014Hierarchical.denseEntropyT_sub_entropyT),
   ("peixoto2014-hierarchical:eq:st_s_a", ``Peixoto2014Hierarchical.sparseEntropyT_sub_denseEntropyT),
   ("peixoto2014-hierarchical:c:bern-max", ``Peixoto2014Hierarchical.denseLikelihood_isGreatest),
   ("peixoto2014-hierarchical:c:refine-likelihood", ``Peixoto2014Hierarchical.denseEntropyT_le_comp),
   ("peixoto2014-hierarchical:eq:A7", ``Peixoto2014Hierarchical.log_denseIntegratedLikelihood),
   ("peixoto2014-hierarchical:eq:bms_dense", ``Peixoto2014Hierarchical.denseIntegratedLikelihood_bounds),
   ("peixoto2014-hierarchical:eq:bms_dense", ``Peixoto2014Hierarchical.sum_log_pairCounts),
   ("peixoto2014-hierarchical:eq:bms_dense", ``Peixoto2014Hierarchical.denseIntegratedLikelihood_dense_tendsto),
   ("peixoto2014-hierarchical:c:dense-degree", ``Peixoto2014Hierarchical.avgDegree_half),
   ("peixoto2014-hierarchical:eq:il_summary", ``Peixoto2014Hierarchical.integratedLikelihood_eq_joint),
   ("peixoto2014-hierarchical:eq:A6", ``Peixoto2014Hierarchical.log_partitionPrior),
   ("peixoto2014-hierarchical:c:sparse-max", ``Peixoto2014Hierarchical.sparseLikelihood_max_bounds),
   ("peixoto2014-hierarchical:eq:bms_sparse", ``Peixoto2014Hierarchical.sparseIntegratedLikelihood),
   ("peixoto2014-hierarchical:c:bms-equals-mdl", ``Peixoto2014Hierarchical.log_integratedLikelihood),
   ("peixoto2014-hierarchical:c:bms-equals-mdl", ``Peixoto2014Hierarchical.integratedLikelihood_eq_exp),
   ("peixoto2014-hierarchical:c:dense-penalties", ``Peixoto2014Hierarchical.penalty_mdl_tendsto),
   ("peixoto2014-hierarchical:c:dense-penalties", ``Peixoto2014Hierarchical.penalty_bms_tendsto),
   ("peixoto2014-hierarchical:c:vi-zero", ``Peixoto2014Hierarchical.variationOfInformation_nonneg),
   ("peixoto2014-hierarchical:c:vi-zero", ``Peixoto2014Hierarchical.variationOfInformation_eq_zero_iff),
   ("peixoto2014-hierarchical:eq:smd_a", ``Peixoto2014Hierarchical.card_directedMultigraphs),
   ("peixoto2014-hierarchical:eq:std_a", ``Peixoto2014Hierarchical.directedDenseEntropy_bounds),
   ("peixoto2014-hierarchical:eq:std_s_a", ``Peixoto2014Hierarchical.directedSparseEntropy_bounds)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of each
`palomar/<Paper>/comparator.json`), as the Solutions restate them. -/
meta def solutionResults : List Name :=
  [``Peixoto2014HierarchicalChallenge.card_multigraphs, ``Peixoto2014HierarchicalChallenge.card_simpleGraphs, ``Peixoto2014HierarchicalChallenge.descriptionLength_flat, ``Peixoto2014HierarchicalChallenge.iInf_descriptionLength_le_iInf_flat, ``Peixoto2014HierarchicalChallenge.integratedLikelihood_eq_exp, ``Peixoto2014HierarchicalChallenge.descriptionLength_merge, ``Peixoto2014HierarchicalChallenge.mergeDelta_lt_printed, ``Peixoto2014HierarchicalChallenge.printedDL_minimizer_tendsto, ``Peixoto2014HierarchicalChallenge.modelDL_regularHierarchy, ``Peixoto2014HierarchicalChallenge.regularHierarchy_complete, ``Peixoto2014HierarchicalChallenge.regularModelDL_expansion, ``Peixoto2014HierarchicalChallenge.printedDL_sub_regularModelDL_tendsto, ``Peixoto2014HierarchicalChallenge.regular_minimizer_theta, ``Peixoto2014HierarchicalChallenge.Move.reachable_nonincreasing]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the paper's library, its Solution included (the root
`Peixoto2014Hierarchical`), or of a library that this repository requires beyond Mathlib. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Peixoto2014Hierarchical).isPrefixOf m || (`Peixoto2012).isPrefixOf m ||
    (`Karrer2011).isPrefixOf m || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m || (`NetSciSbm).isPrefixOf m ||
    (`MarkovChains).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
