import TDA
import Lean.Util.CollectAxioms

/-!
Consumer-side check. Visit every declaration stored in every project module,
including private declarations and automatically generated helpers. The Python
driver compares the imported module list against the filesystem. No declarations
from this check are imported by the proof library.
-/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut modules := 0
  let mut all : NameSet := {}
  let mut distinct : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TDA).isPrefixOf mod then
      modules := modules + 1
      IO.println s!"MODULE {mod} {data.constNames.size}"
      for name in data.constNames do
        unless (env.find? name).isSome do
          throwError "Unresolved declaration {name}"
        count := count + 1
        distinct := distinct.insert name
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Disallowed axiom {dep} in {name}"
          all := all.insert dep
  unless count > 0 do
    throwError "No project declarations found"
  IO.println s!"AUDIT_OK {modules} modules {count} declarations"
  IO.println s!"DISTINCT {distinct.toArray.size}"
  for ax in all.toArray.qsort Name.lt do
    IO.println s!"USED {ax}"

-- Named results for readers who want a human-readable dependency summary.
#print axioms TDA.Paper.theorem_1
#print axioms TDA.Paper.corollary_1
#print axioms TDA.Paper.proposition_1
#print axioms TDA.Paper.proposition_2
#print axioms TDA.bjerkevik_6_10_false
#print axioms TDA.General.conjecture_6_1_false
#print axioms TDA.General.no_distance_bound
#print axioms TDA.joint_witness
#print axioms TDA.Planar.correspondence
#print axioms TDA.Planar.eligible_iff
#print axioms TDA.CI.rowSimple_iff
#print axioms TDA.CI.simple_iff
#print axioms TDA.Dyadic.integer_factor
#print axioms TDA.Dyadic.fenwick_factor
#print axioms TDA.Dyadic.fenwickHC_return
#print axioms TDA.Binary.closed_walk_lower_bound
#print axioms TDA.sq_inverse
#print axioms TDA.project_mutual
#print axioms TDA.lift_mutual_visits
#print axioms TDA.Rect.exact_neighbors
#print axioms TDA.exact_counts
#print axioms TDA.theorem1_growth
#print axioms TDA.arbitrarily_sparse_neighbors
#print axioms TDA.strict_defect
#print axioms TDA.inverse_counterexample
#print axioms TDA.counterexample
#print axioms TDA.no_uniform_weakening
#print axioms TDA.Examples.change_of_radius
#print axioms TDA.Examples.profile_nineteen
#print axioms TDA.EndpointExample.endpoint_example
#print axioms TDA.Examples.ratio_five
#print axioms TDA.planar_realization
#print axioms TDA.grade_iff_matrix
#print axioms TDA.common_iff_matched
#print axioms TDA.gradeCommon_iff_erosion
#print axioms TDA.persistence_counterexample
#print axioms TDA.counterexample_erosion
#print axioms TDA.General.barcode_recovery
#print axioms TDA.General.family_ranks
#print axioms TDA.General.matching_iff
#print axioms TDA.General.en_indicator
#print axioms TDA.General.common_iff_family
#print axioms TDA.General.corollary_1
#print axioms TDA.General.no_scale
#print axioms TDA.Dyadic.Canonical.first_entries
#print axioms TDA.Dyadic.Canonical.signed_entries
#print axioms TDA.Dyadic.Canonical.canonical_entries
#print axioms TDA.Dyadic.Canonical.step_arcs
#print axioms TDA.Dyadic.Canonical.char_two_diagonal
#print axioms TDA.Dyadic.Canonical.char_two_entries
#print axioms TDA.General.Split.iso_kernel
#print axioms TDA.General.split_iff_binarySum
#print axioms TDA.General.Split.pfd
#print axioms TDA.General.indecomp_iff_unsplit
#print axioms TDA.General.barcode_iff_unsplit
#print axioms TDA.General.ranks_eq_unsplit
