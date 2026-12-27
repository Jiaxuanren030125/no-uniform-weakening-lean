import TDA.Paper
import TDA.General.DirectSum
import TDA.CI.Canonical
import TDA.CI.Visits
import TDA.CI.EndpointExample
import TDA.Examples

/-!
# No uniform weakening for constrained invertibility

Formalization of Jiaxuan Ren, Zenodo record 24545866, version v006.
The two source files distributed with that version carry the v005 suffix.

* `TDA.Paper.theorem_1`: Theorem 1, including exact counts and both growth bounds.
* `TDA.Paper.proposition_1`: the first-difference factorization over ℤ and over a field.
* `TDA.Paper.proposition_2`: the matrix, matching, and refinement criteria.
* `TDA.bjerkevik_6_10_false`: row formulation of the CI conjecture.
* `TDA.Paper.corollary_1`: the three distances for planar persistence modules.
* `TDA.General.indecomp_iff_unsplit`: no nontrivial direct sum or natural idempotent.
* `TDA.General.conjecture_6_1_false`: common refinement at a prescribed scale.
* `TDA.General.no_distance_bound`: the associated distance inequality fails.
* `TDA.joint_witness`: the same instance at every real scale in [1,c].

All results above are parametrized by an arbitrary field.
-/
