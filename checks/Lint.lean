import TDA
import Mathlib.Tactic.Linter.Lint

/-!
Run all default Batteries and mathlib environment linters plus theorem documentation on the full TDA
package. Verbose output records the declaration count and each individual
result. The accompanying verifier also checks that the tests did run.
-/
#lint+ docBlameThm in TDA
