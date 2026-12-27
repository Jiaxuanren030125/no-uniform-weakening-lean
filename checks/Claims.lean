import TDA
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
Independent client of the public import. Check the quantifiers and use concrete
fields and radii without expanding the enormous matrices in memory.
-/

open TDA TDA.General TDA.Erosion
open scoped ENNReal

universe u

example (𝕜 : Type u) [Field 𝕜] :
    ¬ ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ ∀ (n : ℕ) (P : CI n),
      CI.Feasible 𝕜 P → CI.RowSimple 𝕜 (P.weaken c) :=
  bjerkevik_6_10_false 𝕜

example : ¬ UniformWeakening (ZMod 2) := no_uniform_weakening _
example : HallProfile ℚ 1 19 4 3 := Examples.profile_nineteen _
example : HallProfile (ZMod 2) 3 410 32 186 := exact_counts _ 3 ⟨1, rfl⟩ 1

example (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ (A B : Matrix (Fin n) (Fin n) 𝕜) (S : Set (Fin n)),
      A * B = 1 ∧ B * A = 1 ∧
      {j | ∃ i ∈ S, Reach (support A B) c (.inl i) (.inr j) ∧
        Reach (support A B) c (.inr j) (.inl i)}.ncard < S.ncard :=
  inverse_counterexample 𝕜 c hc

example (𝕜 : Type u) [Field 𝕜] (K : ℝ) (hK : 1 ≤ K) :
    ∃ M N : Diagram.{u,u} 𝕜, PFD M ∧ PFD N ∧ FiniteUpsetSum M ∧ FiniteUpsetSum N ∧
      IsGreatest (ranks M) 1 ∧ IsGreatest (ranks N) 1 ∧
      Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) ∧
      interleavingDist M N = 1 ∧ ENNReal.ofReal K < bottleneckDist M N ∧
      bottleneckDist M N = refinementDist M N ∧ refinementDist M N < ∞ :=
  General.corollary_1 𝕜 K hK

example (𝕜 : Type u) [Field 𝕜] :
    ¬ ∃ (a : ℝ) (ha : 0 ≤ a), ∀ M N : Diagram.{u,u} 𝕜, PFD M → PFD N →
      BddAbove (ranks M) → ∀ (ε : ℝ) (hε : 0 ≤ ε), Interleaving M N hε →
        HasCommon M N (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg (sSup (ranks M)))) hε) :=
  General.conjecture_6_1_false 𝕜

example : ¬ General.Conjecture61 ℚ := General.conjecture_6_1_false _

example : oddRadius 1 = 1 := by
  simp [oddRadius]

example : oddRadius (299 / 100) = 1 := by
  have e : ⌊((299 / 100 : ℝ) - 1) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  simp [oddRadius, e]

example : oddRadius 3 = 3 := by
  have e : ⌊((3 : ℝ) - 1) / 2⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  simp [oddRadius, e]

#check TDA.Paper.theorem_1
#check TDA.Paper.proposition_1
#check TDA.Paper.proposition_2
#check TDA.Paper.corollary_1
#check TDA.Dyadic.integerCH_column30
#check TDA.Dyadic.Canonical.step_arcs
#check TDA.Dyadic.Canonical.char_two_entries
#check TDA.General.conjecture_6_1_false
#check TDA.bjerkevik_6_10_false
#check TDA.joint_witness
#check TDA.EndpointExample.endpoint_example

#check TDA.General.split_iff_binarySum
#check TDA.General.Split.pfd
#check TDA.General.indecomp_iff_unsplit
#check TDA.General.barcode_iff_unsplit
#check TDA.General.ranks_eq_unsplit

example {𝕜 : Type u} [Field 𝕜] (M : Diagram.{u,u} 𝕜) :
    Indecomp M ↔ (∃ p, ∃ x : M.obj p, x ≠ 0) ∧
      ¬ ∃ X Y : Diagram.{u,u} 𝕜,
        (∃ p, ∃ x : X.obj p, x ≠ 0) ∧ (∃ q, ∃ y : Y.obj q, y ≠ 0) ∧
          Diagram.Iso M (binarySum X Y) :=
  General.indecomp_iff_unsplit
