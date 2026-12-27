import TDA.Threshold
import TDA.CI.Growth
import TDA.CI.Integer

/-!
# Statements as printed

See the attached preprint, pp. 1–2 and 7. We spell out the entries of the
Hall profile here so the order of quantifiers is visible on import.
-/

namespace TDA.Paper
open Filter Asymptotics General Erosion
open scoped ENNReal
universe u

/-- Theorem 1, in a single statement. The asymptotics concern the explicit
sequence of matrix orders, with c fixed. -/
theorem theorem_1 (𝕜 : Type u) [Field 𝕜] (c : ℕ) (_hc : 0 < c) (hc : Odd c) :
    let L := (c + 1) / 2
    let b : ℕ := 2 ^ (2 * c - 1)
    let p := b - 1
    let n := fun h : ℕ => (1 + 3 * L) * b ^ h + 3 * L * p ^ h
    let β := Real.logb (b : ℝ) (p : ℝ)
    (∃ m : ℕ, 0 < m ∧ ∃ P : CI m, CI.Feasible 𝕜 P ∧ ¬ CI.Simple 𝕜 (P.weaken c)) ∧
    (∀ h : ℕ, 1 ≤ h →
      ∃ (A B : Matrix (Fin (n h)) (Fin (n h)) 𝕜) (S : Set (Fin (n h))),
        A * B = 1 ∧ B * A = 1 ∧ S.ncard = b ^ h ∧
          (neighbors (support A B) c S).ncard = 3 * L * p ^ h) ∧
    β < 1 ∧
    ((fun h : ℕ => (↑(b ^ h) : ℝ)) =Θ[atTop] (fun h => (n h : ℝ))) ∧
    ((fun h : ℕ => (↑(3 * L * p ^ h) : ℝ)) =Θ[atTop] (fun h => (n h : ℝ) ^ β)) := by
  obtain ⟨_, hβ, _, hs, hn, _⟩ := theorem1_growth c hc
  exact ⟨counterexample 𝕜 c hc, fun h _ => exact_counts 𝕜 c hc h, hβ, hs, hn⟩

/-- Corollary 1. The modules are finite sums of nonempty upset indicators.
The infima here range over arbitrary diagram interleavings, matchings
and common refinements. -/
theorem corollary_1 (𝕜 : Type u) [Field 𝕜] (K : ℝ) (hK : 1 ≤ K) :
    ∃ M N : Diagram.{u,u} 𝕜, PFD M ∧ PFD N ∧ FiniteUpsetSum M ∧ FiniteUpsetSum N ∧
      interleavingDist M N = 1 ∧ ENNReal.ofReal K < bottleneckDist M N ∧
      bottleneckDist M N = refinementDist M N ∧ refinementDist M N < ∞ := by
  obtain ⟨M,N,hm,hn,hu,hv,_,_,_,hi,hk,he,hf⟩ := General.corollary_1 𝕜 K hK
  exact ⟨M,N,hm,hn,hu,hv,hi,hk,he,hf⟩

/-! ## Statements introduced by the revised manuscript -/

/-- Proposition 1. The explicit cyclic query and update matrices factor the
first difference, including the one-site base case. -/
theorem proposition_1 (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    Dyadic.integerC k * Dyadic.integerH k = 1 - Dyadic.integerShift k ∧
    Dyadic.fenwickC 𝕜 k * Dyadic.fenwickH 𝕜 k = 1 - Dyadic.shift 𝕜 k :=
  ⟨Dyadic.integer_factor k, Dyadic.fenwick_factor_from_integers 𝕜 k⟩

open Erosion.Diagram

/-- Proposition 2. Interleavings of finite sums allow exactly the inverse
matrices with the stated support constraints. With separation within each
family, both tests for an arbitrary barcode reduce to the same permutation
criterion. The interleaving criterion itself does not use separation. -/
theorem proposition_2 (𝕜 : Type u) [Field 𝕜] {n : ℕ} (hn : 0 < n)
    (U V : Fin n → Upset) {t : ℝ} (ht : 0 ≤ t) :
    let M := family 𝕜 U
    let N := family 𝕜 V
    (Interleaving M N ht ↔
      ∃ A B : Matrix (Fin n) (Fin n) 𝕜, A * B = 1 ∧ B * A = 1 ∧
        (∀ i j, A j i ≠ 0 → Covers (U i) (V j) t) ∧
        (∀ j i, B i j ≠ 0 → Covers (V j) (U i) t)) ∧
    (Summand.Separated U → Summand.Separated V →
      IsGreatest (ranks M) 1 ∧ IsGreatest (ranks N) 1 ∧
      (Matching M N ht ↔ Matched U V t) ∧
      (HasCommon M N ht ↔ Matched U V t) ∧
      bottleneckDist M N = refinementDist M N) := by
  dsimp only
  refine ⟨(interleaving_family_iff 𝕜 U V ht).trans (grade_iff_matrix 𝕜 U V ht), ?_⟩
  intro hu hv
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨family_ranks 𝕜 hu, family_ranks 𝕜 hv, ?_, ?_, ?_⟩
  · exact (matching_iff 𝕜 hu hv ht).trans (gradeMatched_iff 𝕜 U V ht)
  · rw [common_iff_family 𝕜 hu hv ht, ← common_iff_grade, common_iff_matched _ _ _ ht]
  · rw [bottleneckDist_family 𝕜 hu hv, refinementDist_family 𝕜 hu hv,
      matching_refinement_equal]

end TDA.Paper
