import TDA.General.Main
import TDA.CI.Rows
import Mathlib.Tactic.Linarith

/-!
# The last paragraph of §5

For the very same matrices and planar modules, a real scale t in [1,c] tests
the weakening at the greatest odd integer ≤ t. Different decompositions and
unmatched terms are allowed in the statements about the modules.
-/

namespace TDA
open Erosion.Diagram General
open scoped ENNReal
universe u

noncomputable section

/-- Greatest odd integer at most t, for t ≥ 1. -/
def oddRadius (t : ℝ) : ℕ := 2 * ⌊(t - 1) / 2⌋₊ + 1

/-- The rounded radius always has odd parity. -/
theorem oddRadius_odd (t : ℝ) : Odd (oddRadius t) :=
  ⟨⌊(t - 1) / 2⌋₊, rfl⟩

/-- From scale one onward the rounded radius fits within the real budget. -/
theorem oddRadius_le {t : ℝ} (ht : 1 ≤ t) : (oddRadius t : ℝ) ≤ t := by
  have h := Nat.floor_le (show 0 ≤ (t - 1) / 2 by linarith)
  unfold oddRadius
  push_cast
  linarith

/-- Every odd walk length at most t fits within the rounded radius. -/
theorem le_oddRadius {t : ℝ} {n : ℕ} (hn : Odd n) (h : (n : ℝ) ≤ t) :
    n ≤ oddRadius t := by
  obtain ⟨j, rfl⟩ := hn
  push_cast at h
  have hj : j ≤ ⌊(t - 1) / 2⌋₊ := Nat.le_floor (by linarith)
  unfold oddRadius
  omega

variable {𝕜 : Type u} [Field 𝕜] {I : Type}

private def side : I ⊕ I → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem alternating {A B : Matrix I I 𝕜} {x y : I ⊕ I} {n : ℕ}
    (p : Steps (support A B) n x y) : (side x + n) % 2 = side y := by
  induction p with
  | nil x => cases x <;> rfl
  | @cons x v y m edge _ ih =>
    cases x <;> cases v <;> simp only [support, side] at edge ih ⊢ <;> omega

/-- Every walk between opposite sides of a directed support graph has odd length. -/
theorem cross_length_odd {A B : Matrix I I 𝕜} {x y : I ⊕ I} {n : ℕ}
    (p : Steps (support A B) n x y)
    (h : (∃ i j, x = .inl i ∧ y = .inr j) ∨ (∃ i j, x = .inr i ∧ y = .inl j)) :
    Odd n := by
  have e := alternating p
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
    simp only [side] at e <;> exact ⟨n / 2, by omega⟩

namespace Planar
variable {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) (c : ℕ)
variable {t : ℝ}

/-- This tests a single pair, preserving the two physical endpoints. -/
theorem eligible_iff (ht : 1 ≤ t) (hc : t ≤ (c : ℝ)) (i j : Fin n) :
    (Covers (leftFamily A B c i) (rightFamily A B c j) t ∧
      Covers (rightFamily A B c j) (leftFamily A B c i) t) ↔
    Mutual (support A B) (oddRadius t) i j := by
  unfold leftFamily rightFamily Mutual
  rw [covers_iff_steps _ _ _ _ t hc, covers_iff_steps _ _ _ _ t hc]
  constructor
  · rintro ⟨⟨a, ha, p⟩, ⟨b, hb, q⟩⟩
    exact ⟨⟨a, le_oddRadius (cross_length_odd p (.inl ⟨i,j,rfl,rfl⟩)) ha, p⟩,
      ⟨b, le_oddRadius (cross_length_odd q (.inr ⟨j,i,rfl,rfl⟩)) hb, q⟩⟩
  · rintro ⟨⟨a, ha, p⟩, ⟨b, hb, q⟩⟩
    exact ⟨⟨a, (Nat.cast_le.mpr ha).trans (oddRadius_le ht), p⟩,
      ⟨b, (Nat.cast_le.mpr hb).trans (oddRadius_le ht), q⟩⟩

/-- Testing all matched pairs gives the simple-solution criterion at the rounded radius. -/
theorem matched_iff_simple (ht : 1 ≤ t) (hc : t ≤ (c : ℝ)) :
    Matched (leftFamily A B c) (rightFamily A B c) t ↔
    CI.Simple 𝕜 ((CI.ofMatrices A B).weaken (oddRadius t)) := by
  rw [CI.simple_iff, CI.ofMatrices_graph]
  exact exists_congr fun e => forall_congr' fun i => eligible_iff A B c ht hc i (e i)

/-- No invertibility is assumed for the comparison at a single scale. -/
theorem correspondence (ht : 1 ≤ t) (hc : t ≤ (c : ℝ)) :
    let M := family 𝕜 (leftFamily A B c)
    let N := family 𝕜 (rightFamily A B c)
    let P := (CI.ofMatrices A B).weaken (oddRadius t)
    (Matching M N (zero_le_one.trans ht) ↔ CI.RowSimple 𝕜 P) ∧
    (HasCommon M N (zero_le_one.trans ht) ↔ CI.RowSimple 𝕜 P) := by
  dsimp only
  have hu : Summand.Separated (leftFamily A B c) :=
    fun i j h => Sum.inl.inj ((covers_zero_iff _ _ _ _).mp h)
  have hv : Summand.Separated (rightFamily A B c) :=
    fun i j h => Sum.inr.inj ((covers_zero_iff _ _ _ _).mp h)
  have h0 := zero_le_one.trans ht
  rw [matching_iff 𝕜 hu hv h0, common_iff_family 𝕜 hu hv h0,
    gradeMatched_iff 𝕜 _ _ h0, ← common_iff_grade, common_iff_matched _ _ _ h0,
    matched_iff_simple A B c ht hc, CI.rowSimple_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Planar

/-- A joint instance for the last paragraph of the preprint. The obstruction
holds simultaneously at every real scale from 1 through the cutoff. -/
theorem joint_witness (𝕜 : Type u) [Field 𝕜] (K : ℝ) (hK : 1 ≤ K) :
    ∃ c : ℕ, Odd c ∧ K < (c : ℝ) ∧ ∃ n : ℕ, 0 < n ∧
      ∃ A B : Matrix (Fin n) (Fin n) 𝕜,
        let M := family 𝕜 (Planar.leftFamily A B c)
        let N := family 𝕜 (Planar.rightFamily A B c)
        A * B = 1 ∧ B * A = 1 ∧ CI.Feasible 𝕜 (CI.ofMatrices A B) ∧
        IsGreatest (ranks M) 1 ∧ interleavingDist M N = 1 ∧
        ENNReal.ofReal K < bottleneckDist M N ∧
        bottleneckDist M N = refinementDist M N ∧ refinementDist M N < ∞ ∧
        ∀ (t : ℝ) (ht : 1 ≤ t), t ≤ (c : ℝ) →
          ¬ CI.RowSimple 𝕜 ((CI.ofMatrices A B).weaken (oddRadius t)) ∧
          ¬ Matching M N (zero_le_one.trans ht) ∧ ¬ HasCommon M N (zero_le_one.trans ht) := by
  obtain ⟨c, hc, hkc⟩ := cutoff_above K
  obtain ⟨n, hn, A, B, S, hab, hba, hS⟩ := inverse_counterexample 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < c := by obtain ⟨l, rfl⟩ := hc; omega
  have h := Planar.gap_of_defect A B c hpos hab hba S hS
  refine ⟨c, hc, hkc, n, hn, A, B, hab, hba, ⟨A, B, hab, fun _ _ hx => hx, fun _ _ hx => hx⟩,
    family_ranks 𝕜 h.sepU, ?_⟩
  rw [interleavingDist_family, bottleneckDist_family 𝕜 h.sepU h.sepV,
    refinementDist_family 𝕜 h.sepU h.sepV]
  obtain ⟨hi, hk, he, hf⟩ := h.distances (zero_le_one.trans hK) hkc
  refine ⟨hi, hk, he, hf, ?_⟩
  intro t ht htc
  obtain ⟨hm, hr⟩ := Planar.correspondence A B c ht htc
  have no : ¬ CI.RowSimple 𝕜 ((CI.ofMatrices A B).weaken (oddRadius t)) := by
    rw [CI.rowSimple_iff, ← Planar.matched_iff_simple A B c ht htc]
    exact h.obstruction t htc
  exact ⟨no, no ∘ hm.mp, no ∘ hr.mp⟩

end
end TDA
