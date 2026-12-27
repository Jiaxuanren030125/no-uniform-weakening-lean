import TDA.CI.Main
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Examples in Sections 1 and 4

The three-by-three pair is the example of Bjerkevik and Botnan quoted
in Section 1. Here Lean's indices 0, 1, 2 correspond to the paper's
labels 1, 2, 3. Section 4 uses the new tensor construction instead.
-/

namespace TDA.Examples

universe u

section ThreeByThree

variable (𝕜 : Type u) [Ring 𝕜]

/-- Forward matrix in the source-column convention. -/
def A₀ : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![1, 1, 1;
     1, 0, 1;
     1, 1, 0]

/-- Return matrix with the signs of the integer example. -/
def B₀ : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![-1,  1,  1;
      1, -1,  0;
      1,  0, -1]

/-- Both inverse identities hold over the integers and over every field. -/
theorem inverse_pair : A₀ 𝕜 * B₀ 𝕜 = 1 ∧ B₀ 𝕜 * A₀ 𝕜 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, A₀, B₀]

private theorem reach_one {α : Type*} {R : α → α → Prop} {x y : α} (h : x ≠ y) :
    Reach R 1 x y ↔ R x y := by
  refine ⟨?_, Reach.single⟩
  rintro ⟨n, hn, p⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · cases p
    exact (h rfl).elim
  · obtain rfl : n = 1 := by omega
    cases p with
    | cons e q => cases q; exact e

private theorem mutual_one (i j : Fin 3) :
    Mutual (support (A₀ 𝕜) (B₀ 𝕜)) 1 i j ↔ A₀ 𝕜 j i ≠ 0 ∧ B₀ 𝕜 i j ≠ 0 := by
  rw [Mutual, reach_one (by simp), reach_one (by simp)]
  rfl

variable [Nontrivial 𝕜]

/-- The second and third left labels have just one mutual right neighbor. -/
theorem singleton_neighborhood :
    neighbors (support (A₀ 𝕜) (B₀ 𝕜)) 1 {1, 2} = {0} := by
  ext j
  change (∃ i ∈ ({1, 2} : Set (Fin 3)), Mutual _ 1 i j) ↔ j = 0
  simp only [mutual_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl | rfl, hA, hB⟩ <;> fin_cases j <;> simp_all [A₀, B₀]
  · rintro rfl
    exact ⟨1, Or.inl rfl, one_ne_zero, one_ne_zero⟩

/-- In three steps the diagonal is possible. Each outward route can use
the first right and first left vertices. The return is a single arc. -/
theorem diagonal_three (i : Fin 3) : Mutual (support (A₀ 𝕜) (B₀ 𝕜)) 3 i i := by
  let R := support (A₀ 𝕜) (B₀ 𝕜)
  have ha : R (.inl i) (.inr 0) := by fin_cases i <;> simp [R, support, A₀]
  have hb : R (.inr 0) (.inl 0) := by simp [R, support, B₀]
  have hc : R (.inl 0) (.inr i) := by fin_cases i <;> simp [R, support, A₀]
  have hd : R (.inr i) (.inl i) := by fin_cases i <;> simp [R, support, B₀]
  refine ⟨?_, ⟨1, by decide, .single hd⟩⟩
  by_cases hi : i = 0
  · subst i
    exact ⟨1, by decide, .single ha⟩
  · exact ⟨3, le_rfl, .cons ha (.cons hb (.single hc))⟩

end ThreeByThree

variable (𝕜 : Type u) [Field 𝕜]

/-- A feasible order-three problem that changes status between radii 1 and 3. -/
theorem change_of_radius :
    let P := CI.ofMatrices (A₀ 𝕜) (B₀ 𝕜)
    CI.Feasible 𝕜 P ∧ ¬ CI.Simple 𝕜 (P.weaken 1) ∧ CI.Simple 𝕜 (P.weaken 3) := by
  dsimp only
  refine ⟨⟨A₀ 𝕜, B₀ 𝕜, (inverse_pair 𝕜).1, fun _ _ h => h, fun _ _ h => h⟩, ?_, ?_⟩
  · rw [CI.simple_iff, CI.ofMatrices_graph]
    rintro ⟨e, he⟩
    have hh := hall_necessary {1, 2} e he
    rw [singleton_neighborhood, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2),
      Set.ncard_singleton] at hh
    omega
  · rw [CI.simple_iff, CI.ofMatrices_graph]
    exact ⟨Equiv.refl _, diagonal_three 𝕜⟩

/-- At c = 1 and h = 2, the paper's family has order 19 and defect 4 − 3. -/
theorem profile_nineteen : HallProfile 𝕜 1 19 4 3 :=
  exact_counts 𝕜 1 ⟨0, rfl⟩ 2

/-- For radius 3, there are three blocks of length 31. -/
theorem witnessHeight_three : witnessHeight 3 = 93 := by decide

/-- For radius 5, there are four blocks of length 511. -/
theorem witnessHeight_five : witnessHeight 5 = 2044 := by decide

/-- The Section 4 example at radius 5, including all copies and layers. -/
theorem profile_five :
    HallProfile 𝕜 5 (orderAt 5 2044) (512 ^ 2044) (9 * 511 ^ 2044) := by
  have p := exact_counts 𝕜 5 ⟨2, rfl⟩ 2044
  rw [show alphabet 5 = 512 by rfl, show 3 * layers 5 = 9 by rfl,
    show 512 - 1 = 511 by rfl] at p
  exact p

/-- Clearing denominators in the 9/16 bound avoids real arithmetic.
The four-block estimate proves it without expanding either power. -/
theorem ratio_five : 16 * (9 * 511 ^ 2044) ≤ 9 * 512 ^ 2044 := by
  have h := amplified_gap (b := 512) (by decide) 4
  rw [show 2 ^ 4 = 16 by rfl, show 512 - 1 = 511 by rfl, show 4 * 511 = 2044 by rfl] at h
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 9 h

end TDA.Examples
