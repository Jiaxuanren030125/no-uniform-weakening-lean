import TDA.CI.Count

/-!
# Why both paths must use the same left endpoint

The example after the proof in Section 4 has radius 1 and two binary coordinates.
We use the literal Fenwick seed and the full square support. Allowing unrelated
outward and return witnesses adds precisely the twelve copies of the W labels.
-/

namespace TDA.EndpointExample

noncomputable section

universe u

/-- A relaxed test. The two existential quantifiers may pick different elements of S. -/
def splitNeighbors {X Y : Type} (R : X ⊕ Y → X ⊕ Y → Prop) (c : ℕ) (S : Set X) : Set Y :=
  {v | (∃ x ∈ S, Reach R c (.inl x) (.inr v)) ∧ (∃ y ∈ S, Reach R c (.inr v) (.inl y))}

/-- Binary words of length two, indexing both the initial block and the W labels. -/
abbrev X := Word 1 2
/-- Words of length two over the unique nonzero residue modulo two. -/
abbrev T := Fin 2 → Dyadic.Aux 1
/-- The common index type for the rows and columns of the completed matrices. -/
abbrev V := Rect.Full 0 2 T

/-- The four height-zero words. -/
def initial : Set V := Set.range (Rect.start (l := 0) (h := 2) (T := T))

/-- In the only ordinary layer, retain the physical copy index of each W word. -/
def copyW (a : Fin 3 × X) : V := .inr (0, a.1, .inl a.2)

private theorem copyW_injective : Function.Injective copyW := by
  rintro ⟨ρ, w⟩ ⟨σ, v⟩ he
  simpa [copyW] using he

private theorem card_X : Fintype.card X = 4 := by
  unfold X Word
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  decide

private theorem card_T : Fintype.card T = 1 := by
  unfold T
  rw [Fintype.card_fun, Dyadic.aux_card, Fintype.card_fin]
  decide

/-- Each side has four word vertices and three copies of five ordinary labels. -/
theorem order_nineteen : Fintype.card V = 19 := by
  unfold V Rect.Full Layer
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, card_X, card_T]

/-- All four binary words occur as distinct vertices at height zero. -/
theorem initial_count : initial.ncard = 4 := by
  have hinj : Function.Injective (Rect.start (l := 0) (h := 2) (T := T)) := Sum.inl_injective
  rw [initial, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_X]

/-- Each of the four W labels occurs in three distinct copies. -/
theorem copy_count : (Set.range copyW).ncard = 12 := by
  rw [Set.ncard_range_of_injective copyW_injective, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, card_X]

variable (𝕜 : Type u) [Field 𝕜]

/-- Two tensor factors, one bit per coordinate. -/
def system : Rect 𝕜 (4 * 0 + 1) 2 T :=
  (Dyadic.fenwickSeed 𝕜 1).tensor (by decide) 2

/-- Both orientations use the entire square matrices, including the terminal block. -/
def graph : V ⊕ V → V ⊕ V → Prop := support (system 𝕜).A (system 𝕜).B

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

private theorem binary_move (x y : X) :
    ((∀ d, y d = x d ∨ y d = x d + 1) ∧ ∃ d, y d = x d + 1) ↔ y ≠ x := by
  have step : ∀ a b : Site 1, b = a ∨ b = a + 1 := by decide
  have changed : ∀ a : Site 1, a ≠ a + 1 := by decide
  constructor
  · rintro ⟨_, d, hd⟩ rfl
    exact changed _ hd
  · intro h
    obtain ⟨d, hd⟩ := Function.ne_iff.mp h
    exact ⟨fun i => step _ _, d, (step _ _).resolve_left hd⟩

/-- Every copy of W_w admits exactly one incoming initial word w. Its available
return words are all three of the other binary words. -/
theorem through_copy (ρ : Fin 3) (w x y : X) :
    (Reach (graph 𝕜) 1 (.inl (Rect.start x)) (.inr (copyW (ρ, w))) ∧
     Reach (graph 𝕜) 1 (.inr (copyW (ρ, w))) (.inl (Rect.start y))) ↔
    w = x ∧ y ≠ x := by
  rw [reach_one (by simp), reach_one (by simp)]
  change ((system 𝕜).F (.inl w) x ≠ 0 ∧ sign 𝕜 ρ * (system 𝕜).G y (.inl w) ≠ 0) ↔ _
  have hs : sign 𝕜 ρ ≠ 0 := by unfold sign; split <;> simp
  rw [mul_ne_zero_iff, and_iff_right hs, system, Seed.tensor_W_iff, binary_move]

/-- Starting at w, each copy of W_w permits a return to exactly three words. -/
theorem return_count (ρ : Fin 3) (w : X) :
    {y : X | Reach (graph 𝕜) 1 (.inl (Rect.start w)) (.inr (copyW (ρ, w))) ∧
      Reach (graph 𝕜) 1 (.inr (copyW (ρ, w))) (.inl (Rect.start y))}.ncard = 3 := by
  have he : {y : X | Reach (graph 𝕜) 1 (.inl (Rect.start w)) (.inr (copyW (ρ, w))) ∧
      Reach (graph 𝕜) 1 (.inr (copyW (ρ, w))) (.inl (Rect.start y))} = ({w} : Set X)ᶜ := by
    ext y
    simp [through_copy]
  rw [he, Set.ncard_compl, Nat.card_eq_fintype_card, card_X, Set.ncard_singleton]

/-- The actual neighborhood consists of just the physical T copies. -/
theorem true_eq :
    neighbors (graph 𝕜) 1 initial = Set.range (Rect.target (l := 0) (h := 2) (T := T)) :=
  (system 𝕜).exact_neighbors

/-- Requiring a common left endpoint leaves exactly three right neighbors. -/
theorem true_count : (neighbors (graph 𝕜) 1 initial).ncard = 3 := by
  rw [true_eq, Set.ncard_range_of_injective Rect.target_injective,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, card_T]

private theorem separate :
    Disjoint (Set.range copyW) (neighbors (graph 𝕜) 1 initial) := by
  rw [true_eq]
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨ρ, w⟩, rfl⟩ ⟨⟨j, σ, a⟩, e⟩
  cases e

/-- No terminal vertex is included. The only new vertices are the W copies. -/
theorem split_eq :
    splitNeighbors (graph 𝕜) 1 initial = Set.range copyW ∪ neighbors (graph 𝕜) 1 initial := by
  ext v
  constructor
  · rintro ⟨⟨_, ⟨x, rfl⟩, p⟩, _⟩
    cases v with
    | inl z =>
      rw [reach_one (by simp)] at p
      exact (p rfl).elim
    | inr v =>
      obtain ⟨j, ρ, w | a⟩ := v
      · have hj : j = 0 := by apply Fin.ext; simp
        subst j
        exact Or.inl ⟨(ρ, w), rfl⟩
      · right
        rw [true_eq]
        exact ⟨(j, ρ, a), rfl⟩
  · rintro (⟨⟨ρ, w⟩, rfl⟩ | ⟨x, hx, p, q⟩)
    · obtain ⟨y, p, q⟩ := Set.nonempty_of_ncard_ne_zero
        ((return_count 𝕜 ρ w).trans_ne (by decide : 3 ≠ 0))
      exact ⟨⟨_, ⟨w, rfl⟩, p⟩, ⟨_, ⟨y, rfl⟩, q⟩⟩
    · exact ⟨⟨x, hx, p⟩, ⟨x, hx, q⟩⟩

/-- Set equality identifies all twelve spurious labels before counting them. -/
theorem extra_eq :
    splitNeighbors (graph 𝕜) 1 initial \ neighbors (graph 𝕜) 1 initial = Set.range copyW := by
  rw [split_eq, Set.union_sdiff_right, sdiff_eq_self_iff_disjoint.mpr (separate 𝕜).symm]

/-- Independent left endpoints allow all fifteen ordinary right vertices. -/
theorem split_count : (splitNeighbors (graph 𝕜) 1 initial).ncard = 15 := by
  rw [split_eq, Set.ncard_union_eq (separate 𝕜), copy_count, true_count]

/-- Decide equality of square matrix indices from their layer, copy and word labels. -/
local instance : DecidableEq V := by
  letI : DecidableEq T := inferInstance
  letI : DecidableEq (Word (4 * 0 + 1) 2) := inferInstance
  unfold V Rect.Full Layer
  infer_instance

/-- The *same* inverse pair and starting set give 3 neighbors with a common
endpoint but 15 if the endpoint may change. The difference has size 12. -/
theorem endpoint_example :
    Fintype.card V = 19 ∧ (system 𝕜).A * (system 𝕜).B = 1 ∧
    (system 𝕜).B * (system 𝕜).A = 1 ∧ initial.ncard = 4 ∧
    (neighbors (graph 𝕜) 1 initial).ncard = 3 ∧
    (splitNeighbors (graph 𝕜) 1 initial).ncard = 15 ∧
    (splitNeighbors (graph 𝕜) 1 initial \ neighbors (graph 𝕜) 1 initial).ncard = 12 := by
  obtain ⟨hab, hba⟩ := (system 𝕜).full_inverse
  exact ⟨order_nineteen, hab, hba, initial_count, true_count 𝕜, split_count 𝕜,
    by rw [extra_eq, copy_count]⟩

end

end TDA.EndpointExample
