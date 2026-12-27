import TDA.General.Base
import Mathlib.LinearAlgebra.Prod

/-!
# Two descriptions of indecomposability

Section 5 of the revision uses a binary direct sum. The general barcode and
rank definitions use natural idempotents and retracts. Here we identify these
descriptions for every planar diagram, without any finiteness hypothesis.
-/
namespace TDA.General
open Erosion Erosion.Diagram
noncomputable section

universe u
variable {𝕜 : Type u} [Field 𝕜] {X Y M : Diagram.{u,u} 𝕜}

/-- A nonzero vector at some grade witnesses a nonzero diagram. -/
def NonzeroDiagram (X : Diagram.{u,u} 𝕜) : Prop :=
  ∃ p, ∃ x : X.obj p, x ≠ 0

/-- The binary direct sum, with componentwise structure maps. -/
def binarySum (X Y : Diagram.{u,u} 𝕜) : Diagram.{u,u} 𝕜 where
  obj p := X.obj p × Y.obj p
  map h := (X.map h).prodMap (Y.map h)
  map_id p := by rw [X.map_id, Y.map_id, LinearMap.prodMap_id]
  map_comp h k := by rw [LinearMap.prodMap_comp, X.map_comp, Y.map_comp]

/-- The textbook definition, before passing to idempotents. -/
def UnsplitDiagram (M : Diagram.{u,u} 𝕜) : Prop :=
  NonzeroDiagram M ∧ ¬ ∃ X Y : Diagram.{u,u} 𝕜,
    NonzeroDiagram X ∧ NonzeroDiagram Y ∧ Iso M (binarySum X Y)

/-- A stable family of subspaces with the restricted structure maps. -/
def subdiagram (X : Diagram.{u,u} 𝕜) (W : ∀ p, Submodule 𝕜 (X.obj p))
    (stable : ∀ ⦃p q⦄ (h : p ≤ q) (x : X.obj p), x ∈ W p → X.map h x ∈ W q) :
    Diagram.{u,u} 𝕜 where
  obj p := W p
  map h := (X.map h).restrict (stable h)
  map_id p := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (X.map_id p) x.val)
  map_comp h k :=
    LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (X.map_comp h k) x.val)

/-- The kernel subdiagram of a natural map. -/
def Map.kernel (f : Map M Y) : Diagram.{u,u} 𝕜 :=
  subdiagram M (fun p => LinearMap.ker (f.app p)) (by
    intro p q h x hx
    rw [LinearMap.mem_ker, f.comm, LinearMap.mem_ker.mp hx, map_zero])

/-- The image subdiagram of a natural map. -/
def Map.image (f : Map X M) : Diagram.{u,u} 𝕜 :=
  subdiagram M (fun p => LinearMap.range (f.app p)) (by
    rintro p q h _ ⟨x, rfl⟩
    exact ⟨X.map h x, f.comm h x⟩)

/-- The complement of a retracted summand is the kernel of its retraction. -/
theorem Split.iso_kernel (s : Split X M) : Iso M (binarySum X s.proj.kernel) := by
  let e (p : Plane) : M.obj p ≃ₗ[𝕜] X.obj p × LinearMap.ker (s.proj.app p) := {
    toFun x := (s.proj.app p x, ⟨x - s.inc.app p (s.proj.app p x), by
      rw [LinearMap.mem_ker, map_sub, s.leftInv, sub_self]⟩)
    invFun y := s.inc.app p y.1 + y.2.val
    left_inv x := by dsimp only; rw [add_comm, sub_add_cancel]
    right_inv := by
      rintro ⟨x, y⟩
      have hy : s.proj.app p y.val = 0 := y.property
      apply Prod.ext
      · change s.proj.app p (s.inc.app p x + y.val) = x
        rw [map_add, s.leftInv, hy, add_zero]
      · apply Subtype.ext
        change s.inc.app p x + y.val -
          s.inc.app p (s.proj.app p (s.inc.app p x + y.val)) = y.val
        rw [map_add (s.proj.app p), s.leftInv, hy, add_zero, add_sub_cancel_left]
    map_add' x y := by
      apply Prod.ext
      · exact map_add _ _ _
      · apply Subtype.ext
        change x + y - s.inc.app p (s.proj.app p (x + y)) =
          (x - s.inc.app p (s.proj.app p x)) + (y - s.inc.app p (s.proj.app p y))
        rw [map_add, map_add, add_sub_add_comm]
    map_smul' a x := by
      apply Prod.ext
      · exact map_smul _ _ _
      · apply Subtype.ext
        change a • x - s.inc.app p (s.proj.app p (a • x)) =
          a • (x - s.inc.app p (s.proj.app p x))
        rw [map_smul, map_smul, smul_sub] }
  refine ⟨e, ?_⟩
  intro p q h x
  apply Prod.ext
  · exact s.proj.comm h x
  · apply Subtype.ext
    change M.map h x - s.inc.app q (s.proj.app q (M.map h x)) =
      M.map h (x - s.inc.app p (s.proj.app p x))
    rw [map_sub, s.proj.comm, s.inc.comm]

private theorem retract_of_iso (h : Iso M (binarySum X Y)) :
    ∃ s : Split X M, NonzeroDiagram Y → NonzeroDiagram s.proj.kernel := by
  obtain ⟨e, he⟩ := h
  let i : Map X M := {
    app p := (e p).symm.toLinearMap.comp (LinearMap.inl 𝕜 (X.obj p) (Y.obj p))
    comm := by
      intro p q k x
      change (e q).symm (X.map k x, 0) = M.map k ((e p).symm (x, 0))
      apply (e q).injective
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
      exact Prod.ext rfl (map_zero (Y.map k)).symm }
  let r : Map M X := {
    app p := (LinearMap.fst 𝕜 (X.obj p) (Y.obj p)).comp (e p).toLinearMap
    comm := fun k x => congrArg Prod.fst (he k x) }
  have hi (p : Plane) (x : X.obj p) : r.app p (i.app p x) = x :=
    congrArg Prod.fst ((e p).apply_symm_apply (x, 0))
  refine ⟨⟨i, r, hi⟩, ?_⟩
  rintro ⟨p, y, hy⟩
  have hz : r.app p ((e p).symm (0, y)) = 0 :=
    congrArg Prod.fst ((e p).apply_symm_apply (0, y))
  refine ⟨p, ⟨(e p).symm (0, y), hz⟩, ?_⟩
  intro eq
  have hz' : (e p).symm (0, y) = 0 := congrArg Subtype.val eq
  apply hy
  exact congrArg Prod.snd (((e p).symm.map_eq_zero_iff).mp hz')

/-- Retractions describe precisely the direct summands, including zero. -/
theorem split_iff_binarySum : Nonempty (Split X M) ↔ ∃ Y, Iso M (binarySum X Y) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨_, s.iso_kernel⟩
  · rintro ⟨_, h⟩
    obtain ⟨s, _⟩ := retract_of_iso h
    exact ⟨s⟩

/-- Each summand of a pointwise finite-dimensional diagram is pointwise
finite-dimensional, since inclusion into each fiber is injective. -/
theorem Split.pfd (s : Split X M) (h : PFD M) : PFD X := by
  intro p
  haveI := h p
  exact FiniteDimensional.of_injective (s.inc.app p) (Function.LeftInverse.injective (s.leftInv p))

private def imageSplit (f : Map M M) (hf : ∀ p x, f.app p (f.app p x) = f.app p x) :
    Split f.image M where
  inc := {
    app p := (LinearMap.range (f.app p)).subtype
    comm := fun _ _ => rfl }
  proj := {
    app p := (f.app p).rangeRestrict
    comm := fun h x => Subtype.ext (f.comm h x) }
  leftInv := by
    rintro p ⟨_, y, rfl⟩
    exact Subtype.ext (hf p y)

/-- With no restriction on the structure maps, the idempotent criterion is
equivalent to having no binary decomposition with both summands nonzero. -/
theorem indecomp_iff_unsplit : Indecomp M ↔ UnsplitDiagram M := by
  constructor
  · rintro ⟨hm, hi⟩
    refine ⟨hm, ?_⟩
    rintro ⟨X, Y, ⟨p, x, hx⟩, hy, e⟩
    obtain ⟨s, hk⟩ := retract_of_iso e
    obtain ⟨q, z, hz⟩ := hk hy
    let f : Map M M := {
      app t := (s.inc.app t).comp (s.proj.app t)
      comm := by
        intro a b h y
        simp only [LinearMap.comp_apply, s.proj.comm, s.inc.comm] }
    have idem (t : Plane) (y : M.obj t) : f.app t (f.app t y) = f.app t y := by
      simp only [f, LinearMap.comp_apply, s.leftInv]
    rcases hi f idem with h | h
    · have he := h p (s.inc.app p x)
      change s.inc.app p (s.proj.app p (s.inc.app p x)) = 0 at he
      rw [s.leftInv] at he
      exact hx (by rw [← s.leftInv p x, he, map_zero])
    · have hkz : s.proj.app q z.val = 0 := z.property
      apply hz
      apply Subtype.ext
      change z.val = (0 : M.obj q)
      exact (h q z.val).symm.trans (by simp only [f, LinearMap.comp_apply, hkz, map_zero])
  · rintro ⟨hm, hu⟩
    refine ⟨hm, ?_⟩
    intro f hf
    by_cases h : ∀ p x, f.app p x = 0
    · exact Or.inl h
    right
    intro p x
    by_contra hn
    apply hu
    let s := imageSplit f hf
    refine ⟨f.image, s.proj.kernel, ?_, ?_, s.iso_kernel⟩
    · obtain ⟨q, hq⟩ := not_forall.mp h
      obtain ⟨y, hy⟩ := not_forall.mp hq
      exact ⟨q, (f.app q).rangeRestrict y, fun he => hy (congrArg Subtype.val he)⟩
    · have hker : s.proj.app p (x - f.app p x) = 0 := by
        apply Subtype.ext
        change f.app p (x - f.app p x) = 0
        rw [map_sub, hf, sub_self]
      exact ⟨p, ⟨x - f.app p x, hker⟩, fun he =>
        hn (sub_eq_zero.mp (congrArg Subtype.val he)).symm⟩

/-- The barcode definition uses exactly nonzero unsplit factors. -/
theorem barcode_iff_unsplit {J : Type} (A : J → Diagram.{u,u} 𝕜) :
    Barcode M A ↔ (∀ j, UnsplitDiagram (A j)) ∧ Iso M (sum A) := by
  simp only [Barcode, indecomp_iff_unsplit]

/-- Compute the set of fiber `finrank` values by asking for an explicit
complement. For the pointwise finite-dimensional diagrams in Conjecture 6.1,
`Split.pfd` ensures these are the actual dimensions of the summand fibers. -/
theorem ranks_eq_unsplit (M : Diagram.{u,u} 𝕜) :
    ranks M = {n | ∃ X : Diagram.{u,u} 𝕜, UnsplitDiagram X ∧
      (∃ Y, Iso M (binarySum X Y)) ∧ ∃ p, Module.finrank 𝕜 (X.obj p) = n} := by
  simp only [ranks, indecomp_iff_unsplit, split_iff_binarySum]

end
end TDA.General
