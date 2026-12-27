import TDA.CI.Returns

/-!
# Visits to left vertices outside the initial block

The minimality statement following the return paths in Section 4. Traces retain
the intermediate vertices, so repetitions count with multiplicity. The bounds
are for all walks, with no length restriction and no restrictions on revisits.
-/

namespace TDA

universe u

/-- A proof-relevant walk, indexed by its number of arcs and its endpoints. -/
inductive Trace {α : Type u} (R : α → α → Prop) : ℕ → α → α → Type u
  | nil (x : α) : Trace R 0 x x
  | cons {x y z : α} {n : ℕ} (edge : R x y) (tail : Trace R n y z) : Trace R (n + 1) x z

section
variable {α : Type u} {R : α → α → Prop} {n : ℕ} {x y : α}

/-- Forget a trace's intermediate vertices while retaining its length and endpoints. -/
theorem Trace.steps (p : Trace R n x y) : Steps R n x y := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih

/-- Every directed walk admits a trace of the same length with the same endpoints. -/
theorem Steps.nonempty_trace (p : Steps R n x y) : Nonempty (Trace R n x y) := by
  induction p with
  | nil => exact ⟨.nil _⟩
  | cons h _ ih =>
    obtain ⟨t⟩ := ih
    exact ⟨.cons h t⟩

/-- A walk of length `n` from `x` to `y` exists exactly when its trace type is inhabited. -/
theorem steps_iff_nonempty_trace : Steps R n x y ↔ Nonempty (Trace R n x y) :=
  ⟨Steps.nonempty_trace, fun ⟨p⟩ => p.steps⟩

end

namespace Visits

/-- Vertices of the completed graph, with the outer sum distinguishing left from right. -/
abbrev Vertex (l : ℕ) (X V : Type) := Layer l X V ⊕ Layer l X V

variable {X V : Type} {l n : ℕ}

/-- Exactly the vertices of the left blocks u₁,...,u_(l+1) contribute one. -/
def outside : Vertex l X V → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- Count all occurrences, including both endpoints if applicable. -/
def count {R : Vertex l X V → Vertex l X V → Prop} :
    {n : ℕ} → {a b : Vertex l X V} → Trace R n a b → ℕ
  | _, a, _, .nil _ => outside a
  | _, a, _, .cons _ p => outside a + count p

private def base : Vertex l X V → ℕ
  | .inl (.inl _) => 1
  | _ => 0

/-- Give u_(i+1) and r_i the same level. Every rise then leaves an
outside left vertex, and every descent enters one. -/
private def level : Vertex l X V → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (i, _)) => i.val
  | .inr (.inr (j, _)) => j.val
  | .inr (.inl _) => l + 1

variable {𝕜 : Type u} [Field 𝕜] [Fintype X] [DecidableEq V]
  {F : Matrix V X 𝕜} {G : Matrix X V 𝕜} {a b : Vertex l X V}

private theorem edge_bounds (e : support (sqA l F G) (sqB l F G) a b) :
    level b ≤ level a + outside a ∧ level a ≤ level b + outside b ∧
    outside a + base a + outside b + base b = 1 := by
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim e
  · rcases a with x|⟨i, v⟩ <;> rcases b with z|⟨j, w⟩ <;>
      simp only [support, sqA, Matrix.of_apply, level, outside, base] at e ⊢
    · exact False.elim (e rfl)
    all_goals
      split_ifs at e <;> first | exact False.elim (e rfl) | exact ⟨by omega, by omega, trivial⟩
  · rcases a with z|⟨j, w⟩ <;> rcases b with x|⟨i, v⟩ <;>
      simp only [support, sqB, Matrix.of_apply, level, outside, base] at e ⊢
    · exact False.elim (e rfl)
    all_goals
      split_ifs at e <;> first | exact False.elim (e rfl) | exact ⟨by omega, by omega, trivial⟩
  · exact False.elim e

/-- The level bounds telescope. The two upper bounds charge the initial
or final base vertex separately from the counted visits. -/
private theorem bounds (p : Trace (support (sqA l F G) (sqB l F G)) n a b) :
    level b + outside b ≤ level a + count p ∧
    level a + outside a ≤ level b + count p ∧
    2 * (count p + base a) ≤ n + outside a + base a + outside b + base b ∧
    2 * (count p + base b) ≤ n + outside a + base a + outside b + base b := by
  induction p with
  | nil => simp only [count]; omega
  | cons e _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := edge_bounds e
    simp only [count]
    omega

/-- Every outward walk to r_j visits at least j outside left vertices.
The second inequality also makes 2j+1 a lower bound on its length. -/
theorem outbound {x : X} {j : Fin (l + 1)} {v : V}
    (p : Trace (support (sqA l F G) (sqB l F G)) n (.inl (.inl x)) (.inr (.inr (j, v)))) :
    j.val ≤ count p ∧ 2 * count p + 1 ≤ n := by
  have h := bounds p
  simp only [level, outside, base] at h
  omega

/-- Every return from r_j to the initial block has the same lower bounds. -/
theorem inbound {x : X} {j : Fin (l + 1)} {v : V}
    (p : Trace (support (sqA l F G) (sqB l F G)) n (.inr (.inr (j, v))) (.inl (.inl x))) :
    j.val ≤ count p ∧ 2 * count p + 1 ≤ n := by
  have h := bounds p
  simp only [level, outside, base] at h
  omega

end Visits

/-- The Section 4 construction simultaneously attains the minimum number of
outside visits and the minimum length, in both directions at the same x. -/
theorem lift_mutual_visits {𝕜 : Type u} [Field 𝕜] {X V : Type} [Fintype X] [DecidableEq V]
    (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (x : X) (v : V)
    (directF : F v x ≠ 0) (directG : G x v ≠ 0)
    (cross : 0 < l → ∃ v', (F * G) v v' ≠ 0 ∧ (F * G) v' v ≠ 0)
    (j : Fin (l + 1)) (ρ : Fin 3) :
    (∃ p : Trace (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
        (2 * j.val + 1) (.inl (.inl x)) (.inr (.inr (j, ρ, v))), Visits.count p = j.val) ∧
    (∃ q : Trace (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
        (2 * j.val + 1) (.inr (.inr (j, ρ, v))) (.inl (.inl x)), Visits.count q = j.val) := by
  obtain ⟨p, q⟩ := lift_mutual_steps l F G x v directF directG cross j ρ
  obtain ⟨r⟩ := p.nonempty_trace
  obtain ⟨s⟩ := q.nonempty_trace
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · have h := Visits.outbound r
    omega
  · have h := Visits.inbound s
    omega

end TDA

