import TDA.CI.Main

/-!
# Bjerkevik's row formulation (Definition 6.6)

We do not require a priori distinct pivot columns. The right inverse forces
distinctness, so the definition is equivalent to the permutation formulation.
-/
namespace TDA
universe u
variable {n : ℕ}

/-- A solution whose first matrix has a single one and otherwise zeros in each row. -/
def CI.RowSimple (𝕜 : Type u) [Field 𝕜] (P : CI n) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) 𝕜, P.Solves A B ∧
    ∀ i, ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0

/-- A right inverse forces distinct rows to have distinct pivot columns. -/
theorem CI.rowSimple_iff (𝕜 : Type u) [Field 𝕜] (P : CI n) :
    CI.RowSimple 𝕜 P ↔ CI.Simple 𝕜 P := by
  constructor
  · rintro ⟨A, B, hAB, hrow⟩
    choose f hf using hrow
    have entries (i j : Fin n) : A i j = if j = f i then 1 else 0 := by
      split
      next h => rw [h, (hf i).1]
      next h => exact (hf i).2 j h
    have dual (i k : Fin n) : B (f i) k = (1 : Matrix (Fin n) (Fin n) 𝕜) i k := by
      calc
        _ = (A * B) i k := by simp [Matrix.mul_apply, entries, ite_mul]
        _ = _ := by rw [hAB.1]
    have inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h : (1 : 𝕜) = 0 := by
        have eq := dual i j
        rw [hij, dual, Matrix.one_apply_eq, Matrix.one_apply_ne hne] at eq
        exact eq
      exact one_ne_zero h
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
    have he : A = permutation 𝕜 e.symm := by
      ext i j
      rw [entries]
      change (if j = e i then (1 : 𝕜) else 0) = if i = e.symm j then 1 else 0
      simp only [e.eq_symm_apply, eq_comm]
    exact ⟨e.symm, B, he ▸ hAB⟩
  · rintro ⟨e, B, h⟩
    refine ⟨permutation 𝕜 e, B, h, fun i => ⟨e.symm i, by simp [permutation], ?_⟩⟩
    intro k hk
    have hne : i ≠ e k := fun hi => hk (e.eq_symm_apply.mpr hi.symm)
    exact if_neg hne

/-- Literal row-based version, with no order restriction on the universal quantifier. -/
theorem bjerkevik_6_10_false (𝕜 : Type u) [Field 𝕜] :
    ¬ ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ ∀ (n : ℕ) (P : CI n),
      CI.Feasible 𝕜 P → CI.RowSimple 𝕜 (P.weaken c) := by
  rintro ⟨c, _, hc, h⟩
  obtain ⟨n, _, P, hp, hno⟩ := counterexample 𝕜 c hc
  exact hno ((CI.rowSimple_iff 𝕜 _).mp (h n P hp))

end TDA
