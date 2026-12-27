import TDA.CI.DyadicEntries
import TDA.CI.Count
import Mathlib.Algebra.CharP.Two

/-!
# The explicit choice of return labels in Section 4

An exponent of the form `k + 2` gives a cycle of length at least four.
This is the regime in which the paper needs a step beyond the first layer.
The two endpoint coefficients below also cover a cycle of length two.
All entries refer to the full triplicated product, with the column as source.
-/

namespace TDA.Dyadic.Canonical

noncomputable section

universe u

variable {k h : ℕ}

/-- A local label in the triplicated system, including both the W and T blocks. -/
abbrev Label (e h : ℕ) := Fin 3 × (Word e h ⊕ (Fin h → Aux e))

/-- The physical copy of the auxiliary word `a` used at each right layer. -/
def label (ρ : Fin 3) (a : Fin h → Aux k) : Label k h := (ρ, .inr a)

/-- The next copy in cyclic order, including the wrap from two to zero. -/
def nextCopy (ρ : Fin 3) : Fin 3 := ⟨(ρ.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Changing the copy always changes the local label. -/
theorem nextCopy_ne : ∀ ρ : Fin 3, nextCopy ρ ≠ ρ := by decide

/-- Replace each midpoint letter by the quarter-cycle letter, independently. -/
def partnerWord (a : Fin h → Aux (k+2)) : Fin h → Aux (k+2) := fun d => partner (a d)

variable (𝕜 : Type u) [Field 𝕜]

/-- The concrete rectangular matrices for a cycle of length `2 ^ (k + 1)`. -/
def system (k h : ℕ) : Rect 𝕜 (k+1) h (Fin h → Aux (k+1)) :=
  (fenwickSeed 𝕜 (k+1)).tensor (Nat.succ_pos k) h

private theorem sign_ne_zero (ρ : Fin 3) : sign 𝕜 ρ ≠ 0 := by
  unfold sign
  split <;> simp

/-- At the initial layer take the literal word of sites underlying `a`.
The two coefficients are one and the sign of the source copy. -/
theorem first_entries (l : ℕ) (ρ : Fin 3) (a : Fin h → Aux (k+1)) :
    let s := system 𝕜 k h
    let x : Word (k+1) h := fun d => (a d).val
    let v := label ρ a
    sqA l (tripleF s.F) (tripleG s.G) (.inr (0, v)) (.inl x) = 1 ∧
    sqB l (tripleF s.F) (tripleG s.G) (.inl x) (.inr (0, v)) = sign 𝕜 ρ := by
  simp [sqA, sqB, tripleF, tripleG, label, system, Seed.tensor, Seed.tensorPower,
    fenwickSeed, fenwickH_self, fenwickC_self]

/-- The projection on the full space of three copies, at exponent `k + 2`. -/
def P (k h : ℕ) : Matrix (Label (k+2) h) (Label (k+2) h) 𝕜 :=
  tripleF (system 𝕜 (k+1) h).F * tripleG (system 𝕜 (k+1) h).G

/-- The complementary projection used on the links between adjacent layers. -/
def D (k h : ℕ) : Matrix (Label (k+2) h) (Label (k+2) h) 𝕜 :=
  1 - P 𝕜 k h

/-- A T-to-T entry acquires precisely the source copy's sign under triplication. -/
theorem P_TT (ρ σ : Fin 3) (a b : Fin h → Aux (k+2)) :
    P 𝕜 k h (label ρ a) (label σ b) =
      sign 𝕜 σ * ∏ d, (fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)) (a d) (b d) := by
  let s := system 𝕜 (k+1) h
  calc
    _ = sign 𝕜 σ * (s.F * s.G) (.inr a) (.inr b) := by
      rw [P, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact mul_left_comm (s.F (.inr a) x) (sign 𝕜 σ) (s.G x (.inr b))
    _ = _ := congrArg (sign 𝕜 σ * ·)
      ((fenwickSeed 𝕜 (k+2)).tensor_TT (Nat.succ_pos _) a b)

/-- Exact signed entries of the projection at the two labels chosen in Section 4. -/
theorem signed_entries (ρ : Fin 3) (a : Fin h → Aux (k+2)) :
    let v := label ρ a
    let w := label (nextCopy ρ) (partnerWord a)
    P 𝕜 k h w v = sign 𝕜 ρ ∧
    P 𝕜 k h v w = sign 𝕜 (nextCopy ρ) * ∏ d, if a d = midpoint k then -1 else 1 := by
  dsimp only
  rw [P_TT, P_TT]
  have h₁ (b : Aux (k+2)) :
      (fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)) (partner b) b = 1 :=
    (fenwickHC_return 𝕜 b).2
  have h₂ (b : Aux (k+2)) :
      (fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)) b (partner b) =
        if b = midpoint k then -1 else 1 := (fenwickHC_return 𝕜 b).1
  simp [partnerWord, h₁, h₂]

/-- The two projection entries are nonzero and the corresponding entries of D
are their negatives, even if the word has no midpoint and thus remains unchanged. -/
theorem canonical_entries (ρ : Fin 3) (a : Fin h → Aux (k+2)) :
    let v := label ρ a
    let w := label (nextCopy ρ) (partnerWord a)
    P 𝕜 k h w v ≠ 0 ∧ P 𝕜 k h v w ≠ 0 ∧
    D 𝕜 k h w v = -P 𝕜 k h w v ∧ D 𝕜 k h v w = -P 𝕜 k h v w := by
  dsimp only
  have hn : label (nextCopy ρ) (partnerWord a) ≠ label ρ a :=
    fun e => nextCopy_ne ρ (congrArg Prod.fst e)
  obtain ⟨h₁, h₂⟩ := signed_entries 𝕜 ρ a
  refine ⟨h₁.symm ▸ sign_ne_zero 𝕜 ρ, ?_, ?_, ?_⟩
  · rw [h₂]
    apply mul_ne_zero (sign_ne_zero 𝕜 _)
    apply Finset.prod_ne_zero_iff.mpr
    intro d _
    split <;> simp
  · rw [D, Matrix.sub_apply, Matrix.one_apply_ne hn, zero_sub]
  · rw [D, Matrix.sub_apply, Matrix.one_apply_ne hn.symm, zero_sub]

/-- The four directed edges for an ascent followed by its reverse. The zero-based
left index `i.castSucc` denotes block `u_(i+1)` between `r_i` and `r_(i+1)`. -/
theorem step_arcs {l : ℕ} (i : Fin l) (ρ : Fin 3) (a : Fin h → Aux (k+2)) :
    let s := system 𝕜 (k+1) h
    let R := support (sqA l (tripleF s.F) (tripleG s.G)) (sqB l (tripleF s.F) (tripleG s.G))
    let v := label ρ a
    let w := label (nextCopy ρ) (partnerWord a)
    R (.inr (.inr (i.castSucc, v))) (.inl (.inr (i.castSucc, w))) ∧
    R (.inl (.inr (i.castSucc, w))) (.inr (.inr (i.succ, v))) ∧
    R (.inr (.inr (i.succ, v))) (.inl (.inr (i.castSucc, w))) ∧
    R (.inl (.inr (i.castSucc, w))) (.inr (.inr (i.castSucc, v))) := by
  obtain ⟨hp, hq, hd, he⟩ := canonical_entries 𝕜 ρ a
  have hd' := hd.trans_ne (neg_ne_zero.mpr hp)
  have he' := he.trans_ne (neg_ne_zero.mpr hq)
  simpa [support, sqA, sqB, D, P] using And.intro hd' ⟨hq, hp, he'⟩

/-- In characteristic two, reusing a word containing a midpoint kills the
projection entry even across different copies. When the word has no midpoint,
the complementary projection instead vanishes on the physical diagonal. -/
theorem char_two_diagonal [CharP 𝕜 2] (ρ σ : Fin 3) (a : Fin h → Aux (k+2)) :
    P 𝕜 k h (label ρ a) (label σ a) = (if ∃ d, a d = midpoint k then 0 else 1) ∧
    D 𝕜 k h (label ρ a) (label ρ a) = (if ∃ d, a d = midpoint k then 1 else 0) := by
  have hP (τ : Fin 3) :
      P 𝕜 k h (label ρ a) (label τ a) = (if ∃ d, a d = midpoint k then 0 else 1) := by
    rw [P_TT]
    by_cases hm : ∃ d, a d = midpoint k
    · rw [if_pos hm]
      obtain ⟨d, hd⟩ := hm
      have hz : (fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)) (a d) (a d) = 0 := by
        rw [hd, (fenwickHC_middle 𝕜 k).2.2.2, CharTwo.two_eq_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ d) hz, mul_zero]
    · have hn (d : Fin h) : a d ≠ midpoint k := fun e => hm ⟨d, e⟩
      have ho (d : Fin h) :
          (fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)) (a d) (a d) = 1 := by
        simpa only [partner, if_neg (hn d)] using (fenwickHC_return 𝕜 (a d)).2
      simp [ho, hm, sign, CharTwo.neg_eq]
  refine ⟨hP σ, ?_⟩
  rw [D, Matrix.sub_apply, Matrix.one_apply_eq, hP]
  split <;> simp

/-- The explicit label change avoids both cancellations. In characteristic two
each of the four traversed entries is exactly one. -/
theorem char_two_entries [CharP 𝕜 2] (ρ : Fin 3) (a : Fin h → Aux (k+2)) :
    let v := label ρ a
    let w := label (nextCopy ρ) (partnerWord a)
    P 𝕜 k h w v = 1 ∧ P 𝕜 k h v w = 1 ∧ D 𝕜 k h w v = 1 ∧ D 𝕜 k h v w = 1 := by
  obtain ⟨_, _, hd, he⟩ := canonical_entries 𝕜 ρ a
  obtain ⟨hp, hq⟩ := signed_entries 𝕜 ρ a
  simp [hd, he, hp, hq, sign, CharTwo.neg_eq]

end

end TDA.Dyadic.Canonical
