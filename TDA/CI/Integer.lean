import TDA.CI.DyadicEntries
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Integer coefficients in §2

The formulas defining the two matrices have integer coefficients.  The
rational instance of the dyadic block proof gives the integer identity by
injectivity.  Reducing this identity works over every field, with no
restriction on its characteristic.  The last part checks column 30 on the
cycle of length 32, including both occurrences of the update root.
-/

namespace TDA.Dyadic

open Matrix

universe u

noncomputable section

/-- Integral columns of the update matrix. -/
def integerC (k : ℕ) : Matrix (Site k) (Aux k) ℤ :=
  Matrix.of fun i a =>
    (if i = a.val then 1 else 0) - (if i = update a then 1 else 0)

/-- Integral rows of the query matrix. -/
def integerH (k : ℕ) : Matrix (Aux k) (Site k) ℤ :=
  Matrix.of fun a j =>
    (if j = a.val then 1 else 0) - (if j = query a then 1 else 0)

/-- The cyclic shift on the free abelian group on the sites. -/
def integerShift (k : ℕ) : Matrix (Site k) (Site k) ℤ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

variable (𝕜 : Type u) [Field 𝕜]

private lemma cast_difference (p q : Prop) [Decidable p] [Decidable q] :
    Int.castRingHom 𝕜 ((if p then 1 else 0) - (if q then 1 else 0)) =
      (if p then 1 else 0) - (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Mapping each integer update coefficient to the field gives `fenwickC`. -/
theorem cast_integerC (k : ℕ) :
    (integerC k).map (Int.castRingHom 𝕜) = fenwickC 𝕜 k := by
  ext i a
  exact cast_difference 𝕜 (i = a.val) (i = update a)

/-- Mapping each integer query coefficient to the field gives `fenwickH`. -/
theorem cast_integerH (k : ℕ) :
    (integerH k).map (Int.castRingHom 𝕜) = fenwickH 𝕜 k := by
  ext a j
  exact cast_difference 𝕜 (j = a.val) (j = query a)

/-- The coefficient map sends the integral cyclic difference to `I − J` over the field. -/
theorem cast_integerDifference (k : ℕ) :
    (1 - integerShift k).map (Int.castRingHom 𝕜) = 1 - shift 𝕜 k := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]
  exact cast_difference 𝕜 (i = j) (i = j + 1)

/-- Mapping the integral product to the field gives the product of the two Fenwick matrices. -/
theorem cast_integerProduct (k : ℕ) :
    (integerC k * integerH k).map (Int.castRingHom 𝕜) =
      fenwickC 𝕜 k * fenwickH 𝕜 k := by
  rw [Matrix.map_mul, cast_integerC, cast_integerH]

/-- The integral form of CH = I − J, before reduction modulo any characteristic. -/
theorem integer_factor (k : ℕ) : integerC k * integerH k = 1 - integerShift k := by
  apply Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  exact (cast_integerProduct ℚ k).trans ((fenwick_factor ℚ k).trans
    (cast_integerDifference ℚ k).symm)

/-- The manuscript's change-of-coefficients step. -/
theorem fenwick_factor_from_integers (k : ℕ) :
    fenwickC 𝕜 k * fenwickH 𝕜 k = 1 - shift 𝕜 k := by
  rw [← cast_integerProduct, ← cast_integerDifference, integer_factor]

/-- The update column is the basis vector at the label minus the one at its update. -/
theorem integerC_column {k : ℕ} (a : Aux k) :
    integerC k *ᵥ Pi.single a 1 = Pi.single a.val 1 - Pi.single (update a) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [integerC, Pi.single_apply]

/-- Every query subtracts a positive integer at most the current label, so
there is no wrap around in this subtraction. -/
theorem query_val_lt {k : ℕ} (a : Aux k) : (query a).val < a.val.val := by
  have hb : (lowBit a).val = 2 ^ padicValNat 2 a.val.val := by
    simpa [lowBit] using ZMod.val_natCast_of_lt (lowBit_bound a)
  have hpos := ZMod.val_pos.mpr a.property
  have hle : (lowBit a).val ≤ a.val.val := by
    rw [hb]
    exact Nat.le_of_dvd hpos pow_padicValNat_dvd
  rw [query, ZMod.val_sub hle]
  exact Nat.sub_lt hpos (ZMod.val_pos.mpr (lowBit_ne_zero a))

/-- Auxiliary labels in the worked example c = 3, k = 5, b = 32. -/
def label30 : Aux 5 := ⟨30, by decide⟩
/-- The final auxiliary label on the cycle of length 32 in the worked example. -/
def label31 : Aux 5 := ⟨31, by decide⟩

/-- Label 30 has low bit two, query endpoint 28, and update endpoint zero. -/
theorem endpoints30 :
    lowBit label30 = 2 ∧ query label30 = 28 ∧ update label30 = 0 := by
  have hp : padicValNat 2 30 = 1 := by
    rw [padicValNat, Nat.maxPowDvdDiv_of_pow_mul_eq (k := 1) (l := 15)
      (by decide) (by decide) (by decide)]
  have h : lowBit label30 = 2 := by
    rw [lowBit, show label30.val.val = 30 by decide, hp, pow_one]
  rw [query, update, h]
  decide

/-- Label 31 has low bit one, query endpoint 30, and update endpoint zero. -/
theorem endpoints31 :
    lowBit label31 = 1 ∧ query label31 = 30 ∧ update label31 = 0 := by
  have hp : padicValNat 2 31 = 0 := by
    rw [padicValNat, Nat.maxPowDvdDiv_of_not_dvd (by decide : ¬ 2 ∣ 31)]
  have h : lowBit label31 = 1 := by
    rw [lowBit, show label31.val.val = 31 by decide, hp, pow_zero]
  rw [query, update, h]
  decide

/-- Before reduction modulo 32, the two updates both end at the integer 32. -/
theorem integer_updates_32 :
    label30.val.val + (lowBit label30).val = 32 ∧
    label31.val.val + (lowBit label31).val = 32 := by
  rw [endpoints30.1, endpoints31.1]
  decide

/-- On the cycle of length 32, only label 31 has query endpoint 30. -/
lemma query_eq_30 (a : Aux 5) : query a = 30 ↔ a = label31 := by
  constructor
  · intro h
    have hlt := query_val_lt a
    rw [h, show (30 : Site 5).val = 30 by decide] at hlt
    have hbound : a.val.val < 32 := a.val.val_lt
    apply Subtype.ext
    apply ZMod.val_injective
    rw [show label31.val.val = 31 by decide]
    omega
  · rintro rfl
    exact endpoints31.2.1

/-- Every entry of H e₃₀ is determined, including all zero entries. -/
theorem integerH_column30 :
    integerH 5 *ᵥ Pi.single 30 1 = Pi.single label30 1 - Pi.single label31 1 := by
  rw [Matrix.mulVec_single_one]
  funext a
  have h30 : (30 : Site 5) = a.val ↔ a = label30 := by
    rw [← Subtype.val_inj, eq_comm]
    rfl
  have h31 : (30 : Site 5) = query a ↔ a = label31 := (eq_comm).trans (query_eq_30 a)
  simp [integerH, Pi.single_apply, h30, h31]

/-- The two copies of e₀ cancel after applying C. -/
theorem integerCH_column30 :
    (integerC 5 * integerH 5) *ᵥ Pi.single 30 1 = Pi.single 30 1 - Pi.single 31 1 := by
  rw [← Matrix.mulVec_mulVec, integerH_column30, Matrix.mulVec_sub, integerC_column,
    integerC_column, endpoints30.2.2, endpoints31.2.2, sub_sub_sub_cancel_right]
  rfl

end

end TDA.Dyadic
