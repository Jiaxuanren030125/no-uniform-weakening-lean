import TDA.CI.DyadicFenwick

/-!
# Exact coefficients of the return paths

These lemmas check the diagonal entries of C, H and HC and the displayed 2×2
submatrix of HC from §4 in the original labeling.  The off-diagonal entries are
±1, so the indicated replacement also works over fields of characteristic two.
-/

namespace TDA.Dyadic

universe u

variable {k : ℕ}

/-- The largest power of two dividing the positive label is below the cycle length. -/
lemma lowBit_bound (a : Aux k) : 2 ^ padicValNat 2 a.val.val < 2 ^ k := by
  exact lt_of_le_of_lt (Nat.le_of_dvd (ZMod.val_pos.mpr a.property) pow_padicValNat_dvd)
    a.val.val_lt

/-- The low bit remains nonzero as a residue on the cycle. -/
lemma lowBit_ne_zero (a : Aux k) : lowBit a ≠ 0 := by
  have hv : (lowBit a).val = 2 ^ padicValNat 2 a.val.val := by
    simpa [lowBit] using ZMod.val_natCast_of_lt (lowBit_bound a)
  rw [← ZMod.val_pos, hv]
  exact Nat.pow_pos (by decide)

/-- A query moves away from its starting site. -/
lemma query_ne (a : Aux k) : query a ≠ a.val := by simp [query, lowBit_ne_zero]

/-- An update moves away from its starting site, even when it ends at the root. -/
lemma update_ne (a : Aux k) : update a ≠ a.val := by simp [update, lowBit_ne_zero]

/-- The query and update sites coincide only for the midpoint. -/
lemma query_eq_update_iff (a : Aux (k+1)) : query a = update a ↔ a.val.val = 2^k := by
  have eq : query a = update a ↔
      (2 : Site (k+1)) ^ (padicValNat 2 a.val.val + 1) = 0 := by
    rw [query, update, sub_eq_iff_eq_add, add_assoc, ← two_mul, lowBit, ← pow_succ']
    simp
  rw [eq]
  constructor
  · intro hz
    have hd : (2:ℕ)^(k+1) ∣ 2^(padicValNat 2 a.val.val + 1) :=
      (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hz)
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (Nat.le_of_dvd (Nat.pow_pos (by decide)) hd)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lowBit_bound a)
    have hv : padicValNat 2 a.val.val = k := by omega
    have hdv := pow_padicValNat_dvd (p := 2) (n := a.val.val)
    rw [hv] at hdv
    obtain ⟨t, ht⟩ := hdv
    have hsmall : t < 2 := by
      have h := a.val.val_lt
      rw [ht, pow_succ] at h
      exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide))).mp h
    have hne : t ≠ 0 := by
      intro h0
      have hp := ZMod.val_pos.mpr a.property
      rw [ht, h0, mul_zero] at hp
      exact Nat.lt_irrefl _ hp
    rw [ht, show t = 1 by omega, mul_one]
  · intro hz
    rw [hz, padicValNat_base_pow (by decide)]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^(k+1))

variable (𝕜 : Type u) [Field 𝕜]

/-- The coefficient of site `a` in its own update column is one. -/
theorem fenwickC_self (a : Aux k) : fenwickC 𝕜 k a.val a = 1 := by
  simp [fenwickC, (update_ne a).symm]

/-- The coefficient of site `a` in its own query row is one. -/
theorem fenwickH_self (a : Aux k) : fenwickH 𝕜 k a a.val = 1 := by
  simp [fenwickH, (query_ne a).symm]

/-- In column `b` of `C`, subtracting row `query a` from row `a` gives entry `(a, b)` of `HC`. -/
theorem fenwickHC_apply (a b : Aux k) :
    (fenwickH 𝕜 k * fenwickC 𝕜 k) a b =
      fenwickC 𝕜 k a.val b - fenwickC 𝕜 k (query a) b := by
  simp [Matrix.mul_apply, fenwickH, sub_mul, Finset.sum_sub_distrib]

/-- The diagonal of `HC` is one except at the midpoint, where it is two in the field. -/
theorem fenwickHC_diagonal (a : Aux (k+1)) :
    (fenwickH 𝕜 (k+1) * fenwickC 𝕜 (k+1)) a a = if a.val.val = 2^k then 2 else 1 := by
  rw [fenwickHC_apply, fenwickC_self]
  simp only [fenwickC, Matrix.of_apply, if_neg (query_ne a), query_eq_update_iff]
  split <;> simp [one_add_one_eq_two]

/-- An auxiliary label at a power of two. -/
def powerLabel (r : ℕ) (hr : r < k) : Aux k :=
  ⟨↑((2:ℕ)^r), by
    rw [← ZMod.val_pos, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) hr)]
    exact Nat.pow_pos (by decide)⟩

/-- The least nonnegative representative of the power label is exactly `2 ^ r`. -/
lemma powerLabel_val (r : ℕ) (hr : r < k) :
    (powerLabel r hr).val.val = 2^r :=
  ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) hr)

/-- The low bit of a power of two is the entire label. -/
lemma lowBit_powerLabel (r : ℕ) (hr : r < k) :
    lowBit (powerLabel r hr) = (powerLabel r hr).val := by
  rw [lowBit, powerLabel_val, padicValNat_base_pow (by decide)]
  simp [powerLabel]

/-- A query from a power of two goes directly to the root. -/
lemma query_powerLabel (r : ℕ) (hr : r < k) : query (powerLabel r hr) = 0 := by
  rw [query, lowBit_powerLabel, sub_self]

/-- Updating a power of two gives the next power, reduced modulo the cycle length. -/
lemma update_powerLabel (r : ℕ) (hr : r < k) :
    update (powerLabel r hr) = ↑((2:ℕ)^(r+1)) := by
  rw [update, lowBit_powerLabel, pow_succ, mul_two, Nat.cast_add]
  rfl

/-- The auxiliary label at one quarter of a cycle of length `2 ^ (k + 2)`. -/
abbrev quarter (k : ℕ) : Aux (k+2) := powerLabel k (by omega)
/-- The auxiliary label halfway around a cycle of length `2 ^ (k + 2)`. -/
abbrev midpoint (k : ℕ) : Aux (k+2) := powerLabel (k+1) (by omega)

/-- The quarter and midpoint labels represent distinct sites. -/
lemma quarter_ne_midpoint (k : ℕ) : (quarter k).val ≠ (midpoint k).val := by
  intro h
  have he := congrArg ZMod.val h
  rw [quarter, midpoint, powerLabel_val, powerLabel_val] at he
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self k)).ne he

/-- The update from the quarter lands at the midpoint. -/
lemma update_quarter (k : ℕ) : update (quarter k) = (midpoint k).val :=
  update_powerLabel k _

/-- The update from the midpoint wraps to the root. -/
lemma update_midpoint (k : ℕ) : update (midpoint k) = 0 := by
  rw [midpoint, update_powerLabel, ZMod.natCast_self]

/-- Section 4's submatrix with row and column order (b/4, b/2), b = 2^(k+2). -/
theorem fenwickHC_middle (k : ℕ) :
    let P := fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)
    P (quarter k) (quarter k) = 1 ∧ P (quarter k) (midpoint k) = 1 ∧
    P (midpoint k) (quarter k) = -1 ∧ P (midpoint k) (midpoint k) = 2 := by
  have hq : query (quarter k) = 0 := query_powerLabel k _
  have hm : query (midpoint k) = 0 := query_powerLabel (k+1) _
  have hn := quarter_ne_midpoint k
  have hqz := (quarter k).property
  have hmz := (midpoint k).property
  simp only [fenwickHC_apply]
  simp [fenwickC, hq, hm, update_quarter, update_midpoint,
    hn, hn.symm, hqz, hqz.symm, hmz, hmz.symm, one_add_one_eq_two]

/-- Replace the midpoint by the quarter, fixing all other labels. -/
def partner (a : Aux (k+2)) : Aux (k+2) := if a = midpoint k then quarter k else a

/-- Both matrix entries needed for §4 are units even if the midpoint's
diagonal entry is zero in the ground field. -/
theorem fenwickHC_return (a : Aux (k+2)) :
    let P := fenwickH 𝕜 (k+2) * fenwickC 𝕜 (k+2)
    P a (partner a) = (if a = midpoint k then -1 else 1) ∧ P (partner a) a = 1 := by
  by_cases h : a = midpoint k
  · subst a
    obtain ⟨_, h₁, h₂, _⟩ := fenwickHC_middle 𝕜 k
    simp only [partner, if_true]
    exact ⟨h₂, h₁⟩
  · have hne : a.val.val ≠ 2^(k+1) := by
      intro hv
      exact h (Subtype.ext (ZMod.val_injective _
        (hv.trans (powerLabel_val (k := k+2) (k+1) (by omega)).symm)))
    simp [partner, h, fenwickHC_diagonal, hne]

end TDA.Dyadic
