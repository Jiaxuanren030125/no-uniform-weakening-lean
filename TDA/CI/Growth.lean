import TDA.CI.Count
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth along the orders in Theorem 1

Fix the radius and let the word length tend to infinity. The exact counts give
positive leading constants for all three comparisons. In particular the argument
does not divide by the exponent, which vanishes at radius one.
-/

open Filter Asymptotics
open scoped Topology

noncomputable section

namespace TDA
namespace Growth

/-- Size of the chosen left set, cast to the reals after counting. -/
def words (c h : ℕ) : ℝ := (alphabet c ^ h : ℕ)

/-- Size of its mutual neighborhood in the full square graph. -/
def partners (c h : ℕ) : ℝ := (3 * layers c * (alphabet c - 1) ^ h : ℕ)

/-- Number of occurrences of each auxiliary word on the right. -/
def copies (c : ℕ) : ℝ := (3 * layers c : ℕ)

/-- The exponent in Theorem 1. The subtraction is in the natural numbers. -/
def beta (c : ℕ) : ℝ := Real.logb (alphabet c) ((alphabet c - 1 : ℕ) : ℝ)

variable {c : ℕ}

private theorem alphabet_gt (hc : Odd c) : 1 < alphabet c := by
  obtain ⟨r, rfl⟩ := hc
  exact Nat.one_lt_two_pow (by omega)

private theorem base_gt (hc : Odd c) : 1 < (alphabet c : ℝ) := by
  exact_mod_cast alphabet_gt hc

private theorem aux_ge (hc : Odd c) : 1 ≤ ((alphabet c - 1 : ℕ) : ℝ) := by
  have := alphabet_gt hc
  exact_mod_cast show 1 ≤ alphabet c - 1 by omega

private theorem aux_lt (hc : Odd c) : ((alphabet c - 1 : ℕ) : ℝ) < (alphabet c : ℝ) := by
  have := alphabet_gt hc
  exact_mod_cast show alphabet c - 1 < alphabet c by omega

/-- An odd radius provides at least one copy of each auxiliary word. -/
theorem copies_pos (hc : Odd c) : 0 < copies c := by
  obtain ⟨r, rfl⟩ := hc
  unfold copies layers
  exact_mod_cast show 0 < 3 * ((2 * r + 1 + 1) / 2) by omega

/-- The left set is nonempty at every word length. -/
theorem words_pos (hc : Odd c) (h : ℕ) : 0 < words c h := by
  rw [words, Nat.cast_pow]
  exact pow_pos (zero_lt_one.trans (base_gt hc)) _

/-- The mutual neighborhood is nonempty even at radius one. -/
theorem partners_pos (hc : Odd c) (h : ℕ) : 0 < partners c h := by
  rw [partners, Nat.cast_mul, Nat.cast_pow]
  exact mul_pos (copies_pos hc) (pow_pos (zero_lt_one.trans_le (aux_ge hc)) _)

/-- The matrix order counts the initial words and all layered copies of W and T labels. -/
theorem order_eq (c h : ℕ) :
    (orderAt c h : ℝ) = (1 + copies c) * words c h + partners c h := by
  simp only [orderAt, copies, words, partners, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

/-- Every matrix in the family has positive order. -/
theorem order_pos (hc : Odd c) (h : ℕ) : 0 < (orderAt c h : ℝ) := by
  rw [order_eq]
  exact add_pos (mul_pos (add_pos zero_lt_one (copies_pos hc)) (words_pos hc h))
    (partners_pos hc h)

/-- The power saving is strict, including the endpoint case. -/
theorem beta_bounds (hc : Odd c) : 0 ≤ beta c ∧ beta c < 1 := by
  have hp := zero_lt_one.trans_le (aux_ge hc)
  refine ⟨Real.logb_nonneg (base_gt hc) (aux_ge hc), ?_⟩
  rw [beta, Real.logb_lt_iff_lt_rpow (base_gt hc) hp, Real.rpow_one]
  exact aux_lt hc

/-- At radius one the auxiliary alphabet has size one, so its growth exponent is zero. -/
theorem beta_one : beta 1 = 0 := by
  rw [beta, show alphabet 1 = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, Real.logb_one]

/-- The auxiliary word count is an exact real power of the left count. -/
theorem aux_power (hc : Odd c) (h : ℕ) :
    ((alphabet c - 1 : ℕ) : ℝ) ^ h = words c h ^ beta c := by
  have hb := zero_lt_one.trans (base_gt hc)
  rw [words, Nat.cast_pow, ← Real.rpow_natCast_mul hb.le, mul_comm,
    Real.rpow_mul_natCast hb.le, beta,
    Real.rpow_logb hb (base_gt hc).ne' (zero_lt_one.trans_le (aux_ge hc))]

/-- The neighborhood size is exactly `copies c` times the left size raised to `beta c`. -/
theorem partners_eq (hc : Odd c) (h : ℕ) :
    partners c h = copies c * words c h ^ beta c := by
  rw [partners, Nat.cast_mul, Nat.cast_pow, aux_power hc]
  rfl

/-- The Hall ratio is a constant times a geometric sequence with ratio below one. -/
theorem relative_limit (hc : Odd c) :
    Tendsto (fun h => partners c h / words c h) atTop (𝓝 0) := by
  have hb := zero_lt_one.trans (base_gt hc)
  have hp := zero_lt_one.trans_le (aux_ge hc)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le hb.le)
    ((div_lt_one hb).mpr (aux_lt hc))
  have ht := hgeo.const_mul (copies c)
  rw [mul_zero] at ht
  refine ht.congr fun h => ?_
  rw [partners, words, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow, ← mul_div_assoc]
  rfl

/-- The normalized matrix order tends to the exact coefficient of the W term. -/
theorem normalized_order (hc : Odd c) :
    Tendsto (fun h => (orderAt c h : ℝ) / words c h) atTop (𝓝 (1 + copies c)) := by
  have ht := (relative_limit hc).const_add (1 + copies c)
  rw [add_zero] at ht
  refine ht.congr fun h => ?_
  rw [order_eq, add_div, mul_div_cancel_right₀ _ (words_pos hc h).ne']

/-- For a fixed odd radius, the order tends to infinity with the word length. -/
theorem order_diverges (hc : Odd c) :
    Tendsto (fun h => (orderAt c h : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun h => ?_) (tendsto_pow_atTop_atTop_of_one_lt (base_gt hc))
  rw [order_eq, ← Nat.cast_pow]
  exact le_trans (le_mul_of_one_le_left (words_pos hc h).le
    (le_add_of_nonneg_right (copies_pos hc).le)) (le_add_of_nonneg_right (partners_pos hc h).le)

/-- Positive limiting density of the left set. -/
theorem left_limit (hc : Odd c) :
    Tendsto (fun h => words c h / (orderAt c h : ℝ)) atTop (𝓝 (1 + copies c)⁻¹) := by
  have ht := (normalized_order hc).inv₀ (add_pos zero_lt_one (copies_pos hc)).ne'
  exact ht.congr fun _ => inv_div _ _

/-- The leading constant for the size of the mutual neighborhood. -/
theorem partner_limit (hc : Odd c) :
    Tendsto (fun h => partners c h / (orderAt c h : ℝ) ^ beta c) atTop
      (𝓝 (copies c * ((1 + copies c)⁻¹) ^ beta c)) := by
  have ht := ((left_limit hc).rpow_const (.inr (beta_bounds hc).1)).const_mul (copies c)
  refine ht.congr fun h => ?_
  rw [Real.div_rpow (words_pos hc h).le (order_pos hc h).le, ← mul_div_assoc, partners_eq hc]

private theorem partner_constant_pos (hc : Odd c) :
    0 < copies c * ((1 + copies c)⁻¹) ^ beta c :=
  mul_pos (copies_pos hc)
    (Real.rpow_pos_of_pos (inv_pos.mpr (add_pos zero_lt_one (copies_pos hc))) _)

/-- The gain in the Hall ratio, divided by the predicted power of the order. -/
theorem gain_limit (hc : Odd c) :
    Tendsto (fun h => words c h / partners c h / (orderAt c h : ℝ) ^ (1 - beta c)) atTop
      (𝓝 ((1 + copies c)⁻¹ / (copies c * ((1 + copies c)⁻¹) ^ beta c))) := by
  have ht := (left_limit hc).div (partner_limit hc) (partner_constant_pos hc).ne'
  refine ht.congr fun h => ?_
  rw [Real.rpow_sub (order_pos hc h), Real.rpow_one, div_div_div_comm]
  rfl

/-- Along this family the left set eventually exceeds its neighborhood by
any prescribed factor. -/
theorem gain_diverges (hc : Odd c) :
    Tendsto (fun h => words c h / partners c h) atTop atTop := by
  have ht : Tendsto (fun h => partners c h / words c h) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨relative_limit hc, Eventually.of_forall fun h =>
      div_pos (partners_pos hc h) (words_pos hc h)⟩
  exact ht.inv_tendsto_nhdsGT_zero.congr fun h => inv_div (partners c h) (words c h)

/-- The left set grows linearly in the matrix order at fixed radius. -/
theorem words_theta (hc : Odd c) :
    words c =Θ[atTop] (fun h => (orderAt c h : ℝ)) :=
  isTheta_of_div_tendsto_nhds_ne_zero (normalized_order hc) (add_pos zero_lt_one (copies_pos hc)).ne'

/-- The neighborhood grows as the matrix order raised to `beta c`, up to constant factors. -/
theorem partners_theta (hc : Odd c) :
    partners c =Θ[atTop] (fun h => (orderAt c h : ℝ) ^ beta c) :=
  (isTheta_of_div_tendsto_nhds_ne_zero (partner_limit hc) (partner_constant_pos hc).ne').symm

/-- The left-to-neighborhood size ratio grows as the order raised to `1 - beta c`. -/
theorem gain_theta (hc : Odd c) :
    (fun h => words c h / partners c h) =Θ[atTop] (fun h => (orderAt c h : ℝ) ^ (1 - beta c)) := by
  apply IsTheta.symm
  refine isTheta_of_div_tendsto_nhds_ne_zero (gain_limit hc) ?_
  exact div_ne_zero (inv_ne_zero (add_pos zero_lt_one (copies_pos hc)).ne')
    (partner_constant_pos hc).ne'

end Growth

open Growth

/-- The growth part of Theorem 1 and the last comparison of Section 4. All limits
are along the constructed orders, with the radius fixed before the word length. -/
theorem theorem1_growth (c : ℕ) (hc : Odd c) :
    0 ≤ beta c ∧ beta c < 1 ∧
    Tendsto (fun h => (orderAt c h : ℝ) / words c h) atTop (𝓝 (1 + copies c)) ∧
    (words c =Θ[atTop] (fun h => (orderAt c h : ℝ))) ∧
    (partners c =Θ[atTop] (fun h => (orderAt c h : ℝ) ^ beta c)) ∧
    ((fun h => words c h / partners c h) =Θ[atTop] (fun h => (orderAt c h : ℝ) ^ (1 - beta c))) :=
  ⟨(beta_bounds hc).1, (beta_bounds hc).2, normalized_order hc, words_theta hc,
    partners_theta hc, gain_theta hc⟩

/-- The quantitative conclusion on actual inverse matrices, for all sufficiently
long words at the chosen radius. Choosing a factor of one gives a strict Hall defect. -/
theorem arbitrarily_sparse_neighbors (𝕜 : Type*) [Field 𝕜] (c : ℕ) (hc : Odd c) (K : ℝ) :
    ∀ᶠ h : ℕ in atTop,
      ∃ (A B : Matrix (Fin (orderAt c h)) (Fin (orderAt c h)) 𝕜)
        (S : Set (Fin (orderAt c h))),
        A * B = 1 ∧ B * A = 1 ∧ S.ncard = alphabet c ^ h ∧
        (neighbors (support A B) c S).ncard = 3 * layers c * (alphabet c - 1) ^ h ∧
        K * ((neighbors (support A B) c S).ncard : ℝ) < (S.ncard : ℝ) := by
  filter_upwards [(gain_diverges hc).eventually (eventually_gt_atTop K)] with h hh
  obtain ⟨A, B, S, hAB, hBA, hm, hq⟩ := exact_counts 𝕜 c hc h
  refine ⟨A, B, S, hAB, hBA, hm, hq, ?_⟩
  rw [hm, hq]
  exact (lt_div_iff₀ (partners_pos hc h)).mp hh

end TDA

end
