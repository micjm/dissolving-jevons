import Jevons.Basic

/-! # The crossover driver (Theorem A, Part 2, steps 1–3)

The driver increases up to the share `sig / (1 + sig)`. If this cutoff lies
before the midpoint, a sufficiently small launch base ensures positivity on
the rest of the first half, without requiring continued monotonicity there.
-/

namespace Jevons

open Real Set

/-- The driver `D` in the log spending ratio equation. -/
noncomputable def crossoverDriver (lam sig x0 m : ℝ) : ℝ :=
  (1 - lam) * (1 - x0 * m) * m ^ sig - (1 - x0 * m ^ (1 - lam))

/-- The sufficient small-base bound for a single crossover. -/
noncomputable def smallBase (lam sig : ℝ) : ℝ :=
  sig / (1 + sig) * (((1 - lam) / 2) ^ (1 / sig))

theorem hasDerivAt_crossoverDriver {lam sig x0 m : ℝ} (hm : 0 < m) :
    HasDerivAt (crossoverDriver lam sig x0)
      ((1 - lam) * m ^ (sig - 1) * (sig * (1 - x0 * m) - x0 * m) +
       (1 - lam) * x0 * m ^ (-lam)) m := by
  have hpow : m ^ sig = m ^ (sig - 1) * m := by
    rw [← rpow_add_one hm.ne', sub_add_cancel]
  have h₁ := (((hasDerivAt_id m).const_mul x0).const_sub 1).const_mul (1 - lam)
  have h₂ := hasDerivAt_rpow_const (p := sig) (Or.inl hm.ne')
  have h₃ := hasDerivAt_rpow_const (p := 1 - lam) (Or.inl hm.ne')
  convert (h₁.mul h₂).sub ((h₃.const_mul x0).const_sub 1) using 1
  dsimp
  rw [hpow, show 1 - lam - 1 = -lam by ring]
  ring

/-- Step 1: on a positive interval ending at or before the cutoff, `D` increases. -/
theorem crossoverDriver_strictMonoOn {lam sig x0 a b : ℝ} (hlam1 : lam < 1)
    (hsig : 0 < sig) (hx0 : 0 < x0) (ha : 0 < a) (hb : x0 * b ≤ sig / (1 + sig)) :
    StrictMonoOn (crossoverDriver lam sig x0) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro m hm
    exact (hasDerivAt_crossoverDriver (ha.trans_le hm.1)).continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Icc] at hm
    have hm0 := ha.trans hm.1
    have hcut := (le_div_iff₀ (by linarith : 0 < 1 + sig)).mp
      ((mul_le_mul_of_nonneg_left hm.2.le hx0.le).trans hb)
    have hbracket : 0 ≤ sig * (1 - x0 * m) - x0 * m := by linarith only [hcut]
    rw [(hasDerivAt_crossoverDriver hm0).deriv]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam1.le) (rpow_pos_of_pos hm0 _).le) hbracket)
      (mul_pos (mul_pos (sub_pos.mpr hlam1) hx0) (rpow_pos_of_pos hm0 _))

/-- Step 2: after the cutoff the small-base assumption directly bounds `D` below. -/
theorem crossoverDriver_pos_of_smallBase {lam sig x0 b : ℝ} (hlam1 : lam < 1)
    (hsig : 0 < sig) (hx0 : 0 < x0) (hb : 0 < b) (hsmall : x0 ≤ smallBase lam sig)
    (hcut : sig / (1 + sig) ≤ x0 * b) (hhalf : x0 * b ≤ 1 / 2) :
    0 < crossoverDriver lam sig x0 b := by
  let c := sig / (1 + sig)
  let k := ((1 - lam) / 2) ^ (1 / sig)
  have hc : 0 < c := div_pos hsig (by linarith)
  have hbase : 0 < (1 - lam) / 2 := by linarith
  have hk : 0 < k := rpow_pos_of_pos hbase _
  have hkb : 1 ≤ k * b := by
    apply le_of_mul_le_mul_left (a := c) _ hc
    rw [mul_one, ← mul_assoc]
    exact hcut.trans (mul_le_mul_of_nonneg_right hsmall hb.le)
  have hpow := rpow_le_rpow zero_le_one hkb hsig.le
  rw [one_rpow, mul_rpow hk.le hb.le] at hpow
  have hkpow : k ^ sig = (1 - lam) / 2 := by
    simp only [k, one_div, rpow_inv_rpow hbase.le hsig.ne']
  rw [hkpow] at hpow
  have hmain : 1 ≤ (1 - lam) * (1 - x0 * b) * b ^ sig := calc
    1 ≤ (1 - lam) / 2 * b ^ sig := hpow
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hb sig).le
      calc
        (1 - lam) / 2 = (1 - lam) * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hhalf]) (sub_nonneg.mpr hlam1.le)
  unfold crossoverDriver
  linarith only [hmain, mul_pos hx0 (rpow_pos_of_pos hb (1 - lam))]

/-- The driver starts at `-lam * (1 - x0)`, strictly negative for a launch below one. -/
theorem crossoverDriver_one (lam sig x0 : ℝ) :
    crossoverDriver lam sig x0 1 = -lam * (1 - x0) := by
  simp only [crossoverDriver, one_rpow, mul_one]
  ring

/-- At launch the driver is negative. -/
theorem crossoverDriver_one_neg {lam sig x0 : ℝ} (hlam : 0 < lam) (hx0 : x0 < 1) :
    crossoverDriver lam sig x0 1 < 0 := by
  rw [crossoverDriver_one]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) (sub_pos.mpr hx0)

/-- Step 3, in the form used at a crossover: once `D` is nonnegative,
    it is strictly positive at every later multiple through the midpoint. -/
theorem crossoverDriver_pos_of_le {lam sig x0 a b : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hsig : 0 < sig) (hx0 : 0 < x0) (hreg : 1 ≤ sig ∨ x0 ≤ smallBase lam sig)
    (ha : 0 < a) (hab : a < b) (hhalf : x0 * b ≤ 1 / 2)
    (hD : 0 ≤ crossoverDriver lam sig x0 a) : 0 < crossoverDriver lam sig x0 b := by
  by_cases hcut : x0 * b ≤ sig / (1 + sig)
  · exact hD.trans_lt (crossoverDriver_strictMonoOn hlam1 hsig hx0 ha hcut
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)
  · rcases hreg with hfast | hsmall
    · exfalso
      apply hcut ∘ hhalf.trans
      apply (le_div_iff₀ (by linarith : 0 < 1 + sig)).mpr
      linarith
    · exact crossoverDriver_pos_of_smallBase hlam1 hsig hx0 (ha.trans hab) hsmall
        (le_of_not_ge hcut) hhalf

end Jevons
