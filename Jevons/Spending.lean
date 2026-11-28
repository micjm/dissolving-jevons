import Jevons.Basic

open Real

namespace Jevons

-- Keep `hsig` in the model interface: σ > 0 is needed upstream to obtain the bounds.
set_option linter.unusedVariables false in
/-- The integrated bounds imply strictly higher spending, even at threshold equality. -/
theorem spending_ratio_gt_one
    {lam sig x0 x y tau J w : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig)
    (hx0 : 0 < x0) (hw : 0 ≤ w)
    (hx : x = x0 * exp w) (hxhalf : x ≤ 1 / 2)
    (hy0 : 0 < y) (hy1 : y < 1)
    (hy : y / (1 - y) = x0 / (1 - x0) * exp tau)
    (htau : tau = (1 - exp (-sig * w)) / sig + J)
    (hJ : J ≤ log ((1 - x0) / (1 - x0 * exp ((1 - lam) * w)))
            + exp (-sig * (1 - lam) * w)
              * log ((1 - x0 * exp ((1 - lam) * w)) / (1 - x)))
    (hthr : log 2 * exp (-sig * (1 - lam) * w) ≤ Jevons.hw lam sig w) :
    1 < x / y * exp (-lam * w) := by
  let z := x0 * exp ((1 - lam) * w)
  have hz : 0 < z := mul_pos hx0 (exp_pos _)
  have hx0z : x0 ≤ z := by
    dsimp [z]
    apply le_mul_of_one_le_right hx0.le
    exact Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam1.le) hw)
  have hzx : z ≤ x := by
    rw [hx]
    apply mul_le_mul_of_nonneg_left _ hx0.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hlam.le hw]
  have hdx : 0 < 1 - x := by linarith only [hxhalf]
  have hdz : 0 < 1 - z := by linarith only [hzx, hdx]
  have hd0 : 0 < 1 - x0 := by linarith only [hx0z, hdz]

  -- The loss bound is strict since z is positive, including when x = 1/2.
  have hlog : log ((1 - z) / (1 - x)) < log 2 := by
    apply Real.strictMonoOn_log (div_pos hdz hdx) (by norm_num : (0 : ℝ) < 2)
    exact (div_lt_iff₀ hdx).2 (by linarith only [hz, hxhalf])
  have hloss := mul_lt_mul_of_pos_left hlog (exp_pos (-sig * (1 - lam) * w))
  change J ≤ log ((1 - x0) / (1 - z)) +
    exp (-sig * (1 - lam) * w) * log ((1 - z) / (1 - x)) at hJ
  unfold Jevons.hw at hthr
  have htime : tau < (1 - lam) * w + log ((1 - x0) / (1 - z)) := by
    linarith only [htau, hJ, hloss, hthr]

  -- Exponentiate the time bound and use the frozen-world odds identity.
  have hodds : y / (1 - y) < z / (1 - z) := calc
    y / (1 - y) = x0 / (1 - x0) * exp tau := hy
    _ < x0 / (1 - x0) * exp ((1 - lam) * w + log ((1 - x0) / (1 - z))) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr htime) (div_pos hx0 hd0)
    _ = z / (1 - z) := by
      rw [Real.exp_add, Real.exp_log (div_pos hd0 hdz)]
      dsimp [z] at hdz ⊢
      field_simp [hd0.ne', hdz.ne']
  have hyz : y < z := by
    have hcross := (div_lt_div_iff₀ (sub_pos.mpr hy1) hdz).mp hodds
    linarith only [hcross]
  have hspend : x * exp (-lam * w) = z := by
    rw [hx, mul_assoc, ← Real.exp_add]
    dsimp [z]
    ring_nf
  calc
    1 < z / y := (one_lt_div hy0).2 hyz
    _ = x / y * exp (-lam * w) := by rw [← hspend]; ring

end Jevons
