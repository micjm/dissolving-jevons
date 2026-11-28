import Jevons.Basic

namespace Jevons

open Real Set

/-! The two first integrals needed for the spending comparison. All uses of
calculus in the window theorem are restricted to nonnegative times. -/

/-- Dividing the frozen odds by the exponential growth factor gives an invariant. -/
private theorem frozen_invariant_deriv {q t : ℝ} {y : ℝ → ℝ}
    (hy : HasDerivAt y (q * y t * (1 - y t)) t) (hy1 : y t < 1) :
    HasDerivAt (fun s => y s / (1 - y s) / exp (q * s)) 0 t := by
  have hden : 1 - y t ≠ 0 := ne_of_gt (sub_pos.mpr hy1)
  have hd := (hy.div (hy.const_sub 1) hden).div
    (((hasDerivAt_id t).const_mul q).exp) (exp_ne_zero _)
  convert hd using 1
  dsimp
  field_simp [hden]
  ring

/-- Frozen log-odds law with the ODE assumed only from launch onward. -/
theorem frozen_logOdds_nonneg {q x0 : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1) (hy0 : y 0 = x0)
    {t : ℝ} (ht : 0 ≤ t) : y t / (1 - y t) = x0 / (1 - x0) * exp (q * t) := by
  let F := fun s => y s / (1 - y s) / exp (q * s)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F 0 s :=
    frozen_invariant_deriv (hy s hs) (hy01 s hs).2
  have hc : ContinuousOn F (Icc 0 t) := fun s hs => (hd s hs.1).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  apply (div_eq_iff (exp_ne_zero _)).mp
  simpa [F, hy0] using he

/-- The all-real version of the statement in the original draft. -/
theorem frozen_logOdds {q x0 : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (q * y t * (1 - y t)) t)
    (hy01 : ∀ t, 0 < y t ∧ y t < 1) (hy0 : y 0 = x0) :
    ∀ t, y t / (1 - y t) = x0 / (1 - x0) * exp (q * t) := by
  let F := fun s => y s / (1 - y s) / exp (q * s)
  have hd (s : ℝ) : HasDerivAt F 0 s := frozen_invariant_deriv (hy s) (hy01 s).2
  intro t
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  apply (div_eq_iff (exp_ne_zero _)).mp
  simpa [F, hy0] using he

/-- The residual `J` in the time identity accumulates at exactly rate `q * x`. -/
theorem time_identity_deriv_at {q x0 sig t : ℝ} {x : ℝ → ℝ}
    (hx0 : 0 < x0) (hsig : 0 < sig)
    (hx : HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t) (hxt : 0 < x t) :
    HasDerivAt (fun s => q * s - (1 - exp (-sig * log (x s / x0))) / sig) (q * x t) t := by
  have hm := div_pos hxt hx0
  have hw := (hx.div_const x0).log hm.ne'
  have hd := ((hasDerivAt_id t).const_mul q).sub ((((hw.const_mul (-sig)).exp.const_sub 1).div_const sig))
  convert hd using 1
  dsimp
  rw [rpow_def_of_pos hm, mul_comm (log _) sig, neg_mul, exp_neg]
  field_simp [hxt.ne', hx0.ne', hsig.ne']
  ring

/-- Equivalent real-power form of Lemma 3 from the draft. -/
theorem time_identity_deriv {q x0 sig : ℝ} {x : ℝ → ℝ}
    (hx0 : 0 < x0) (hsig : 0 < sig)
    (hx : ∀ t, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hx01 : ∀ t, 0 < x t ∧ x t < 1) :
    ∀ t, HasDerivAt (fun s => q * s - (1 - (x s / x0) ^ (-sig)) / sig) (q * x t) t := by
  intro t
  apply (time_identity_deriv_at hx0 hsig (hx t) (hx01 t).1).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [rpow_def_of_pos (div_pos (hx01 s).1 hx0), mul_comm (log _) (-sig)]

end Jevons
