import Jevons.Basic

/-! Monotonicity and reachability for a *given* Model A solution.  Neither result
requires solving an initial value problem. -/

namespace Jevons

open Real Set

/-- Every forward learning path increases strictly, not just weakly. -/
theorem adoption_strictMonoOn {q x0 sig : ℝ} {x : ℝ → ℝ} (hq : 0 < q) (hx0 : 0 < x0)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) : StrictMonoOn x (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun u hu =>
    (hx u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hu0 : 0 ≤ u := interior_subset hu
  rw [(hx u hu0).deriv]
  exact mul_pos (mul_pos (mul_pos hq (hx01 u hu0).1) (sub_pos.mpr (hx01 u hu0).2))
    (rpow_pos_of_pos (div_pos (hx01 u hu0).1 hx0) _)

/-- Every target above the initial share through `1/2` is reached at positive time.
Otherwise the ODE would give a uniform lower speed `q*x0/2` forever. -/
theorem adoption_reaches_half_window {q x0 sig target : ℝ} {x : ℝ → ℝ}
    (hq : 0 < q) (hsig : 0 < sig)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hstart : x 0 = x0)
    (hlo : x0 < target) (hhi : target ≤ 1 / 2) : ∃ t > 0, x t = target := by
  have hx0 : 0 < x0 := hstart ▸ (hx01 0 le_rfl).1
  have hm := adoption_strictMonoOn hq hx0 hx hx01
  let T := 2 / (q * x0)
  have hT : 0 < T := div_pos (by norm_num) (mul_pos hq hx0)
  have hcont : ContinuousOn x (Icc 0 T) := fun u hu => (hx u hu.1).continuousAt.continuousWithinAt
  have hend : target ≤ x T := by
    by_contra! h
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope x _ hT hcont (fun u hu => hx u hu.1.le)
    have hxc : x0 ≤ x c := hstart ▸ hm.monotoneOn (show (0 : ℝ) ≤ 0 from le_rfl) hc.1.le hc.1.le
    have hcT : x c < x T := hm hc.1.le hT.le hc.2
    have hxcpos := (hx01 c hc.1.le).1
    have hxc1 : 0 < 1 - x c := sub_pos.mpr (hx01 c hc.1.le).2
    have hspeed : q * x0 * (1 / 2) * 1 ≤ q * x c * (1 - x c) * (x c / x0) ^ sig := by
      have hfactor := Real.one_le_rpow ((one_le_div hx0).2 hxc) hsig.le
      have hfrac : (1 : ℝ) / 2 ≤ 1 - x c := by linarith
      gcongr
    rw [he, hstart, sub_zero] at hspeed
    have hle := (le_div_iff₀ hT).mp hspeed
    have htime : q * x0 * (1 / 2) * 1 * T = 1 := by
      dsimp [T]
      field_simp
    rw [htime] at hle
    linarith [(hx01 T hT.le).2]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT.le hcont (show target ∈ Icc (x 0) (x T) by
    exact ⟨hstart.symm ▸ hlo.le, hend⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  rintro rfl
  linarith

end Jevons
