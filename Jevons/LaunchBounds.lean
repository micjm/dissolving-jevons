import Jevons.Adoption
import Jevons.Correction
import Jevons.CrossoverOdds

/-! # The launch-length bounds

The odds gap is the growth-phase prediction `hw` plus a saturation correction.
We bound that correction along the ODEs without restricting the adoption share
and then specialize to break-even times (Theorem A, Part 3). -/

namespace Jevons

open Real Set

/-- Lemma 4's exact decomposition: `hw - crossGap` is the time residual `J`
minus the change in the negative log of the unadopted break-even share. -/
theorem hw_sub_crossGap_eq {lam sig x0 v y tau : ℝ}
    (hx0 : 0 < x0) (hx01 : x0 < 1) (hv : 0 < v) (hz1 : crossShare lam x0 v < 1)
    (hodds : y / (1 - y) = x0 / (1 - x0) * exp tau) :
    let w := log (v / x0)
    hw lam sig w - crossGap lam x0 v y =
      (tau - (1 - exp (-sig * w)) / sig) - log ((1 - x0) / (1 - crossShare lam x0 v)) := by
  dsimp only
  have hz := crossShare_pos (lam := lam) hx0 hv
  have hd0 := (sub_pos.mpr hx01).ne'
  have hdz := (sub_pos.mpr hz1).ne'
  have hm := div_pos hv hx0
  have hlogz : log (crossShare lam x0 v) = log x0 + (1 - lam) * log (v / x0) := by
    rw [crossShare, log_mul hx0.ne' (rpow_pos_of_pos hm _).ne', log_rpow hm]
  rw [hw, crossGap, hodds, log_mul (div_ne_zero hx0.ne' hd0) (exp_ne_zero _), log_exp,
    log_div hz.ne' hdz, log_div hx0.ne' hd0, log_div hd0 hdz, hlogz]
  ring

/-- The time residual has derivative `q * x`, so it is nonnegative from launch. -/
private theorem time_residual_nonneg {sig q x0 t : ℝ} {x : ℝ → ℝ}
    (hsig : 0 < sig) (hq : 0 < q) (hx0 : 0 < x0)
    (hx : ∀ u ≥ 0, HasDerivAt x (q * x u * (1 - x u) * (x u / x0) ^ sig) u)
    (hx01 : ∀ u ≥ 0, 0 < x u ∧ x u < 1) (hxstart : x 0 = x0) (ht : 0 ≤ t) :
    0 ≤ q * t - (1 - exp (-sig * log (x t / x0))) / sig := by
  let J := fun u => q * u - (1 - exp (-sig * log (x u / x0))) / sig
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt J (q * x u) u :=
    time_identity_deriv_at hx0 hsig (hx u hu) (hx01 u hu).1
  have hm : MonotoneOn J (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (𝕜 := ℝ) 0)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hd u hu0).deriv]
      exact mul_nonneg hq.le (hx01 u hu0).1.le
  have hJ0 : J 0 = 0 := by simp [J, hxstart, hx0.ne']
  exact hJ0 ▸ hm (show (0 : ℝ) ≤ 0 from le_rfl) ht ht

/-- Lemmas 4–5: the full two-sided error bound for the odds gap relative to
`hw`, at every forward time and for all shares strictly below saturation. -/
theorem crossGap_bounds {lam sig q x0 : ℝ} {x y : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) (t : ℝ) (ht : 0 ≤ t) :
    let m := x t / x0
    let z := x0 * m ^ (1 - lam);
    -log ((1 - x0) / (1 - z)) ≤ hw lam sig (log m) - crossGap lam x0 (x t) (y t) ∧
      hw lam sig (log m) - crossGap lam x0 (x t) (y t) ≤
        m ^ (-sig * (1 - lam)) * log ((1 - z) / (1 - x t)) := by
  dsimp only
  have hx0 : 0 < x0 := hxstart ▸ (hx01 0 le_rfl).1
  have hx0' : x0 < 1 := hxstart ▸ (hx01 0 le_rfl).2
  have hm := (adoption_strictMonoOn hq hx0 hx hx01).monotoneOn
  have hz := crossShare_lt_one hlam.le hx0 (hxstart ▸ hm (show (0 : ℝ) ≤ 0 from le_rfl) ht ht)
    (hx01 t ht).2
  have he := hw_sub_crossGap_eq (sig := sig) hx0 hx0' (hx01 t ht).1 hz
    (frozen_logOdds_nonneg hy hy01 hystart ht)
  dsimp only at he
  rw [he, crossShare]
  constructor
  · linarith only [time_residual_nonneg hsig hq hx0 hx hx01 hxstart ht]
  · apply sub_le_iff_le_add'.mpr
    have hpow (a : ℝ) : (x t / x0) ^ a = exp (a * log (x t / x0)) := by
      rw [rpow_def_of_pos (div_pos (hx01 t ht).1 hx0), mul_comm]
    simpa only [hpow] using (correction_bound hq hx0 hsig hlam hlam1 hx hx01 hxstart ht)

/-- **Theorem A, Part 3 (bounds).** The literal launch-length inequalities hold
at *any* crossover; neither first-crossover uniqueness nor `x t ≤ 1/2` is needed. -/
theorem theoremA_part3_bounds {lam sig q x0 : ℝ} {x y : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) (t : ℝ) (ht : 0 ≤ t)
    (hc : spendingRatio lam x0 (x t) (y t) = 1) :
    let m := x t / x0
    let z := x0 * m ^ (1 - lam);
    -log ((1 - x0) / (1 - z)) ≤ hw lam sig (log m) ∧
      hw lam sig (log m) ≤ m ^ (-sig * (1 - lam)) * log ((1 - z) / (1 - x t)) := by
  have hx0 : 0 < x0 := hxstart ▸ (hx01 0 le_rfl).1
  have hm := (adoption_strictMonoOn hq hx0 hx hx01).monotoneOn
  have hz := crossShare_lt_one hlam.le hx0 (hxstart ▸ hm (show (0 : ℝ) ≤ 0 from le_rfl) ht ht)
    (hx01 t ht).2
  have hg := (crossGap_eq_zero_iff hx0 (hx01 t ht).1 hz (hy01 t ht).1 (hy01 t ht).2).mpr hc
  simpa only [hg, sub_zero] using crossGap_bounds hlam hlam1 hsig hq hx hy hx01 hy01 hxstart hystart t ht

end Jevons
