import Jevons.Spending
import Jevons.Shape
import Jevons.Correction
import Jevons.Crossover
import Jevons.LaunchLength
import Jevons.TheoremB
import Jevons.FlatUsage

/-! # Jevons after launch: Theorem A, Propositions 1–2, and Theorem B

`launchMultiple` depends only on the loss and speed exponents, not on either
diffusion path. `theoremA_part1` uses the two differential equations on forward
time; none of the integrated identities are assumptions of the theorem. -/

namespace Jevons

open Real Set

/-- The threshold equation on the increasing branch, in log coordinates. -/
def IsLaunchLog (lam sig w : ℝ) : Prop :=
  wTurn lam sig < w ∧ hw lam sig w = log 2 * exp (-sig * (1 - lam) * w)

/-- Paper's `m₁`. For Model A parameters the set in this definition is a singleton. -/
noncomputable def launchMultiple (lam sig : ℝ) : ℝ :=
  exp (sInf {w | IsLaunchLog lam sig w})

theorem launchMultiple_spec {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    IsLaunchLog lam sig (log (launchMultiple lam sig)) := by
  obtain ⟨a, ha, hu⟩ := exists_unique_threshold hlam hlam1 hsig
  have he : {w | IsLaunchLog lam sig w} = {a} := by
    ext w
    exact ⟨fun hw => hu w hw, fun h => (Set.mem_singleton_iff.mp h) ▸ ha⟩
  simpa [launchMultiple, he] using (show IsLaunchLog lam sig a from ha)

/-- `m₁` is the unique multiple beyond the turning point satisfying the threshold equation. -/
theorem launchMultiple_eq_iff {lam sig m : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    m = launchMultiple lam sig ↔
      exp (wTurn lam sig) < m ∧ hw lam sig (log m) = log 2 * exp (-sig * (1 - lam) * log m) := by
  have hm : 0 < launchMultiple lam sig := exp_pos _
  have hs := launchMultiple_spec hlam hlam1 hsig
  constructor
  · rintro rfl
    exact ⟨(lt_log_iff_exp_lt hm).mp hs.1, hs.2⟩
  · intro ⟨hgt, he⟩
    have hp := (exp_pos _).trans hgt
    have hu := (exists_unique_threshold hlam hlam1 hsig).unique
      ⟨(lt_log_iff_exp_lt hp).mpr hgt, he⟩ hs
    simpa [exp_log hp, exp_log hm] using congrArg exp hu

/-- **Theorem A, Part 1.** If launch ends by half adoption, then on the entire
closed window from launch end through half adoption the spending ratio is strictly above one. -/
theorem theoremA_part1 {lam sig q x0 : ℝ} {x y : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0)
    (_hlaunch : x0 * launchMultiple lam sig ≤ 1 / 2) :
    ∀ t ≥ 0, x0 * launchMultiple lam sig ≤ x t → x t ≤ 1 / 2 →
      1 < spendingRatio lam x0 (x t) (y t) := by
  intro t ht hlo hhalf
  have hx0 : 0 < x0 := hxstart ▸ (hx01 0 le_rfl).1
  have hm : 0 < x t / x0 := div_pos (hx01 t ht).1 hx0
  let w := log (x t / x0)
  have hspec := launchMultiple_spec hlam hlam1 hsig
  have hle : log (launchMultiple lam sig) ≤ w := by
    apply log_le_log (exp_pos _)
    exact (le_div_iff₀ hx0).mpr (by simpa [mul_comm] using hlo)
  have hw0 := ((wTurn_pos hlam hlam1 hsig).trans hspec.1).le.trans hle
  have hshare : x t = x0 * exp w := by
    dsimp [w]
    rw [exp_log hm, mul_div_cancel₀ _ hx0.ne']
  have hratio := spending_ratio_gt_one hlam hlam1 hsig hx0 hw0 hshare hhalf
    (hy01 t ht).1 (hy01 t ht).2 (frozen_logOdds_nonneg hy hy01 hystart ht)
    (J := q * t - (1 - exp (-sig * w)) / sig) (by ring)
    (correction_bound hq hx0 hsig hlam hlam1 hx hx01 hxstart ht)
    (threshold_le_hw hlam hlam1 hsig hspec.1 hspec.2 hle)
  simpa only [spendingRatio, rpow_def_of_pos hm, mul_comm (log _) (-lam), w] using hratio

/-- The same window in the primitive price, adoption-speed, and usage parameters
of Model A: `sig = beta * epsS` and `lam = beta * (1 - epsU)`. -/
theorem theoremA_part1_modelA {beta epsS epsU q x0 : ℝ} {x y : ℝ → ℝ}
    (hb : 0 < beta) (hb1 : beta < 1) (hes : 0 < epsS) (heu : 0 ≤ epsU) (heu1 : epsU < 1)
    (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ (beta * epsS)) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0)
    (hlaunch : x0 * launchMultiple (beta * (1 - epsU)) (beta * epsS) ≤ 1 / 2) :
    ∀ t ≥ 0, x0 * launchMultiple (beta * (1 - epsU)) (beta * epsS) ≤ x t → x t ≤ 1 / 2 →
      1 < spendingRatio (beta * (1 - epsU)) x0 (x t) (y t) := by
  have hle : beta * (1 - epsU) ≤ beta := by nlinarith only [mul_nonneg hb.le heu]
  exact theoremA_part1 (mul_pos hb (sub_pos.mpr heu1)) (hle.trans_lt hb1) (mul_pos hb hes)
    hq hx hy hx01 hy01 hxstart hystart hlaunch

/-- The flat-usage Model A window works for every usage multiplier at least one.
The usage path need not have an elasticity or even be differentiable. -/
theorem theoremA_flatUsage_window {beta epsS q x0 : ℝ} {x y v : ℝ → ℝ}
    (hb : 0 < beta) (hb1 : beta < 1) (he : 0 < epsS) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ (beta * epsS)) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hx0 : x 0 = x0) (hy0 : y 0 = x0) (hv : ∀ t ≥ 0, 1 ≤ v t)
    (hlaunch : x0 * launchMultiple beta (beta * epsS) ≤ 1 / 2) :
    ∀ t ≥ 0, x0 * launchMultiple beta (beta * epsS) ≤ x t → x t ≤ 1 / 2 →
      1 < spendingRatio beta x0 (x t) (y t) * v t := by
  intro t ht hlo hhalf
  have h := theoremA_part1 hb hb1 (mul_pos hb he) hq hx hy hx01 hy01 hx0 hy0
    hlaunch t ht hlo hhalf
  exact h.trans_le (le_mul_of_one_le_right (zero_lt_one.trans h).le (hv t ht))

/-- **Launch and post-launch corollary.** Combining both regimes gives an actual
crossover. Its multiple is strictly between one and `m₁`, even if launch ends
at exactly the midpoint. Existence of a time reaching `m₁` is proved, not assumed. -/
theorem launch_crossover {lam sig q x0 : ℝ} {x y : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0)
    (hreg : 1 ≤ sig ∨ x0 ≤ smallBase lam sig) (hlaunch : x0 * launchMultiple lam sig ≤ 1 / 2) :
    ∃ r, IsFirstHalfCrossover lam x0 x y r ∧ 1 < x r / x0 ∧ x r / x0 < launchMultiple lam sig := by
  have hx0 : 0 < x0 := hxstart ▸ (hx01 0 le_rfl).1
  have hlog := (wTurn_pos hlam hlam1 hsig).trans (launchMultiple_spec hlam hlam1 hsig).1
  have hm₁ : 1 < launchMultiple lam sig := (one_lt_exp_iff.mpr hlog).trans_eq (exp_log (exp_pos _))
  obtain ⟨T, hT, he⟩ := adoption_reaches_half_window hq hsig hx hx01 hxstart
    (lt_mul_of_one_lt_right hx0 hm₁) hlaunch
  have hhalf : x T ≤ 1 / 2 := he ▸ hlaunch
  have hspend := theoremA_part1 hlam hlam1 hsig hq hx hy hx01 hy01 hxstart hystart hlaunch
    T hT.le he.ge hhalf
  rcases theoremA_part2 hlam hlam1 hsig hq hx hy hx01 hy01 hxstart hystart hreg with h | ⟨r, hr⟩
  · exact ((h T hT hhalf).not_gt hspend).elim
  · have hr0 := hr.1
    have hr1 := hr.2.2.1
    have hbefore := hr.2.2.2.1
    have hrT : r < T := by
      rcases lt_trichotomy r T with h | h | h
      · exact h
      · exact (hspend.ne' (h ▸ hr1)).elim
      · exact ((hbefore T hT h).not_gt hspend).elim
    have hmono := adoption_strictMonoOn hq hx0 hx hx01
    refine ⟨r, hr, (one_lt_div hx0).mpr ?_, (div_lt_iff₀ hx0).mpr ?_⟩
    · rw [← hxstart]
      exact hmono (show (0 : ℝ) ≤ 0 from le_rfl) hr0.le hr0
    · simpa only [he, mul_comm (launchMultiple lam sig) x0] using hmono hr0.le hT.le hrT

#print axioms theoremA_flatUsage_window
#print axioms FlatUsage.compare_at_share
#print axioms FlatUsage.theoremU_flatUsage_window
#print axioms theoremA_part1
#print axioms theoremA_part1_modelA
#print axioms theoremA_part2
#print axioms launch_crossover
#print axioms theoremA_part3_bounds
#print axioms eventually_firstCrossover
#print axioms theoremA_part3
#print axioms theoremA_part3_bound_limits
#print axioms upperBound_atTop_of_late_crossover
#print axioms proposition1_log_spendingRatio
#print axioms proposition1_spendingRatio_gt_one_iff
#print axioms proposition2_logPrice_eq
#print axioms proposition2_reduction
#print axioms proposition2_beta_lt_one_iff
#print axioms proposition2_beta_lt_one_of_le_half
#print axioms proposition2_from_modelA
#print axioms thresholdB_spec
#print axioms thresholdB_le_closedForm
#print axioms usageRate_le_barrier
#print axioms logOddsGap_ge_bound
#print axioms theoremB_strict
#print axioms theoremB
#print axioms natural_path_satisfies_theoremB

end Jevons
