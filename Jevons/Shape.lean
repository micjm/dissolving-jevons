import Jevons.Basic

/-! # Shape of the growth-phase ratio and the launch threshold

All arguments are in the coordinate `w = log m`. Both root existence proofs use the
same crossing argument: on the increasing branch `hw` crosses a continuous antitone
target if it starts below the target at the turning point.
-/

namespace Jevons

open Real Set Filter

theorem hw_zero (lam sig : ℝ) : hw lam sig 0 = 0 := by
  simp [hw]

/-- `hw` has derivative `1 - lam - exp (-sig * w)`. -/
theorem hasDerivAt_hw (lam sig w : ℝ) (hsig : sig ≠ 0) :
    HasDerivAt (hw lam sig) (1 - lam - exp (-sig * w)) w := by
  have he := ((hasDerivAt_id w).const_mul (-sig)).exp
  have hd := ((hasDerivAt_id w).const_mul (1 - lam)).sub
    (((hasDerivAt_const w (1 : ℝ)).sub he).div_const sig)
  convert hd using 1
  simp only [id_eq, mul_one]
  field_simp [hsig]
  ring

private theorem continuous_hw (lam sig : ℝ) : Continuous (hw lam sig) := by
  unfold hw
  fun_prop

theorem wTurn_pos {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    0 < wTurn lam sig :=
  div_pos (neg_pos.mpr (log_neg (sub_pos.mpr hlam1) (by linarith))) hsig

private theorem exp_at_turn {lam sig : ℝ} (hlam1 : lam < 1) (hsig : 0 < sig) :
    exp (-sig * wTurn lam sig) = 1 - lam := by
  have h : -sig * wTurn lam sig = log (1 - lam) := by
    unfold wTurn
    field_simp [hsig.ne']
  rw [h, exp_log (sub_pos.mpr hlam1)]

/-- `hw` is strictly decreasing up to the turning point. -/
theorem hw_strictAntiOn {lam sig : ℝ} (_hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    StrictAntiOn (hw lam sig) (Icc 0 (wTurn lam sig)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_hw lam sig).continuousOn ?_
  intro w hw'
  rw [interior_Icc] at hw'
  rw [(hasDerivAt_hw _ _ _ hsig.ne').deriv, sub_neg, ← exp_at_turn hlam1 hsig]
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left hw'.2 (neg_lt_zero.mpr hsig))

/-- `hw` is strictly increasing after the turning point. -/
theorem hw_strictMonoOn {lam sig : ℝ} (_hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    StrictMonoOn (hw lam sig) (Ici (wTurn lam sig)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_hw lam sig).continuousOn ?_
  intro w hw'
  rw [interior_Ici] at hw'
  rw [(hasDerivAt_hw _ _ _ hsig.ne').deriv, sub_pos, ← exp_at_turn hlam1 hsig]
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left hw' (neg_lt_zero.mpr hsig))

/-- The subtracted term is bounded above by `1 / sig`, so the linear term prevails. -/
theorem hw_tendsto_atTop {lam sig : ℝ} (hlam1 : lam < 1) (hsig : 0 < sig) :
    Tendsto (hw lam sig) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨(b + 1 / sig) / (1 - lam), ?_⟩
  intro w hw'
  have h₁ := (div_le_iff₀ (sub_pos.mpr hlam1)).mp hw'
  have h₂ : (1 - exp (-sig * w)) / sig ≤ 1 / sig :=
    div_le_div_of_nonneg_right (by linarith [exp_pos (-sig * w)]) hsig.le
  unfold hw
  linarith [show w * (1 - lam) = (1 - lam) * w by ring]

private theorem hw_neg_before_turn {lam sig w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hsig : 0 < sig) (hpos : 0 < w) (hle : w ≤ wTurn lam sig) : hw lam sig w < 0 := by
  have h := hw_strictAntiOn hlam hlam1 hsig ⟨le_rfl, hpos.le.trans hle⟩ ⟨hpos.le, hle⟩ hpos
  simpa only [hw_zero] using h

private theorem exists_unique_crossing {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hsig : 0 < sig) {g : ℝ → ℝ} (hc : Continuous g) (hg : Antitone g)
    (hstart : hw lam sig (wTurn lam sig) < g (wTurn lam sig)) :
    ∃! w : ℝ, wTurn lam sig < w ∧ hw lam sig w = g w := by
  let a := wTurn lam sig
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hw_tendsto_atTop hlam1 hsig) (g a)
  let b := max a N
  have hab : a ≤ b := le_max_left ..
  have hstop : g b ≤ hw lam sig b := (hg hab).trans (hN b (le_max_right ..))
  have hs : IsPreconnected (Ici a) := isPreconnected_Ici
  obtain ⟨u, hu, heq⟩ := hs.intermediate_value₂ (self_mem_Ici : a ∈ Ici a)
    (hab : b ∈ Ici a) (continuous_hw lam sig).continuousOn hc.continuousOn hstart.le hstop
  have hau : a < u := by
    refine lt_of_le_of_ne hu fun h => ?_
    have ha : hw lam sig a ≠ g a := hstart.ne
    exact ha (h.symm ▸ heq)
  refine ⟨u, ⟨hau, heq⟩, ?_⟩
  rintro v ⟨hav, hv⟩
  have hm := hw_strictMonoOn hlam hlam1 hsig
  rcases lt_trichotomy v u with h | h | h
  · have hlt := hm hav.le hau.le h
    rw [hv, heq] at hlt
    exact (hlt.not_ge (hg h.le)).elim
  · exact h
  · have hlt := hm hau.le hav.le h
    rw [hv, heq] at hlt
    exact (hlt.not_ge (hg h.le)).elim

/-- There is exactly one root beyond the turning point. -/
theorem exists_unique_root {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    ∃! ws : ℝ, wTurn lam sig < ws ∧ hw lam sig ws = 0 :=
  exists_unique_crossing (g := fun _ => 0) hlam hlam1 hsig continuous_const antitone_const
    (hw_neg_before_turn hlam hlam1 hsig (wTurn_pos hlam hlam1 hsig) le_rfl)

/-- `hw` is negative between zero and its positive root. -/
theorem hw_neg_of_lt_root {lam sig ws w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig)
    (hws : wTurn lam sig < ws) (hroot : hw lam sig ws = 0) (hw0 : 0 < w) (hlt : w < ws) :
    hw lam sig w < 0 := by
  rcases le_total w (wTurn lam sig) with h | h
  · exact hw_neg_before_turn hlam hlam1 hsig hw0 h
  · rw [← hroot]
    exact hw_strictMonoOn hlam hlam1 hsig h hws.le hlt

/-- `hw` is positive after its positive root. -/
theorem hw_pos_of_gt_root {lam sig ws w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig)
    (hws : wTurn lam sig < ws) (hroot : hw lam sig ws = 0) (hgt : ws < w) :
    0 < hw lam sig w := by
  rw [← hroot]
  exact hw_strictMonoOn hlam hlam1 hsig hws.le (hws.trans hgt).le hgt

private theorem threshold_target_antitone {lam sig : ℝ} (hlam1 : lam < 1) (hsig : 0 < sig) :
    Antitone (fun w : ℝ => log 2 * exp (-sig * (1 - lam) * w)) := by
  intro u v huv
  apply mul_le_mul_of_nonneg_left _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsig.le) (sub_nonneg.mpr hlam1.le)))

/-- Characterization of the launch threshold `w₁ = log m₁`. -/
theorem exists_unique_threshold {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    ∃! w₁ : ℝ, wTurn lam sig < w₁ ∧ hw lam sig w₁ = log 2 * exp (-sig * (1 - lam) * w₁) := by
  apply exists_unique_crossing (g := fun w => log 2 * exp (-sig * (1 - lam) * w))
    hlam hlam1 hsig (by fun_prop) (threshold_target_antitone hlam1 hsig)
  exact (hw_neg_before_turn hlam hlam1 hsig (wTurn_pos hlam hlam1 hsig) le_rfl).trans
    (mul_pos (log_pos (by norm_num)) (exp_pos _))

/-- The launch threshold is strictly later than the growth-phase root. -/
theorem root_lt_threshold {lam sig ws w₁ : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig)
    (hws : wTurn lam sig < ws) (hroot : hw lam sig ws = 0) (hw₁ : wTurn lam sig < w₁)
    (heq : hw lam sig w₁ = log 2 * exp (-sig * (1 - lam) * w₁)) : ws < w₁ := by
  by_contra! h
  have hle := (hw_strictMonoOn hlam hlam1 hsig).monotoneOn hw₁.le hws.le h
  rw [heq, hroot] at hle
  exact (mul_pos (log_pos (by norm_num : (1 : ℝ) < 2)) (exp_pos _)).not_ge hle

/-- The threshold comparison persists throughout the later increasing branch. -/
theorem threshold_le_hw {lam sig w₁ w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig)
    (hw₁ : wTurn lam sig < w₁)
    (heq : hw lam sig w₁ = log 2 * exp (-sig * (1 - lam) * w₁)) (hle : w₁ ≤ w) :
    log 2 * exp (-sig * (1 - lam) * w) ≤ hw lam sig w := by
  calc
    _ ≤ log 2 * exp (-sig * (1 - lam) * w₁) := threshold_target_antitone hlam1 hsig hle
    _ = hw lam sig w₁ := heq.symm
    _ ≤ _ := (hw_strictMonoOn hlam hlam1 hsig).monotoneOn hw₁.le (hw₁.le.trans hle) hle

end Jevons
