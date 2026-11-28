import Jevons.Shape

/-! # Threshold function for Theorem B (§4.3)

We define `kappaB`, `phiB`, and `thresholdB` for Model U, express `phiB` as a positive
multiple of `hw` with effective loss exponent `kappaB b epsU * (1 - epsU) ∈ (0, 1)`,
and establish existence, uniqueness, monotonicity equivalence, and the closed-form
upper bound for `thresholdB`.
-/

namespace Jevons

open Real Set Filter

/-- Effective learning parameter `κ = b / (1 - b * ε_u)` in Theorem B (§4.3). -/
noncomputable def kappaB (b epsU : ℝ) : ℝ := b / (1 - b * epsU)

/-- Comparison function `Φ(L)` in Theorem B (§4.3). -/
noncomputable def phiB (b epsU epsS L : ℝ) : ℝ :=
  (1 / kappaB b epsU) * (L - (1 - Real.exp (-epsS * L)) / epsS) - (1 - epsU) * L

/-- Threshold `L*`, the largest root of `Φ(L) = log 2`, in Theorem B (§4.3). -/
noncomputable def thresholdB (b epsU epsS : ℝ) : ℝ :=
  sSup {L | phiB b epsU epsS L = Real.log 2}

private theorem one_sub_mul_pos {b epsU : ℝ} (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) :
    0 < 1 - b * epsU := by
  nlinarith

theorem kappaB_pos {b epsU : ℝ} (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) :
    0 < kappaB b epsU :=
  div_pos hb (one_sub_mul_pos hb hb1 heu1)

private theorem effLam_pos {b epsU : ℝ} (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) :
    0 < kappaB b epsU * (1 - epsU) :=
  mul_pos (kappaB_pos hb hb1 heu1) (sub_pos.mpr heu1)

private theorem effLam_lt_one {b epsU : ℝ} (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) :
    kappaB b epsU * (1 - epsU) < 1 := by
  have hden : 0 < 1 - b * epsU := one_sub_mul_pos hb hb1 heu1
  unfold kappaB
  rw [div_mul_eq_mul_div, div_lt_one hden]
  linarith

theorem phiB_zero (b epsU epsS : ℝ) : phiB b epsU epsS 0 = 0 := by
  simp [phiB]

/-- Expresses `phiB` as a positive scaling of `hw` with effective loss exponent
`kappaB b epsU * (1 - epsU)`. -/
theorem phiB_eq_hw {b epsU epsS L : ℝ} (hb : b ≠ 0) (hden : 1 - b * epsU ≠ 0) :
    phiB b epsU epsS L = (1 / kappaB b epsU) * hw (kappaB b epsU * (1 - epsU)) epsS L := by
  have hk : kappaB b epsU ≠ 0 := div_ne_zero hb hden
  unfold phiB hw
  field_simp [hk]
  ring

private theorem hw_nonpos_before_turn {lam sig w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hsig : 0 < sig) (hw0 : 0 ≤ w) (hle : w ≤ wTurn lam sig) : hw lam sig w ≤ 0 := by
  have h := (hw_strictAntiOn hlam hlam1 hsig).antitoneOn
    ⟨le_rfl, (wTurn_pos hlam hlam1 hsig).le⟩ ⟨hw0, hle⟩ hw0
  simpa only [hw_zero] using h

private theorem wTurn_lt_of_pos_hw {lam sig w : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hsig : 0 < sig) (hw0 : 0 ≤ w) (hpos : 0 < hw lam sig w) : wTurn lam sig < w := by
  by_contra! hle
  exact hpos.not_ge (hw_nonpos_before_turn hlam hlam1 hsig hw0 hle)

/-- There is a unique positive root of `phiB b epsU epsS L = log 2`. -/
theorem exists_unique_pos_root_phiB {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    ∃! L, 0 < L ∧ phiB b epsU epsS L = Real.log 2 := by
  have hden : 0 < 1 - b * epsU := one_sub_mul_pos hb hb1 heu1
  have hk : 0 < kappaB b epsU := kappaB_pos hb hb1 heu1
  let lam' := kappaB b epsU * (1 - epsU)
  have hlam : 0 < lam' := effLam_pos hb hb1 heu1
  have hlam1 : lam' < 1 := effLam_lt_one hb hb1 heu1
  have hlog2 : 0 < Real.log 2 := log_pos (by norm_num)
  let c := kappaB b epsU * Real.log 2
  have hc : 0 < c := mul_pos hk hlog2
  have hiff : ∀ L, phiB b epsU epsS L = Real.log 2 ↔ hw lam' epsS L = c := by
    intro L
    rw [phiB_eq_hw hb.ne' hden.ne', one_div, inv_mul_eq_iff_eq_mul₀ hk.ne']
  let a := wTurn lam' epsS
  have ha_pos : 0 < a := wTurn_pos hlam hlam1 hes
  have hstart : hw lam' epsS a < c :=
    (hw_nonpos_before_turn hlam hlam1 hes ha_pos.le le_rfl).trans_lt hc
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hw_tendsto_atTop hlam1 hes) c
  let u := max a N
  have hau : a ≤ u := le_max_left ..
  have hstop : c ≤ hw lam' epsS u := hN u (le_max_right ..)
  have hcont : Continuous (hw lam' epsS) := by
    unfold hw
    fun_prop
  obtain ⟨Lstar, hLstar_mem, hLstar_eq⟩ :=
    isPreconnected_Ici.intermediate_value₂ (self_mem_Ici : a ∈ Ici a) (hau : u ∈ Ici a)
      hcont.continuousOn continuousOn_const hstart.le hstop
  have haLstar : a < Lstar := lt_of_le_of_ne hLstar_mem fun h => hstart.ne (h ▸ hLstar_eq)
  refine ⟨Lstar, ⟨ha_pos.trans haLstar, (hiff Lstar).mpr hLstar_eq⟩, ?_⟩
  rintro L ⟨hLpos, hLeq⟩
  have hLhw : hw lam' epsS L = c := (hiff L).mp hLeq
  have haL : a < L := wTurn_lt_of_pos_hw hlam hlam1 hes hLpos.le (hLhw ▸ hc)
  have hmono := hw_strictMonoOn hlam hlam1 hes
  rcases lt_trichotomy L Lstar with h | h | h
  · exact ((hmono haL.le haLstar.le h).ne (hLhw.trans hLstar_eq.symm)).elim
  · exact h
  · exact ((hmono haLstar.le haL.le h).ne (hLstar_eq.trans hLhw.symm)).elim

/-- `thresholdB b epsU epsS` is positive and is the greatest root of `phiB b epsU epsS L = log 2`. -/
theorem thresholdB_spec {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    0 < thresholdB b epsU epsS ∧
      IsGreatest {L | phiB b epsU epsS L = Real.log 2} (thresholdB b epsU epsS) := by
  obtain ⟨Lstar, ⟨hLpos, hLeq⟩, huniq⟩ := exists_unique_pos_root_phiB hb hb1 heu1 hes
  have hgreat : IsGreatest {L | phiB b epsU epsS L = Real.log 2} Lstar := by
    refine ⟨hLeq, ?_⟩
    intro L hL
    rcases le_or_gt L 0 with hle | hgt
    · exact hle.trans hLpos.le
    · exact (huniq L ⟨hgt, hL⟩).le
  have hsup : thresholdB b epsU epsS = Lstar := hgreat.csSup_eq
  rw [hsup]
  exact ⟨hLpos, hgreat⟩

/-- `thresholdB b epsU epsS` is characterized as the unique positive root of `phiB = log 2`. -/
theorem thresholdB_eq_iff {b epsU epsS L : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    0 < L ∧ phiB b epsU epsS L = Real.log 2 ↔ L = thresholdB b epsU epsS := by
  have hspec := thresholdB_spec hb hb1 heu1 hes
  constructor
  · intro hL
    exact (exists_unique_pos_root_phiB hb hb1 heu1 hes).unique hL ⟨hspec.1, hspec.2.1⟩
  · rintro rfl
    exact ⟨hspec.1, hspec.2.1⟩

/-- For nonnegative `L`, `log 2 ≤ phiB b epsU epsS L` holds iff `thresholdB b epsU epsS ≤ L`. -/
theorem log_two_le_phiB_iff {b epsU epsS L : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hL : 0 ≤ L) :
    Real.log 2 ≤ phiB b epsU epsS L ↔ thresholdB b epsU epsS ≤ L := by
  have hden : 0 < 1 - b * epsU := one_sub_mul_pos hb hb1 heu1
  have hk : 0 < kappaB b epsU := kappaB_pos hb hb1 heu1
  have hinvk : 0 < 1 / kappaB b epsU := one_div_pos.mpr hk
  let lam' := kappaB b epsU * (1 - epsU)
  have hlam : 0 < lam' := effLam_pos hb hb1 heu1
  have hlam1 : lam' < 1 := effLam_lt_one hb hb1 heu1
  have hlog2 : 0 < Real.log 2 := log_pos (by norm_num)
  have hspec := thresholdB_spec hb hb1 heu1 hes
  let Lstar := thresholdB b epsU epsS
  have hLstar_hw : 0 < hw lam' epsS Lstar := by
    have h1 : (1 / kappaB b epsU) * hw lam' epsS Lstar = Real.log 2 := by
      rw [← phiB_eq_hw hb.ne' hden.ne']
      exact hspec.2.1
    nlinarith
  have hturn_lt_Lstar : wTurn lam' epsS < Lstar :=
    wTurn_lt_of_pos_hw hlam hlam1 hes hspec.1.le hLstar_hw
  have hmono := hw_strictMonoOn hlam hlam1 hes
  constructor
  · intro hle
    have hL_hw : 0 < hw lam' epsS L := by
      have h1 : Real.log 2 ≤ (1 / kappaB b epsU) * hw lam' epsS L := by
        rwa [← phiB_eq_hw hb.ne' hden.ne']
      nlinarith
    have hturn_lt_L : wTurn lam' epsS < L :=
      wTurn_lt_of_pos_hw hlam hlam1 hes hL hL_hw
    by_contra! hlt
    have hhw_lt : hw lam' epsS L < hw lam' epsS Lstar :=
      hmono hturn_lt_L.le hturn_lt_Lstar.le hlt
    have hphi_lt : phiB b epsU epsS L < phiB b epsU epsS Lstar := by
      rw [phiB_eq_hw hb.ne' hden.ne', phiB_eq_hw hb.ne' hden.ne']
      exact mul_lt_mul_of_pos_left hhw_lt hinvk
    exact hphi_lt.not_ge (hspec.2.1.symm ▸ hle)
  · intro hle
    have hhw_le : hw lam' epsS Lstar ≤ hw lam' epsS L :=
      hmono.monotoneOn hturn_lt_Lstar.le (hturn_lt_Lstar.le.trans hle) hle
    calc
      Real.log 2 = phiB b epsU epsS Lstar := hspec.2.1.symm
      _ = (1 / kappaB b epsU) * hw lam' epsS Lstar := phiB_eq_hw hb.ne' hden.ne'
      _ ≤ (1 / kappaB b epsU) * hw lam' epsS L := mul_le_mul_of_nonneg_left hhw_le hinvk.le
      _ = phiB b epsU epsS L := (phiB_eq_hw hb.ne' hden.ne').symm

/-- Strict closed-form upper bound on `thresholdB` from §4.3. -/
theorem thresholdB_lt_closedForm {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    thresholdB b epsU epsS < ((1 - b * epsU) / epsS + b * Real.log 2) / (1 - b) := by
  have hden : 0 < 1 - b * epsU := one_sub_mul_pos hb hb1 heu1
  have hroot : phiB b epsU epsS (thresholdB b epsU epsS) = Real.log 2 :=
    (thresholdB_spec hb hb1 heu1 hes).2.1
  have hrel :
      (1 - b) * thresholdB b epsU epsS =
        (1 - b * epsU) * (1 - Real.exp (-epsS * thresholdB b epsU epsS)) / epsS + b * Real.log 2 := by
    have h1 := hroot
    unfold phiB kappaB at h1
    field_simp [hb.ne', hden.ne', hes.ne'] at h1 ⊢
    linarith
  rw [lt_div_iff₀ (sub_pos.mpr hb1), mul_comm, hrel]
  have hexp : 0 < Real.exp (-epsS * thresholdB b epsU epsS) := exp_pos _
  have hfrac :
      (1 - b * epsU) * (1 - Real.exp (-epsS * thresholdB b epsU epsS)) / epsS <
        (1 - b * epsU) / epsS := by
    apply div_lt_div_of_pos_right _ hes
    nlinarith
  linarith

/-- Non-strict closed-form upper bound on `thresholdB` from §4.3. -/
theorem thresholdB_le_closedForm {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    thresholdB b epsU epsS ≤ ((1 - b * epsU) / epsS + b * Real.log 2) / (1 - b) :=
  (thresholdB_lt_closedForm hb hb1 heu1 hes).le

end Jevons
