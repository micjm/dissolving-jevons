import Jevons.LaunchRoot
import Jevons.LaunchBounds
import Jevons.BoundLimits

/-! # Theorem A, Part 3: the first crossover multiple tends to the growth-phase root

Testing two *fixed* multiples suffices: the corrections there vanish, and for
small positive bases Part 2 gives a single crossing between the tests. No
regularity of a hitting time or solution with respect to the base is used. -/

namespace Jevons

open Real Set Filter
open scoped Topology

section Limit

variable {lam sig q : ℝ} {x y : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (paths : ∀ᶠ a in 𝓝[>] (0 : ℝ), ModelAPath sig q a (x a) (y a))

include hlam hlam1 hsig hq paths

/-- At any fixed test multiple `M > 1` off the growth-phase root, a small-base
path reaches `a*M` by half adoption with the sign predicted by `hw(log M)`. -/
private theorem eventually_test_multiple {M : ℝ} (hM : 1 < M) (hne : hw lam sig (log M) ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ t, 0 < t ∧ x a t = a * M ∧ x a t ≤ 1 / 2 ∧
      (hw lam sig (log M) < 0 → spendingRatio lam a (x a t) (y a t) < 1) ∧
      (0 < hw lam sig (log M) → 1 < spendingRatio lam a (x a t) (y a t)) := by
  have hp : 0 < M := zero_lt_one.trans hM
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htarget : ∀ᶠ a in 𝓝[>] (0 : ℝ), a * M < 1 / 2 := by
    apply (show Tendsto (fun a : ℝ => a * M) (𝓝[>] 0) (𝓝 0) by simpa using ha.mul_const M).eventually_lt_const
    norm_num
  obtain ⟨hL, hU⟩ := tendsto_part3Bounds (m := fun _ => M) lam sig hp ha tendsto_const_nhds
  have herr := abs_pos.mpr hne
  filter_upwards [paths, htarget, hL.eventually_const_lt (neg_lt_zero.mpr herr),
    hU.eventually_lt_const herr] with a p hhalf hL' hU'
  have ha0 : 0 < a := p.xstart ▸ (p.xrange 0 le_rfl).1
  obtain ⟨t, ht, hxt⟩ := adoption_reaches_half_window hq hsig p.learning p.xrange p.xstart
    (lt_mul_of_one_lt_right ha0 hM) hhalf.le
  have hm : x a t / a = M := by rw [hxt, mul_div_cancel_left₀ _ ha0.ne']
  have hb := crossGap_bounds hlam hlam1 hsig hq p.learning p.frozen p.xrange p.yrange p.xstart p.ystart t ht.le
  dsimp only at hb
  rw [hm] at hb
  have hxa : a ≤ x a t := hxt ▸ (lt_mul_of_one_lt_right ha0 hM).le
  have hz := crossShare_lt_one hlam.le ha0 hxa (p.xrange t ht.le).2
  refine ⟨t, ht, hxt, hxt ▸ hhalf.le, ?_, ?_⟩
  · intro hneg
    apply (crossGap_neg_iff ha0 (p.xrange t ht.le).1 hz (p.yrange t ht.le).1 (p.yrange t ht.le).2).mp
    rw [abs_of_neg hneg, neg_neg] at hL'
    linarith only [hb.1, hL']
  · intro hpos
    apply (crossGap_pos_iff ha0 (p.xrange t ht.le).1 hz (p.yrange t ht.le).1 (p.yrange t ht.le).2).mp
    rw [abs_of_pos hpos] at hU'
    have hb' := hb.2
    rw [hxt] at hb'
    rw [hxt]
    linarith only [hb', hU']

/-- For all sufficiently small positive launch bases the infimum used in the
limit is attained and is the unique positive-time crossover in the first half. -/
theorem eventually_firstCrossover : ∀ᶠ a in 𝓝[>] (0 : ℝ),
    IsFirstHalfCrossover lam a (x a) (y a) (firstCrossoverTime lam a (x a) (y a)) := by
  let M := growthMultiple lam sig + 1
  have hs := one_lt_growthMultiple hlam hlam1 hsig
  have hM : growthMultiple lam sig < M := by dsimp [M]; linarith
  have spec := growthMultiple_spec hlam hlam1 hsig
  have hpos := hw_pos_of_gt_root hlam hlam1 hsig spec.1 spec.2 (log_lt_log (exp_pos _) hM)
  have hprobe := eventually_test_multiple hlam hlam1 hsig hq paths (hs.trans hM) hpos.ne'
  have hsmall : 0 < smallBase lam sig := mul_pos (div_pos hsig (by linarith))
    (rpow_pos_of_pos (div_pos (sub_pos.mpr hlam1) (by norm_num)) _)
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [paths, hprobe, ha.eventually_lt_const hsmall] with a p test hbase
  obtain ⟨t, ht, _, hh, _, hgt⟩ := test
  rcases theoremA_part2 hlam hlam1 hsig hq p.learning p.frozen p.xrange p.yrange p.xstart p.ystart
      (Or.inr hbase.le) with h | ⟨r, hr⟩
  · exact ((h t ht hh).not_gt (hgt hpos)).elim
  · rwa [firstCrossoverTime_eq hr]

/-- **Theorem A, Part 3 (launch length).** With fixed exponents, the actual first
positive-time crossover multiple converges to `m*` as the launch share tends to
zero from the right. Existence/selection of crossover times is not a hypothesis. -/
theorem theoremA_part3 : Tendsto (fun a => firstCrossoverMultiple lam a (x a) (y a))
    (𝓝[>] (0 : ℝ)) (𝓝 (growthMultiple lam sig)) := by
  have hfirst := eventually_firstCrossover hlam hlam1 hsig hq paths
  have hs := one_lt_growthMultiple hlam hlam1 hsig
  have spec := growthMultiple_spec hlam hlam1 hsig
  apply tendsto_order.mpr
  constructor
  · intro A hA
    obtain ⟨M, hM, hMs⟩ := exists_between (max_lt hs hA)
    have hm := (le_max_left _ _).trans_lt hM
    have hneg := hw_neg_of_lt_root hlam hlam1 hsig spec.1 spec.2 (log_pos hm)
      (log_lt_log (zero_lt_one.trans hm) hMs)
    filter_upwards [paths, hfirst, eventually_test_multiple hlam hlam1 hsig hq paths hm hneg.ne]
      with a p hr probe
    obtain ⟨t, ht, hxt, hh, hlt, _⟩ := probe
    have ha : 0 < a := p.xstart ▸ (p.xrange 0 le_rfl).1
    have htr : t < firstCrossoverTime lam a (x a) (y a) := by
      rcases lt_trichotomy t (firstCrossoverTime lam a (x a) (y a)) with h | h | h
      · exact h
      · exact ((hlt hneg).ne (h ▸ hr.2.2.1)).elim
      · exact ((hlt hneg).not_gt (hr.2.2.2.2.1 t h hh)).elim
    apply ((le_max_right _ _).trans_lt hM).trans
    apply (lt_div_iff₀ ha).mpr
    simpa only [hxt, mul_comm M a] using adoption_strictMonoOn hq ha p.learning p.xrange ht.le hr.1.le htr
  · intro B hB
    obtain ⟨M, hsM, hMB⟩ := exists_between hB
    have hm := hs.trans hsM
    have hpos := hw_pos_of_gt_root hlam hlam1 hsig spec.1 spec.2 (log_lt_log (exp_pos _) hsM)
    filter_upwards [paths, hfirst, eventually_test_multiple hlam hlam1 hsig hq paths hm hpos.ne']
      with a p hr probe
    obtain ⟨t, ht, hxt, _, _, hgt⟩ := probe
    have ha : 0 < a := p.xstart ▸ (p.xrange 0 le_rfl).1
    have hrt : firstCrossoverTime lam a (x a) (y a) < t := by
      rcases lt_trichotomy (firstCrossoverTime lam a (x a) (y a)) t with h | h | h
      · exact h
      · exact ((hgt hpos).ne' (h ▸ hr.2.2.1)).elim
      · exact ((hr.2.2.2.1 t ht h).not_gt (hgt hpos)).elim
    apply lt_trans _ hMB
    apply (div_lt_iff₀ ha).mpr
    simpa only [hxt, mul_comm M a] using adoption_strictMonoOn hq ha p.learning p.xrange hr.1.le ht.le hrt

/-- For any selection of positive-time first-half crossovers, both literal bounds
in Part 3 tend to zero. Such a selection exists eventually (`eventually_firstCrossover`);
the selector need not have any regularity as a function of `a`. -/
theorem theoremA_part3_bound_limits {r : ℝ → ℝ}
    (hr : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < r a ∧ x a (r a) ≤ 1 / 2 ∧
      spendingRatio lam a (x a (r a)) (y a (r a)) = 1) :
    let m := fun a => x a (r a) / a
    let z := fun a => a * m a ^ (1 - lam)
    Tendsto (fun a => -log ((1 - a) / (1 - z a))) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun a => m a ^ (-sig * (1 - lam)) * log ((1 - z a) / (1 - x a (r a))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  have hm : Tendsto (fun a => x a (r a) / a) (𝓝[>] (0 : ℝ)) (𝓝 (growthMultiple lam sig)) := by
    apply (theoremA_part3 hlam hlam1 hsig hq paths).congr'
    filter_upwards [hr, eventually_firstCrossover hlam hlam1 hsig hq paths] with a h f
    rw [f.2.2.2.2.2 (r a) h.1 h.2.1 h.2.2]
    rfl
  obtain ⟨hL, hU⟩ := tendsto_part3Bounds lam sig (exp_pos _) (show Tendsto (fun a : ℝ => a)
    (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds) hm
  refine ⟨hL, hU.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [mul_div_cancel₀ _ ha.ne']

/-- Scope check: for a family of crossovers at or beyond the midpoint the *upper*
bound instead diverges. This is conditional on selecting such crossovers; the
launch theorem does not assert their existence. -/
theorem upperBound_atTop_of_late_crossover {r : ℝ → ℝ}
    (hr : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ r a ∧ 1 / 2 ≤ x a (r a) ∧
      spendingRatio lam a (x a (r a)) (y a (r a)) = 1) :
    let m := fun a => x a (r a) / a
    Tendsto (fun a => m a ^ (-sig * (1 - lam)) *
      log ((1 - a * m a ^ (1 - lam)) / (1 - x a (r a)))) (𝓝[>] (0 : ℝ)) atTop := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun a => x a (r a) / a) (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro K
    have hzero : Tendsto (fun a : ℝ => a * K) (𝓝[>] 0) (𝓝 0) := by simpa using ha.mul_const K
    filter_upwards [hr, paths, hzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with a h p hk
    have ha0 : 0 < a := p.xstart ▸ (p.xrange 0 le_rfl).1
    exact (le_div_iff₀ ha0).mpr (by simpa [mul_comm] using hk.le.trans h.2.1)
  have hh := (hw_tendsto_atTop hlam1 hsig).comp (tendsto_log_atTop.comp hm)
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [(tendsto_atTop.mp hh B), paths, hr] with a h p hc
  exact h.trans (theoremA_part3_bounds hlam hlam1 hsig hq p.learning p.frozen p.xrange p.yrange
    p.xstart p.ystart (r a) hc.1 hc.2.2).2

end Limit

end Jevons
