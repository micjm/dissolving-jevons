import Jevons.LaunchRoot

/-! # Growth-phase special cases: Propositions 1 and 2

Dropping the saturation factors `(1 - x)` and `(1 - y)` yields the exact growth-phase
laws of §§3.5 and 4.2 on any finite interval `[0, T]` where the positive trajectories solve
these equations. No global positive solution is assumed.

1. **Proposition 1 (unsaturated Model A).** The log spending ratio equals `hw lam sig (log (x / x0))`
   throughout the interval, so `spendingRatio > 1` holds if and only if `x / x0 > m*`.
2. **Proposition 2 (unsaturated Model U on the natural path).** Starting at `Q₀ = naturalQ0`,
   the log price decline `L = b * log (Q / Q₀)` satisfies `L = β * log (x / x0)` identically
   with `β = naturalBeta`, reducing unsaturated Model U exactly to unsaturated Model A,
   and conversely any unsaturated Model A trajectory generates an unsaturated Model U trajectory.
-/

namespace Jevons

open Real Set

/-! ### Proposition 1: unsaturated Model A -/

/-- Frozen-price exponential law in the unsaturated growth phase: `log (y t / x0) = q * t`. -/
private theorem unsaturated_frozen_log {q x0 : ℝ} {y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (q * y t) t)
    (hypos : ∀ t ∈ Icc 0 T, 0 < y t) (hystart : y 0 = x0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : log (y t / x0) = q * t := by
  have hx0 : 0 < x0 := hystart ▸ hypos 0 (left_mem_Icc.mpr hT)
  let F := fun s => log (y s / x0) - q * s
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F 0 s := by
    have hys := hypos s hs
    have hlog := ((hy s hs).div_const x0).log (div_pos hys hx0).ne'
    have hsub := hlog.sub ((hasDerivAt_id s).const_mul q)
    convert hsub using 1
    dsimp
    field_simp [hys.ne', hx0.ne']
    ring
  have hc : ContinuousOn F (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht
  have h0 : F 0 = 0 := by simp [F, hystart, div_self hx0.ne']
  rw [h0] at he
  exact sub_eq_zero.mp he

/-- Unsaturated time identity: `q * t = (1 - exp (-sig * log (x t / x0))) / sig`. -/
private theorem unsaturated_time_identity {sig q x0 : ℝ} {x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsig : 0 < sig) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * (x t / x0) ^ sig) t)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hxstart : x 0 = x0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    q * t = (1 - exp (-sig * log (x t / x0))) / sig := by
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  let F := fun s => q * s - (1 - exp (-sig * log (x s / x0))) / sig
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F 0 s := by
    have hxs := hxpos s hs
    have hm := div_pos hxs hx0
    have hw := ((hx s hs).div_const x0).log hm.ne'
    have hsub := ((hasDerivAt_id s).const_mul q).sub
      ((((hw.const_mul (-sig)).exp.const_sub 1).div_const sig))
    convert hsub using 1
    dsimp
    rw [rpow_def_of_pos hm, mul_comm (log _) sig, neg_mul, exp_neg]
    field_simp [hxs.ne', hx0.ne', hsig.ne', exp_ne_zero]
    ring
  have hc : ContinuousOn F (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht
  have h0 : F 0 = 0 := by simp [F, hxstart, div_self hx0.ne']
  rw [h0] at he
  exact sub_eq_zero.mp he

/-- **Proposition 1 (log identity).** In unsaturated Model A, the log spending ratio
equals `hw lam sig (log (x t / x0))` identically for all `t ∈ [0, T]`. -/
theorem proposition1_log_spendingRatio {lam sig q x0 : ℝ} {x y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * (x t / x0) ^ sig) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (q * y t) t)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hypos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) :
    ∀ t ∈ Icc 0 T, log (spendingRatio lam x0 (x t) (y t)) = hw lam sig (log (x t / x0)) := by
  let _ := hq
  intro t ht
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  have hxt := hxpos t ht
  have hyt := hypos t ht
  have hm := div_pos hxt hx0
  have hylog := unsaturated_frozen_log hT hy hypos hystart ht
  have htime := unsaturated_time_identity hT hsig hx hxpos hxstart ht
  have hdiv : x t / y t = (x t / x0) / (y t / x0) := by field_simp [hx0.ne']
  rw [spendingRatio, log_mul (div_pos hxt hyt).ne' (rpow_pos_of_pos hm _).ne',
    log_rpow hm, hdiv, log_div hm.ne' (div_pos hyt hx0).ne', hylog, htime, hw]
  ring

/-- In unsaturated Model A, adoption never falls below its initial level on `[0, T]`. -/
private theorem unsaturated_x_ge_x0 {sig q x0 : ℝ} {x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hq : 0 < q) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * (x t / x0) ^ sig) t)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hxstart : x 0 = x0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x0 ≤ x t := by
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  have hmono : MonotoneOn x (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun s hs => (hx s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hx s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsT := interior_subset hs
      rw [(hx s hsT).deriv]
      exact (mul_pos (mul_pos hq (hxpos s hsT))
        (rpow_pos_of_pos (div_pos (hxpos s hsT) hx0) _)).le
  simpa only [hxstart] using hmono (left_mem_Icc.mpr hT) ht ht.1

/-- **Proposition 1 (threshold characterization).** In unsaturated Model A with `0 < lam < 1`,
spending in the learning world exceeds the frozen world if and only if `x t / x0 > m*`. -/
theorem proposition1_spendingRatio_gt_one_iff {lam sig q x0 : ℝ} {x y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * (x t / x0) ^ sig) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (q * y t) t)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hypos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) :
    ∀ t ∈ Icc 0 T, 1 < spendingRatio lam x0 (x t) (y t) ↔ growthMultiple lam sig < x t / x0 := by
  intro t ht
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  have hxt := hxpos t ht
  have hyt := hypos t ht
  have hm := div_pos hxt hx0
  have hRpos : 0 < spendingRatio lam x0 (x t) (y t) :=
    mul_pos (div_pos hxt hyt) (rpow_pos_of_pos hm _)
  have hw0 : 0 ≤ log (x t / x0) :=
    log_nonneg ((one_le_div hx0).mpr (unsaturated_x_ge_x0 hT hq hx hxpos hxstart ht))
  have hspec := growthMultiple_spec hlam hlam1 hsig
  have hmstar_pos : 0 < growthMultiple lam sig := exp_pos _
  rw [← log_pos_iff hRpos.le,
    proposition1_log_spendingRatio hT hsig hq hx hy hxpos hypos hxstart hystart t ht,
    ← log_lt_log_iff hmstar_pos hm]
  constructor
  · intro hpos
    by_contra! hle
    rcases eq_or_lt_of_le hw0 with h0 | hwpos
    · rw [← h0, hw_zero] at hpos
      exact lt_irrefl 0 hpos
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, hspec.2] at hpos
        exact lt_irrefl 0 hpos
      · exact (hw_neg_of_lt_root hlam hlam1 hsig hspec.1 hspec.2 hwpos hlt).not_gt hpos
  · intro hgt
    exact hw_pos_of_gt_root hlam hlam1 hsig hspec.1 hspec.2 hgt

/-! ### Proposition 2: unsaturated Model U on the natural path -/

/-- Natural-path starting cumulative usage `Q₀` for unsaturated Model U. -/
noncomputable def naturalQ0 (b epsU epsS q x0 : ℝ) : ℝ :=
  x0 * (1 - b * epsU + b * epsS) / q

/-- Effective learning exponent `β` on the natural path of unsaturated Model U. -/
noncomputable def naturalBeta (b epsU epsS : ℝ) : ℝ :=
  b / (1 - b * epsU + b * epsS)

private theorem naturalDenom_pos {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    0 < 1 - b * epsU + b * epsS := by
  have h1 : b * epsU < b := by simpa using mul_lt_mul_of_pos_left heu1 hb
  have h2 : 0 < b * epsS := mul_pos hb hes
  linarith

/-- **Proposition 2 (log-price reduction).** On the natural path of unsaturated Model U,
the log price decline satisfies `L t = naturalBeta b epsU epsS * log (x t / x0)` identically
for all `t ∈ [0, T]`. -/
theorem proposition2_logPrice_eq {b epsU epsS q x0 : ℝ} {x Q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hQpos : ∀ t ∈ Icc 0 T, 0 < Q t)
    (hxstart : x 0 = x0) (hQstart : Q 0 = naturalQ0 b epsU epsS q x0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x
      (q * x t * exp (epsS * (b * log (Q t / naturalQ0 b epsU epsS q x0)))) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (x t * exp (epsU * (b * log (Q t / naturalQ0 b epsU epsS q x0)))) t) :
    ∀ t ∈ Icc 0 T, b * log (Q t / naturalQ0 b epsU epsS q x0) =
      naturalBeta b epsU epsS * log (x t / x0) := by
  have hC : 0 < 1 - b * epsU + b * epsS := naturalDenom_pos hb hb1 heu1 hes
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  let C := 1 - b * epsU + b * epsS
  let Q0 := naturalQ0 b epsU epsS q x0
  have hQ0 : 0 < Q0 := div_pos (mul_pos hx0 hC) hq
  let L := fun s => b * log (Q s / Q0)
  let r := fun s => (x s / Q s) * exp ((epsU - epsS) * L s)
  let d := fun s => r s - q / C
  have hLderiv (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt L (b * r s * exp (epsS * L s)) s := by
    have hQs := hQpos s hs
    have hd := (((hQ s hs).div_const Q0).log (div_pos hQs hQ0).ne').const_mul b
    convert hd using 1
    dsimp [r, L]
    have hexp : exp ((epsU - epsS) * (b * log (Q s / Q0))) *
        exp (epsS * (b * log (Q s / Q0))) =
        exp (epsU * (b * log (Q s / Q0))) := by
      rw [← exp_add]
      congr 1
      ring
    calc
      b * (x s / Q s * exp ((epsU - epsS) * (b * log (Q s / Q0)))) *
          exp (epsS * (b * log (Q s / Q0)))
        = b * (x s / Q s) * (exp ((epsU - epsS) * (b * log (Q s / Q0))) *
            exp (epsS * (b * log (Q s / Q0)))) := by ring
      _ = b * (x s / Q s) * exp (epsU * (b * log (Q s / Q0))) := by rw [hexp]
      _ = b * (x s * exp (epsU * (b * log (Q s / Q0))) / Q0 / (Q s / Q0)) := by
          field_simp [hQs.ne', hQ0.ne']
  have hd2deriv (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun u => d u ^ 2) (-2 * C * r s * exp (epsS * L s) * d s ^ 2) s := by
    have hxs := hxpos s hs
    have hQs := hQpos s hs
    have hrderiv : HasDerivAt r (-C * r s * d s * exp (epsS * L s)) s := by
      have hdiv := (hx s hs).div (hQ s hs) hQs.ne'
      have hexp := ((hLderiv s hs).const_mul (epsU - epsS)).exp
      have hprod := hdiv.mul hexp
      convert hprod using 1
      dsimp [r, d, C]
      have hU : exp (epsU * (b * log (Q s / naturalQ0 b epsU epsS q x0))) =
          exp ((epsU - epsS) * L s) * exp (epsS * L s) := by
        dsimp [L, Q0]
        rw [← exp_add]
        congr 1
        ring
      have hS : exp (epsS * (b * log (Q s / naturalQ0 b epsU epsS q x0))) =
          exp (epsS * L s) := rfl
      rw [hU, hS]
      field_simp [hQs.ne', hC.ne']
      ring
    have hdd := hrderiv.sub_const (q / C)
    have hsq := hdd.pow 2
    convert hsq using 1
    dsimp [d]
    ring
  have hd_zero (s : ℝ) (hs : s ∈ Icc 0 T) : d s = 0 := by
    have hanti : AntitoneOn (fun u => d u ^ 2) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun u hu => (hd2deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd2deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have huT := interior_subset hu
        rw [(hd2deriv u huT).deriv]
        have hrpos : 0 < r u := mul_pos (div_pos (hxpos u huT) (hQpos u huT)) (exp_pos _)
        have hnonneg : 0 ≤ 2 * C * r u * exp (epsS * L u) * d u ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC.le) hrpos.le)
            (exp_pos _).le) (sq_nonneg _)
        linarith
    have h0 : d 0 = 0 := by
      have hL0 : L 0 = 0 := by simp [L, hQstart, Q0, div_self hQ0.ne']
      dsimp [d, r]
      rw [hxstart, hQstart, hL0]
      simp only [mul_zero, exp_zero, mul_one, naturalQ0, C]
      field_simp [hx0.ne', hC.ne', hq.ne']
      ring
    have hle : d s ^ 2 ≤ 0 := by
      have h := hanti (left_mem_Icc.mpr hT) hs hs.1
      simpa [h0] using h
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  intro t ht
  let F := fun s => L s - naturalBeta b epsU epsS * log (x s / x0)
  have hFderiv (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F 0 s := by
    have hxs := hxpos s hs
    have hrs : r s = q / C := sub_eq_zero.mp (hd_zero s hs)
    have hlog := ((hx s hs).div_const x0).log (div_pos hxs hx0).ne'
    have hsub := (hLderiv s hs).sub (hlog.const_mul (naturalBeta b epsU epsS))
    convert hsub using 1
    rw [hrs]
    dsimp [naturalBeta, C, L]
    field_simp [hxs.ne', hx0.ne', hC.ne']
    ring
  have hc : ContinuousOn F (Icc 0 T) := fun s hs => (hFderiv s hs).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun s hs => (hFderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht
  have hF0 : F 0 = 0 := by
    simp [F, L, hxstart, hQstart, Q0, div_self hx0.ne', div_self hQ0.ne']
  rw [hF0] at he
  exact sub_eq_zero.mp he

/-- **Proposition 2 (reduction to Model A).** On the natural path of unsaturated Model U,
with `β = naturalBeta b epsU epsS`, `λ = β * (1 - epsU)`, and `σ = β * epsS`, the log
spending ratio equals `hw λ σ (log (x t / x0))` and spending exceeds the frozen world
if and only if `x t / x0 > m*`. -/
theorem proposition2_reduction {b epsU epsS q x0 : ℝ} {x y Q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hypos : ∀ t ∈ Icc 0 T, 0 < y t) (hQpos : ∀ t ∈ Icc 0 T, 0 < Q t)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) (hQstart : Q 0 = naturalQ0 b epsU epsS q x0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x
      (q * x t * exp (epsS * (b * log (Q t / naturalQ0 b epsU epsS q x0)))) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (q * y t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (x t * exp (epsU * (b * log (Q t / naturalQ0 b epsU epsS q x0)))) t) :
    ∀ t ∈ Icc 0 T,
      log ((x t / y t) * exp (-(1 - epsU) * (b * log (Q t / naturalQ0 b epsU epsS q x0)))) =
        hw (naturalBeta b epsU epsS * (1 - epsU)) (naturalBeta b epsU epsS * epsS)
          (log (x t / x0)) ∧
      (1 < (x t / y t) * exp (-(1 - epsU) * (b * log (Q t / naturalQ0 b epsU epsS q x0))) ↔
        growthMultiple (naturalBeta b epsU epsS * (1 - epsU)) (naturalBeta b epsU epsS * epsS) <
          x t / x0) := by
  have hC : 0 < 1 - b * epsU + b * epsS := naturalDenom_pos hb hb1 heu1 hes
  have hbeta : 0 < naturalBeta b epsU epsS := div_pos hb hC
  have hlam : 0 < naturalBeta b epsU epsS * (1 - epsU) := mul_pos hbeta (sub_pos.mpr heu1)
  have hlam1 : naturalBeta b epsU epsS * (1 - epsU) < 1 := by
    rw [naturalBeta, div_mul_eq_mul_div, div_lt_one hC]
    have : 0 < b * epsS := mul_pos hb hes
    linarith
  have hsig : 0 < naturalBeta b epsU epsS * epsS := mul_pos hbeta hes
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  have hL := proposition2_logPrice_eq hT hb hb1 heu1 hes hq hxpos hQpos hxstart hQstart hx hQ
  have hxA : ∀ t ∈ Icc 0 T,
      HasDerivAt x (q * x t * (x t / x0) ^ (naturalBeta b epsU epsS * epsS)) t := by
    intro t ht
    have hm := div_pos (hxpos t ht) hx0
    have hrew : exp (epsS * (b * log (Q t / naturalQ0 b epsU epsS q x0))) =
        (x t / x0) ^ (naturalBeta b epsU epsS * epsS) := by
      rw [hL t ht, rpow_def_of_pos hm]
      congr 1
      ring
    simpa only [hrew] using hx t ht
  intro t ht
  have hm := div_pos (hxpos t ht) hx0
  have hR : (x t / y t) * exp (-(1 - epsU) * (b * log (Q t / naturalQ0 b epsU epsS q x0))) =
      spendingRatio (naturalBeta b epsU epsS * (1 - epsU)) x0 (x t) (y t) := by
    rw [spendingRatio, hL t ht, rpow_def_of_pos hm]
    congr 2
    ring
  rw [hR]
  exact ⟨proposition1_log_spendingRatio hT hsig hq hxA hy hxpos hypos hxstart hystart t ht,
    proposition1_spendingRatio_gt_one_iff hT hlam hlam1 hsig hq hxA hy hxpos hypos hxstart hystart t ht⟩

/-- Criterion for the effective learning exponent `β = naturalBeta b epsU epsS` to be below 1. -/
theorem proposition2_beta_lt_one_iff {b epsU epsS : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) :
    naturalBeta b epsU epsS < 1 ↔ b * (1 + epsU - epsS) < 1 := by
  have hC := naturalDenom_pos hb hb1 heu1 hes
  rw [naturalBeta, div_lt_one hC]
  constructor <;> intro h <;> linarith

/-- Whenever `b ≤ 1 / 2`, the effective learning exponent `naturalBeta b epsU epsS` is below 1. -/
theorem proposition2_beta_lt_one_of_le_half {b epsU epsS : ℝ}
    (hb : 0 < b) (hb2 : b ≤ 1 / 2) (heu1 : epsU < 1) (hes : 0 < epsS) :
    naturalBeta b epsU epsS < 1 := by
  have hb1 : b < 1 := by linarith
  rw [proposition2_beta_lt_one_iff hb hb1 heu1 hes]
  have h1 : 1 + epsU - epsS < 2 := by linarith
  have h2 : b * (1 + epsU - epsS) < b * 2 := mul_lt_mul_of_pos_left h1 hb
  linarith

/-- **Proposition 2 (converse).** Any unsaturated Model A trajectory `x` with exponent
`naturalBeta b epsU epsS * epsS` generates a cumulative usage path
`Q t = naturalQ0 b epsU epsS q x0 * (x t / x0) ^ (naturalBeta b epsU epsS / b)`
solving unsaturated Model U on the natural path over the same interval `[0, T]`. -/
theorem proposition2_from_modelA {b epsU epsS q x0 : ℝ} {x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * (x t / x0) ^ (naturalBeta b epsU epsS * epsS)) t)
    (hxpos : ∀ t ∈ Icc 0 T, 0 < x t) (hxstart : x 0 = x0) :
    let Q := fun t => naturalQ0 b epsU epsS q x0 * (x t / x0) ^ (naturalBeta b epsU epsS / b)
    let L := fun t => b * log (Q t / naturalQ0 b epsU epsS q x0)
    Q 0 = naturalQ0 b epsU epsS q x0 ∧
    (∀ t ∈ Icc 0 T, 0 < Q t) ∧
    (∀ t ∈ Icc 0 T, L t = naturalBeta b epsU epsS * log (x t / x0)) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * exp (epsS * L t)) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt Q (x t * exp (epsU * L t)) t) := by
  have hC : 0 < 1 - b * epsU + b * epsS := naturalDenom_pos hb hb1 heu1 hes
  have hx0 : 0 < x0 := hxstart ▸ hxpos 0 (left_mem_Icc.mpr hT)
  let Q0 := naturalQ0 b epsU epsS q x0
  let beta := naturalBeta b epsU epsS
  have hQ0 : 0 < Q0 := div_pos (mul_pos hx0 hC) hq
  let Q := fun t => Q0 * (x t / x0) ^ (beta / b)
  let L := fun t => b * log (Q t / Q0)
  have hQstart : Q 0 = Q0 := by
    simp [Q, hxstart, div_self hx0.ne']
  have hQpos : ∀ t ∈ Icc 0 T, 0 < Q t := fun t ht =>
    mul_pos hQ0 (rpow_pos_of_pos (div_pos (hxpos t ht) hx0) _)
  have hL : ∀ t ∈ Icc 0 T, L t = beta * log (x t / x0) := by
    intro t ht
    have hm := div_pos (hxpos t ht) hx0
    simp only [L, Q, mul_div_cancel_left₀ _ hQ0.ne', log_rpow hm]
    field_simp [hb.ne']
  have hxU : ∀ t ∈ Icc 0 T, HasDerivAt x (q * x t * exp (epsS * L t)) t := by
    intro t ht
    have hm := div_pos (hxpos t ht) hx0
    have hrew : exp (epsS * L t) = (x t / x0) ^ (beta * epsS) := by
      rw [hL t ht, rpow_def_of_pos hm]
      congr 1
      ring
    simpa only [hrew] using hx t ht
  have hQU : ∀ t ∈ Icc 0 T, HasDerivAt Q (x t * exp (epsU * L t)) t := by
    intro t ht
    have hm := div_pos (hxpos t ht) hx0
    have hpow := ((hx t ht).div_const x0).rpow_const (p := beta / b) (Or.inl hm.ne')
    have hderiv := hpow.const_mul Q0
    convert hderiv using 1
    have hcoef : Q0 * (beta / b) * q = x0 := by
      dsimp [Q0, naturalQ0, beta, naturalBeta]
      field_simp [hb.ne', hC.ne', hq.ne']
    have hexp_eq : beta / b - 1 + 1 + beta * epsS = 1 + beta * epsU := by
      dsimp [beta, naturalBeta]
      field_simp [hb.ne', hC.ne']
      ring
    have hexpU : exp (epsU * L t) = (x t / x0) ^ (beta * epsU) := by
      rw [hL t ht, rpow_def_of_pos hm]
      congr 1
      ring
    have hx_eq : x t = x0 * (x t / x0) := by field_simp [hx0.ne']
    rw [hexpU]
    calc
      x t * (x t / x0) ^ (beta * epsU)
        = x0 * ((x t / x0) ^ (1 : ℝ) * (x t / x0) ^ (beta * epsU)) := by
            rw [rpow_one, ← mul_assoc, ← hx_eq]
      _ = x0 * (x t / x0) ^ (1 + beta * epsU) := by rw [← rpow_add hm]
      _ = Q0 * (beta / b) * q * (x t / x0) ^ (beta / b - 1 + 1 + beta * epsS) := by
            rw [hcoef, hexp_eq]
      _ = Q0 * (beta / b) * q *
            (((x t / x0) ^ (beta / b - 1) * (x t / x0) ^ (1 : ℝ)) *
              (x t / x0) ^ (beta * epsS)) := by
            rw [← rpow_add hm, ← rpow_add hm]
      _ = Q0 * (q * x t * (x t / x0) ^ (beta * epsS) / x0 * (beta / b) *
            (x t / x0) ^ (beta / b - 1)) := by
            rw [rpow_one]
            field_simp [hx0.ne']
  exact ⟨hQstart, hQpos, hL, hxU, hQU⟩

end Jevons
