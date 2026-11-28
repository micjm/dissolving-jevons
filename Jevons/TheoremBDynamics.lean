import Jevons.Basic

/-! # Theorem B (§4.3): Steps 1–3 of the cumulative-usage spending bound

This file formalizes Steps 1, 2, and 3 of Theorem B for Model U (learning on
cumulative usage `Q` with `L = b * log (Q / Q0)`):

1. Algebraic reformulation of the Model U spending ratio in terms of the
   log-odds gap `A = log (x / (1 - x)) - log (y / (1 - y))`.
2. A generic barrier comparison lemma (`le_zero_of_hasDerivAt_neg_of_pos`) and
   the resulting upper bound `ρ ≤ q * exp (epsS * L) / (1 - b * epsU)` on the
   cumulative-usage growth rate `ρ = Q' / Q`.
3. A lower bound on `logOddsGap (x t) (y t)` proved directly by monotonicity
   (`monotoneOn_of_deriv_nonneg`), avoiding integration.
-/

namespace Jevons

open Real Set Filter
open scoped Topology

/-- Total spending in Model U relative to spending at the frozen launch price. -/
noncomputable def modelUSpendingRatio (epsU x y L : ℝ) : ℝ :=
  (x / y) * Real.exp (-(1 - epsU) * L)

/-- Log-odds gap between the learning adoption share `x` and the frozen share `y`. -/
noncomputable def logOddsGap (x y : ℝ) : ℝ :=
  Real.log (x / (1 - x)) - Real.log (y / (1 - y))

/-- Cumulative-usage growth rate `ρ = Q' / Q = x * exp (epsU * L) / Q` in Model U. -/
noncomputable def usageRate (epsU Q0 b x Q : ℝ) : ℝ :=
  x * Real.exp (epsU * (b * Real.log (Q / Q0))) / Q

/-! ## Step 1: Algebraic spending-ratio identities -/

/-- Step 1 identity expressing the Model U spending ratio in terms of `logOddsGap x y`
and the learning odds `x / (1 - x)`. -/
theorem modelUSpendingRatio_eq {epsU x y L : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    modelUSpendingRatio epsU x y L =
      (Real.exp (logOddsGap x y) + x / (1 - x)) * Real.exp (-(1 - epsU) * L) /
        (1 + x / (1 - x)) := by
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  have hy1' : 0 < 1 - y := sub_pos.mpr hy1
  have hox : 0 < x / (1 - x) := div_pos hx0 hx1'
  have hoy : 0 < y / (1 - y) := div_pos hy0 hy1'
  have hexp : Real.exp (logOddsGap x y) = (x / (1 - x)) / (y / (1 - y)) := by
    rw [logOddsGap, Real.exp_sub, Real.exp_log hox, Real.exp_log hoy]
  rw [modelUSpendingRatio, hexp]
  have hden : 1 + x / (1 - x) ≠ 0 := by positivity
  field_simp [hx0.ne', hx1'.ne', hy0.ne', hy1'.ne', hden]
  ring

/-- Step 1 equivalence characterizing when Model U spending is at least frozen spending. -/
theorem one_le_modelUSpendingRatio_iff {epsU x y L : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    1 ≤ modelUSpendingRatio epsU x y L ↔
      Real.exp ((1 - epsU) * L) + (x / (1 - x)) * (Real.exp ((1 - epsU) * L) - 1) ≤
        Real.exp (logOddsGap x y) := by
  rw [modelUSpendingRatio_eq hx0 hx1 hy0 hy1]
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  have hden : 0 < 1 + x / (1 - x) := by positivity
  have hmul : Real.exp (-(1 - epsU) * L) * Real.exp ((1 - epsU) * L) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [le_div_iff₀ hden, one_mul]
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos ((1 - epsU) * L)).le
    rw [mul_assoc, hmul, mul_one] at h'
    linarith
  · intro h
    have h' : (1 + x / (1 - x)) * Real.exp ((1 - epsU) * L) ≤
        Real.exp (logOddsGap x y) + x / (1 - x) := by
      linarith
    have h'' := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(1 - epsU) * L)).le
    have hmul' : Real.exp ((1 - epsU) * L) * Real.exp (-(1 - epsU) * L) = 1 := by
      rw [mul_comm, hmul]
    rw [mul_assoc, hmul', mul_one] at h''
    exact h''

/-- On the first half `x ≤ 1 / 2`, a log-odds gap of at least `(1 - epsU) * L + log 2`
suffices for strictly higher spending in Model U. -/
theorem one_lt_modelUSpendingRatio_of_gap {epsU x y L : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y < 1)
    (hA : (1 - epsU) * L + Real.log 2 ≤ logOddsGap x y) :
    1 < modelUSpendingRatio epsU x y L := by
  have hxlt1 : x < 1 := by linarith
  have hx1' : 0 < 1 - x := sub_pos.mpr hxlt1
  have hox_pos : 0 < x / (1 - x) := div_pos hx0 hx1'
  have hox_le : x / (1 - x) ≤ 1 := (div_le_one hx1').mpr (by linarith)
  have hE_pos : 0 < Real.exp ((1 - epsU) * L) := Real.exp_pos _
  have hexpA : 2 * Real.exp ((1 - epsU) * L) ≤ Real.exp (logOddsGap x y) := by
    have h1 := Real.exp_le_exp.mpr hA
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm] at h1
    exact h1
  have hstrict : Real.exp ((1 - epsU) * L) + (x / (1 - x)) * (Real.exp ((1 - epsU) * L) - 1) <
      2 * Real.exp ((1 - epsU) * L) := by
    have hnonneg : 0 ≤ Real.exp ((1 - epsU) * L) * (1 - x / (1 - x)) :=
      mul_nonneg hE_pos.le (sub_nonneg.mpr hox_le)
    nlinarith
  have hgt : (1 + x / (1 - x)) * Real.exp ((1 - epsU) * L) <
      Real.exp (logOddsGap x y) + x / (1 - x) := by
    linarith
  rw [modelUSpendingRatio_eq hx0 hxlt1 hy0 hy1]
  have hden : 0 < 1 + x / (1 - x) := by positivity
  rw [lt_div_iff₀ hden, one_mul]
  have hmul' : Real.exp ((1 - epsU) * L) * Real.exp (-(1 - epsU) * L) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have h'' := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-(1 - epsU) * L))
  rw [mul_assoc, hmul', mul_one] at h''
  exact h''

/-! ## Step 2: Barrier comparison for `ρ = Q' / Q` -/

/-- Generic barrier comparison lemma on `[0, ∞)`: if `g 0 ≤ 0` and `g' s < 0`
whenever `g s > 0`, then `g t ≤ 0` for all `t ≥ 0`. -/
theorem le_zero_of_hasDerivAt_neg_of_pos {g g' : ℝ → ℝ}
    (hg : ∀ s ≥ 0, HasDerivAt g (g' s) s)
    (hg0 : g 0 ≤ 0)
    (hneg : ∀ s ≥ 0, 0 < g s → g' s < 0) :
    ∀ t ≥ 0, g t ≤ 0 := by
  intro t ht
  by_contra hgt
  push_neg at hgt
  have hcont : ContinuousOn g (Icc 0 t) := fun s hs =>
    (hg s hs.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hcont
  have hgc_pos : 0 < g c := lt_of_lt_of_le hgt (hmax ⟨ht, le_rfl⟩)
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc.1 ?_
    rintro rfl
    linarith
  have hgc_neg : g' c < 0 := hneg c hc.1 hgc_pos
  have hslope : ∀ᶠ u in 𝓝[<] c, slope g c u < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp (hg c hc.1)).1.eventually_lt_const hgc_neg
  have huI : ∀ᶠ u in 𝓝[<] c, u ∈ Ioo 0 c := Ioo_mem_nhdsLT hc_pos
  obtain ⟨u, hu, hsu⟩ := (huI.and hslope).exists
  rw [slope_def_field] at hsu
  have huc : u - c < 0 := sub_neg.mpr hu.2
  have hgu_gt : g c < g u := by
    have hpos : 0 < g u - g c := by
      by_contra hle
      push_neg at hle
      have hnn : 0 ≤ (g u - g c) / (u - c) := div_nonneg_of_nonpos hle huc.le
      linarith
    linarith
  have hgu_le : g u ≤ g c := hmax ⟨hu.1.le, hu.2.le.trans hc.2⟩
  linarith

/-- Derivative of `L(s) = b * log (Q s / Q0)` along a Model U trajectory. -/
private theorem log_price_hasDerivAt {b epsU Q0 t : ℝ} {x Q : ℝ → ℝ}
    (hQ0 : 0 < Q0) (hQt : 0 < Q t)
    (hQ : HasDerivAt Q (x t * Real.exp (epsU * (b * Real.log (Q t / Q0)))) t) :
    HasDerivAt (fun s => b * Real.log (Q s / Q0)) (b * usageRate epsU Q0 b (x t) (Q t)) t := by
  have hdiv : HasDerivAt (fun s => Real.log (Q s / Q0))
      (x t * Real.exp (epsU * (b * Real.log (Q t / Q0))) / Q0 / (Q t / Q0)) t :=
    (hQ.div_const Q0).log (div_pos hQt hQ0).ne'
  convert hdiv.const_mul b using 1
  unfold usageRate
  field_simp [hQ0.ne', hQt.ne']

/-- Derivative of `ρ(s) = usageRate epsU Q0 b (x s) (Q s)` along a Model U trajectory. -/
private theorem usageRate_hasDerivAt {b epsU epsS q Q0 t : ℝ} {x Q : ℝ → ℝ}
    (hQ0 : 0 < Q0) (hQt : 0 < Q t)
    (hx : HasDerivAt x (q * x t * (1 - x t) * Real.exp (epsS * (b * Real.log (Q t / Q0)))) t)
    (hQ : HasDerivAt Q (x t * Real.exp (epsU * (b * Real.log (Q t / Q0)))) t) :
    HasDerivAt (fun s => usageRate epsU Q0 b (x s) (Q s))
      (usageRate epsU Q0 b (x t) (Q t) *
        (q * (1 - x t) * Real.exp (epsS * (b * Real.log (Q t / Q0))) -
          (1 - b * epsU) * usageRate epsU Q0 b (x t) (Q t))) t := by
  have hL := log_price_hasDerivAt hQ0 hQt hQ
  have hexp := (hL.const_mul epsU).exp
  have hquot := (hx.mul hexp).div hQ hQt.ne'
  convert hquot using 1
  dsimp [usageRate]
  field_simp [hQt.ne']
  ring

/-- Step 2 barrier bound: if `ρ(0) ≤ q / (1 - b * epsU)`, then for all `t ≥ 0`,
`ρ(t) ≤ q * exp (epsS * L(t)) / (1 - b * epsU)`. -/
theorem usageRate_le_barrier {b epsU epsS q Q0 : ℝ} {x Q : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q) (hQ0 : 0 < Q0)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * Real.exp (epsS * (b * Real.log (Q t / Q0)))) t)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (x t * Real.exp (epsU * (b * Real.log (Q t / Q0)))) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1)
    (hQpos : ∀ t ≥ 0, 0 < Q t)
    (hQstart : Q 0 = Q0)
    (hrho0 : usageRate epsU Q0 b (x 0) (Q 0) ≤ q / (1 - b * epsU)) :
    ∀ t ≥ 0,
      usageRate epsU Q0 b (x t) (Q t) ≤
        q * Real.exp (epsS * (b * Real.log (Q t / Q0))) / (1 - b * epsU) := by
  have hdenom : 0 < 1 - b * epsU := by
    have hbeu : b * epsU < b := by simpa only [mul_one] using mul_lt_mul_of_pos_left heu1 hb
    linarith
  let L : ℝ → ℝ := fun s => b * Real.log (Q s / Q0)
  let rho : ℝ → ℝ := fun s => usageRate epsU Q0 b (x s) (Q s)
  let bar : ℝ → ℝ := fun s => q * Real.exp (epsS * L s) / (1 - b * epsU)
  let g : ℝ → ℝ := fun s => rho s - bar s
  let g' : ℝ → ℝ := fun s =>
    rho s * (q * (1 - x s) * Real.exp (epsS * L s) - (1 - b * epsU) * rho s) -
      q * (Real.exp (epsS * L s) * (epsS * (b * rho s))) / (1 - b * epsU)
  have hg : ∀ s ≥ 0, HasDerivAt g (g' s) s := by
    intro s hs
    have hrho := usageRate_hasDerivAt hQ0 (hQpos s hs) (hx s hs) (hQ s hs)
    have hL := log_price_hasDerivAt hQ0 (hQpos s hs) (hQ s hs)
    have hbar : HasDerivAt bar
        (q * (Real.exp (epsS * L s) * (epsS * (b * rho s))) / (1 - b * epsU)) s :=
      (((hL.const_mul epsS).exp).const_mul q).div_const (1 - b * epsU)
    exact hrho.sub hbar
  have hg0 : g 0 ≤ 0 := by
    have hL0 : L 0 = 0 := by simp [L, hQstart, hQ0.ne']
    have hbar0 : bar 0 = q / (1 - b * epsU) := by simp [bar, hL0]
    dsimp only [g]
    rw [hbar0]
    linarith
  have hneg : ∀ s ≥ 0, 0 < g s → g' s < 0 := by
    intro s hs hgs
    have hrho_pos : 0 < rho s := by
      dsimp only [rho, usageRate]
      exact div_pos (mul_pos (hx01 s hs).1 (Real.exp_pos _)) (hQpos s hs)
    have hbar_lt : bar s < rho s := sub_pos.mp hgs
    have hqexp_lt : q * Real.exp (epsS * L s) < (1 - b * epsU) * rho s := by
      have h1 := (div_lt_iff₀ hdenom).mp hbar_lt
      linarith
    have hxs_pos : 0 < x s := (hx01 s hs).1
    have hterm1 : q * (1 - x s) * Real.exp (epsS * L s) < q * Real.exp (epsS * L s) := by
      have h1mx : 1 - x s < 1 := by linarith
      have hqe : 0 < q * Real.exp (epsS * L s) := mul_pos hq (Real.exp_pos _)
      nlinarith
    have hbracket : q * (1 - x s) * Real.exp (epsS * L s) - (1 - b * epsU) * rho s < 0 := by
      linarith
    have hrho'_neg : rho s * (q * (1 - x s) * Real.exp (epsS * L s) - (1 - b * epsU) * rho s) < 0 :=
      mul_neg_of_pos_of_neg hrho_pos hbracket
    have hbar'_pos : 0 < q * (Real.exp (epsS * L s) * (epsS * (b * rho s))) / (1 - b * epsU) :=
      div_pos (mul_pos hq (mul_pos (Real.exp_pos _) (mul_pos hes (mul_pos hb hrho_pos)))) hdenom
    dsimp only [g']
    linarith
  intro t ht
  exact sub_nonpos.mp (le_zero_of_hasDerivAt_neg_of_pos hg hg0 hneg t ht)

/-! ## Step 3: Lower bound on the log-odds gap without integrals -/

/-- Derivative of log-odds `log (f s / (1 - f s))` for a differentiable path in `(0, 1)`. -/
private theorem logOdds_hasDerivAt {f : ℝ → ℝ} {df t : ℝ}
    (hf : HasDerivAt f df t) (hf0 : 0 < f t) (hf1 : f t < 1) :
    HasDerivAt (fun s => Real.log (f s / (1 - f s))) (df / (f t * (1 - f t))) t := by
  have h1 : 0 < 1 - f t := sub_pos.mpr hf1
  have hd := (hf.div (hf.const_sub 1) h1.ne').log (div_pos hf0 h1).ne'
  convert hd using 1
  dsimp
  field_simp [hf0.ne', h1.ne']
  ring

/-- Step 3 lower bound on `logOddsGap (x t) (y t)` in terms of `L(t) = b * log (Q t / Q0)`,
proved directly via `monotoneOn_of_deriv_nonneg`. -/
theorem logOddsGap_ge_bound {b epsU epsS q Q0 : ℝ} {x y Q : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q) (hQ0 : 0 < Q0)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * Real.exp (epsS * (b * Real.log (Q t / Q0)))) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (x t * Real.exp (epsU * (b * Real.log (Q t / Q0)))) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1)
    (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hQpos : ∀ t ≥ 0, 0 < Q t)
    (hstart : y 0 = x 0)
    (hQstart : Q 0 = Q0)
    (hrho0 : usageRate epsU Q0 b (x 0) (Q 0) ≤ q / (1 - b * epsU)) :
    ∀ t ≥ 0,
      ((1 - b * epsU) / b) *
          (b * Real.log (Q t / Q0) - (1 - Real.exp (-epsS * (b * Real.log (Q t / Q0)))) / epsS) ≤
        logOddsGap (x t) (y t) := by
  have hdenom : 0 < 1 - b * epsU := by
    have hbeu : b * epsU < b := by simpa only [mul_one] using mul_lt_mul_of_pos_left heu1 hb
    linarith
  have hbar := usageRate_le_barrier hb hb1 heu1 hes hq hQ0 hx hQ hx01 hQpos hQstart hrho0
  -- First show `Q` is monotone on `[0, ∞)`, hence `0 ≤ L s` for all `s ≥ 0`.
  have hQmono : MonotoneOn Q (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hQ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hQ s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hQ s hs0).deriv]
    exact mul_nonneg (hx01 s hs0).1.le (Real.exp_pos _).le
  have hL_nonneg : ∀ s ≥ 0, 0 ≤ b * Real.log (Q s / Q0) := by
    intro s hs
    have hQge : Q0 ≤ Q s := hQstart ▸ hQmono self_mem_Ici hs hs
    have hratio : 1 ≤ Q s / Q0 := (one_le_div hQ0).mpr hQge
    exact mul_nonneg hb.le (Real.log_nonneg hratio)
  let L : ℝ → ℝ := fun s => b * Real.log (Q s / Q0)
  let rho : ℝ → ℝ := fun s => usageRate epsU Q0 b (x s) (Q s)
  let H : ℝ → ℝ := fun s =>
    logOddsGap (x s) (y s) -
      ((1 - b * epsU) / b) * (L s - (1 - Real.exp (-epsS * L s)) / epsS)
  have hHderiv : ∀ s ≥ 0, HasDerivAt H
      ((q * Real.exp (epsS * L s) - (1 - b * epsU) * rho s) *
        (1 - Real.exp (-epsS * L s))) s := by
    intro s hs
    have hxlog : HasDerivAt (fun u => Real.log (x u / (1 - x u)))
        (q * Real.exp (epsS * L s)) s := by
      have hd := logOdds_hasDerivAt (hx s hs) (hx01 s hs).1 (hx01 s hs).2
      convert hd using 1
      have hx0' : x s ≠ 0 := (hx01 s hs).1.ne'
      have hx1' : 1 - x s ≠ 0 := (sub_pos.mpr (hx01 s hs).2).ne'
      dsimp only [L]
      field_simp [hx0', hx1']
    have hylog : HasDerivAt (fun u => Real.log (y u / (1 - y u))) q s := by
      have hd := logOdds_hasDerivAt (hy s hs) (hy01 s hs).1 (hy01 s hs).2
      convert hd using 1
      have hy0' : y s ≠ 0 := (hy01 s hs).1.ne'
      have hy1' : 1 - y s ≠ 0 := (sub_pos.mpr (hy01 s hs).2).ne'
      field_simp [hy0', hy1']
    have hA : HasDerivAt (fun u => logOddsGap (x u) (y u))
        (q * Real.exp (epsS * L s) - q) s := hxlog.sub hylog
    have hL := log_price_hasDerivAt hQ0 (hQpos s hs) (hQ s hs)
    have hB := (hL.sub ((((hL.const_mul (-epsS)).exp).const_sub 1).div_const epsS)).const_mul
      ((1 - b * epsU) / b)
    have hsub := hA.sub hB
    convert hsub using 1
    dsimp only [L, rho]
    rw [neg_mul, Real.exp_neg]
    field_simp [hb.ne', hes.ne', (Real.exp_pos _).ne']
  have hHmono : MonotoneOn H (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hHderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hHderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hHderiv s hs0).deriv]
    have hf1 : 0 ≤ q * Real.exp (epsS * L s) - (1 - b * epsU) * rho s := by
      have h1 := (le_div_iff₀ hdenom).mp (hbar s hs0)
      linarith
    have hf2 : 0 ≤ 1 - Real.exp (-epsS * L s) := by
      have hle : -epsS * L s ≤ 0 := by
        have hnn : 0 ≤ epsS * L s := mul_nonneg hes.le (hL_nonneg s hs0)
        linarith
      linarith [Real.exp_le_one_iff.mpr hle]
    exact mul_nonneg hf1 hf2
  have hH0 : H 0 = 0 := by
    have hL0 : L 0 = 0 := by simp [L, hQstart, hQ0.ne']
    have hA0 : logOddsGap (x 0) (y 0) = 0 := by simp [logOddsGap, hstart]
    simp [H, hA0, hL0]
  intro t ht
  have hle : H 0 ≤ H t := hHmono self_mem_Ici ht ht
  rw [hH0] at hle
  exact sub_nonneg.mp hle

end Jevons
