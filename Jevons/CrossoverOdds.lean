import Jevons.Basic

namespace Jevons

open Real Set

/-- The frozen-world share at which spending would equal learning-world spending. -/
noncomputable def crossShare (lam x0 v : ℝ) : ℝ := x0 * (v / x0) ^ (1 - lam)

/-- Log odds of the break-even share, minus log odds of the actual frozen-world share. -/
noncomputable def crossGap (lam x0 v y : ℝ) : ℝ :=
  log (crossShare lam x0 v / (1 - crossShare lam x0 v)) - log (y / (1 - y))

theorem crossShare_pos {lam x0 v : ℝ} (hx0 : 0 < x0) (hv : 0 < v) :
    0 < crossShare lam x0 v := mul_pos hx0 (rpow_pos_of_pos (div_pos hv hx0) _)

theorem crossShare_le {lam x0 v : ℝ} (hlam : 0 ≤ lam) (hx0 : 0 < x0) (hv : x0 ≤ v) :
    crossShare lam x0 v ≤ v := calc
  _ ≤ x0 * (v / x0) ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le ((one_le_div hx0).2 hv) (sub_le_self _ hlam)) hx0.le
  _ = v := by rw [rpow_one, mul_div_cancel₀ _ hx0.ne']

theorem crossShare_lt_one {lam x0 v : ℝ} (hlam : 0 ≤ lam) (hx0 : 0 < x0) (hv : x0 ≤ v)
    (hv1 : v < 1) : crossShare lam x0 v < 1 := (crossShare_le hlam hx0 hv).trans_lt hv1

@[simp] theorem crossShare_initial (lam x0 : ℝ) : crossShare lam x0 x0 = x0 := by
  by_cases hx0 : x0 = 0 <;> simp [crossShare, hx0]

@[simp] theorem crossGap_initial (lam x0 : ℝ) : crossGap lam x0 x0 x0 = 0 := by
  simp [crossGap]

theorem spendingRatio_eq_crossShare_div {lam x0 v y : ℝ} (hx0 : 0 < x0) (hv : 0 < v) :
    spendingRatio lam x0 v y = crossShare lam x0 v / y := by
  rw [spendingRatio, crossShare, sub_eq_add_neg, rpow_add (div_pos hv hx0), rpow_one,
    ← mul_assoc, mul_div_cancel₀ _ hx0.ne']
  ring

private theorem logOdds_strictMonoOn :
    StrictMonoOn (fun z : ℝ => log (z / (1 - z))) (Ioo 0 1) := by
  intro a ha b hb hab
  apply strictMonoOn_log (div_pos ha.1 (sub_pos.mpr ha.2)) (div_pos hb.1 (sub_pos.mpr hb.2))
  apply (div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).2
  linarith only [hab]

section Comparison

variable {lam x0 v y : ℝ} (hx0 : 0 < x0) (hv : 0 < v) (hz1 : crossShare lam x0 v < 1)
  (hy : 0 < y) (hy1 : y < 1)

include hx0 hv hz1 hy hy1

theorem crossGap_neg_iff : crossGap lam x0 v y < 0 ↔ spendingRatio lam x0 v y < 1 := by
  rw [crossGap, sub_neg, spendingRatio_eq_crossShare_div hx0 hv, div_lt_one hy]
  exact logOdds_strictMonoOn.lt_iff_lt ⟨crossShare_pos hx0 hv, hz1⟩ ⟨hy, hy1⟩

theorem crossGap_pos_iff : 0 < crossGap lam x0 v y ↔ 1 < spendingRatio lam x0 v y := by
  rw [crossGap, sub_pos, spendingRatio_eq_crossShare_div hx0 hv, one_lt_div hy]
  exact logOdds_strictMonoOn.lt_iff_lt ⟨hy, hy1⟩ ⟨crossShare_pos hx0 hv, hz1⟩

theorem crossGap_eq_zero_iff : crossGap lam x0 v y = 0 ↔ spendingRatio lam x0 v y = 1 := by
  rw [crossGap, sub_eq_zero, spendingRatio_eq_crossShare_div hx0 hv, div_eq_iff hy.ne', one_mul]
  exact ⟨logOdds_strictMonoOn.injOn ⟨crossShare_pos hx0 hv, hz1⟩ ⟨hy, hy1⟩,
    congrArg (fun z : ℝ => log (z / (1 - z)))⟩

end Comparison

private theorem hasDerivAt_logOdds {z : ℝ → ℝ} {a t : ℝ} (hd : HasDerivAt z a t)
    (hz : 0 < z t) (hz1 : z t < 1) :
    HasDerivAt (fun s => log (z s / (1 - z s))) (a / (z t * (1 - z t))) t := by
  have hd1 := (sub_pos.mpr hz1).ne'
  convert ((hd.div (hd.const_sub 1) hd1).log (div_ne_zero hz.ne' hd1)) using 1
  dsimp
  field_simp [hz.ne', hd1]
  ring

/-- Local crossover-gap derivative along the two Part 1 ODEs. The numerator uses
`crossoverDriver lam sig x0 (x t / x0)` unfolded, so the odds and driver modules are independent. -/
theorem crossGap_hasDerivAt {lam sig x0 q t : ℝ} {x y : ℝ → ℝ}
    (hx0 : 0 < x0) (hv : 0 < x t) (hz1 : crossShare lam x0 (x t) < 1)
    (hy0 : 0 < y t) (hy1 : y t < 1)
    (hx : HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : HasDerivAt y (q * y t * (1 - y t)) t) :
    HasDerivAt (fun s => crossGap lam x0 (x s) (y s))
      (q * ((1 - lam) * (1 - x0 * (x t / x0)) * (x t / x0) ^ sig -
        (1 - x0 * (x t / x0) ^ (1 - lam))) / (1 - crossShare lam x0 (x t))) t := by
  have hm := div_pos hv hx0
  have hz := crossShare_pos (lam := lam) hx0 hv
  have hd : HasDerivAt (fun s => crossShare lam x0 (x s))
      (crossShare lam x0 (x t) * (1 - lam) * q * (1 - x t) * (x t / x0) ^ sig) t := by
    convert (((hx.div_const x0).rpow_const (p := 1 - lam) (Or.inl hm.ne')).const_mul x0) using 1
    dsimp [crossShare]
    rw [rpow_sub_one hm.ne']
    field_simp [hx0.ne', hv.ne']
  convert (hasDerivAt_logOdds hd hz hz1).sub (hasDerivAt_logOdds hy hy0 hy1) using 1
  dsimp only
  rw [mul_div_cancel₀ _ hx0.ne']
  change q * (_ - (1 - crossShare lam x0 (x t))) / _ = _
  field_simp [hz.ne', (sub_pos.mpr hz1).ne', hy0.ne', (sub_pos.mpr hy1).ne']

end Jevons
