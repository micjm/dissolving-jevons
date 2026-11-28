import Jevons.Adoption
import Jevons.CrossoverDriver
import Jevons.CrossoverOdds
import Jevons.SingleCrossing

/-! # Theorem A, Part 2: the single crossover in Model A

Unlike the window theorem, the phase classification makes no assumption that
launch ends by half adoption. It permits there to be *no* positive-time root. -/

namespace Jevons

open Real Set

/-- `r` is the unique positive-time break-even point through half adoption, with
strict spending inequalities on both sides. A crossing at exactly `x r = 1/2`
is included; the equality at the initial time is not counted. -/
def IsFirstHalfCrossover (lam x0 : ℝ) (x y : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ x r ≤ 1 / 2 ∧ spendingRatio lam x0 (x r) (y r) = 1 ∧
    (∀ t, 0 < t → t < r → spendingRatio lam x0 (x t) (y t) < 1) ∧
    (∀ t, r < t → x t ≤ 1 / 2 → 1 < spendingRatio lam x0 (x t) (y t)) ∧
    (∀ t, 0 < t → x t ≤ 1 / 2 → spendingRatio lam x0 (x t) (y t) = 1 → t = r)

/-- **Theorem A, Part 2.** Under the paper's disjunction, either spending stays
below one on the positive first half, or there is a unique crossover with both phases. -/
theorem theoremA_part2 {lam sig q x0 : ℝ} {x y : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / x0) ^ sig) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1) (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hxstart : x 0 = x0) (hystart : y 0 = x0)
    (hreg : 1 ≤ sig ∨ x0 ≤ smallBase lam sig) :
    (∀ t, 0 < t → x t ≤ 1 / 2 → spendingRatio lam x0 (x t) (y t) < 1) ∨
      ∃ r, IsFirstHalfCrossover lam x0 x y r := by
  have hx0 : 0 < x0 := hxstart ▸ (hx01 0 le_rfl).1
  have hx01' : x0 < 1 := hxstart ▸ (hx01 0 le_rfl).2
  have hm := adoption_strictMonoOn hq hx0 hx hx01
  let P := fun t => x t ≤ 1 / 2
  let f := fun t => crossGap lam x0 (x t) (y t)
  let df := fun t => q * crossoverDriver lam sig x0 (x t / x0) / (1 - crossShare lam x0 (x t))
  have hz {t : ℝ} (ht : 0 ≤ t) : crossShare lam x0 (x t) < 1 :=
    crossShare_lt_one hlam.le hx0 (hxstart ▸ hm.monotoneOn (show (0 : ℝ) ≤ 0 from le_rfl) ht ht)
      (hx01 t ht).2
  have hd (t : ℝ) (ht : 0 ≤ t) (_ : P t) : HasDerivAt f (df t) t :=
    crossGap_hasDerivAt hx0 (hx01 t ht).1 (hz ht) (hy01 t ht).1 (hy01 t ht).2 (hx t ht) (hy t ht)
  have hd0 : df 0 < 0 := by
    simpa [df, hxstart, hx0.ne'] using
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (crossoverDriver_one_neg (sig := sig) hlam hx01'))
        (sub_pos.mpr hx01'))
  have hprop {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : P b) (hda : 0 ≤ df a) : 0 < df b := by
    have hb0 := ha.trans hab.le
    have hDa : 0 ≤ crossoverDriver lam sig x0 (x a / x0) := by
      apply (mul_nonneg_iff_of_pos_left hq).mp
      simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr (hz ha))).mp hda
    have hDb := crossoverDriver_pos_of_le hlam hlam1 hsig hx0 hreg (div_pos (hx01 a ha).1 hx0)
      (div_lt_div_of_pos_right (hm ha hb0 hab) hx0) (by simpa only [mul_div_cancel₀ _ hx0.ne'] using (show x b ≤ 1 / 2 from hb)) hDa
    exact div_pos (mul_pos hq hDb) (sub_pos.mpr (hz hb0))
  have hdown {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : P b) : P a :=
    (hm.monotoneOn ha (ha.trans hab) hab).trans hb
  have hneg {t : ℝ} (ht : 0 ≤ t) := crossGap_neg_iff hx0 (hx01 t ht).1 (hz ht) (hy01 t ht).1 (hy01 t ht).2
  have heq {t : ℝ} (ht : 0 ≤ t) := crossGap_eq_zero_iff hx0 (hx01 t ht).1 (hz ht) (hy01 t ht).1 (hy01 t ht).2
  have hpos {t : ℝ} (ht : 0 ≤ t) := crossGap_pos_iff hx0 (hx01 t ht).1 (hz ht) (hy01 t ht).1 (hy01 t ht).2
  rcases singleCrossing hdown hd (by simp [f, hxstart, hystart]) hd0 hprop with h | ⟨r, hr, hp, h, hl, hh, hu⟩
  · exact Or.inl fun t ht hhalf => (hneg ht.le).mp (h t ht hhalf)
  · exact Or.inr ⟨r, hr, hp, (heq hr.le).mp h,
      fun t ht htr => (hneg ht.le).mp (hl t ht htr),
      fun t hrt hhalf => (hpos (hr.trans hrt).le).mp (hh t hrt hhalf),
      fun t ht hhalf he => hu t ht hhalf ((heq ht.le).mpr he)⟩

end Jevons
