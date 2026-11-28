import Jevons.Basic

namespace Jevons

open Set Filter
open scoped Topology

/-- On a downward-closed interval of nonnegative times, a gap starting at zero
with negative initial derivative stays strictly negative, or crosses zero exactly
once at a positive time. No continuity of the derivative is needed: once the
slope is nonnegative, it need only be strictly positive at later times. -/
theorem singleCrossing {f df : ℝ → ℝ} {P : ℝ → Prop}
    (hdown : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → P b → P a)
    (hderiv : ∀ t, 0 ≤ t → P t → HasDerivAt f (df t) t)
    (hzero : f 0 = 0) (hneg : df 0 < 0)
    (hcross : ∀ {a b : ℝ}, 0 ≤ a → a < b → P b → 0 ≤ df a → 0 < df b) :
    (∀ t, 0 < t → P t → f t < 0) ∨
      ∃ r, 0 < r ∧ P r ∧ f r = 0 ∧
        (∀ t, 0 < t → t < r → f t < 0) ∧
        (∀ t, r < t → P t → 0 < f t) ∧
        (∀ t, 0 < t → P t → f t = 0 → t = r) := by
  by_cases hall : ∀ t, 0 < t → P t → f t < 0
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨b, hb, hPb, hfb⟩ := hall
  have cont {x y : ℝ} (hx : 0 ≤ x) (hy : P y) : ContinuousOn f (Icc x y) := by
    intro z hz
    have hz₀ := hx.trans hz.1
    exact (hderiv z hz₀ (hdown hz₀ hz.2 hy)).continuousAt.continuousWithinAt
  have mvt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : P y) :
      ∃ c ∈ Ioo x y, df c = (f y - f x) / (y - x) := by
    apply exists_hasDerivAt_eq_slope f df hxy (cont hx hy)
    intro c hc
    have hc₀ := hx.trans hc.1.le
    exact hderiv c hc₀ (hdown hc₀ hc.2.le hy)
  -- A nonnegative value at x forces a nonnegative derivative strictly before x.
  -- Every later secant from x therefore has strictly positive slope.
  have rise {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : P y) (hfx : 0 ≤ f x) :
      f x < f y := by
    obtain ⟨c, hc, hdc⟩ := mvt le_rfl hx (hdown hx.le hxy.le hy)
    have hc' : 0 ≤ df c := by
      rw [hdc, hzero, sub_zero, sub_zero]
      exact div_nonneg hfx hx.le
    obtain ⟨d, hd, hdd⟩ := mvt hx.le hxy hy
    have hd' := hcross hc.1.le (hc.2.trans hd.1) (hdown (hx.trans hd.1).le hd.2.le hy) hc'
    rw [hdd] at hd'
    exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).mp hd')
  -- Pick a negative value strictly between zero and b from the right-hand slope limit.
  have hD := hderiv 0 le_rfl (hdown le_rfl hb.le hPb)
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ), slope f 0 u < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hD).2.eventually_lt_const hneg
  have huI : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨u, hu, hsu⟩ := (huI.and hs).exists
  rw [slope_def_field, hzero, sub_zero, sub_zero] at hsu
  have hfu : f u < 0 := by simpa using (div_lt_iff₀ hu.1).mp hsu
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hu.2.le (cont hu.1.le hPb)
    (show 0 ∈ Icc (f u) (f b) from ⟨hfu.le, hfb⟩)
  have hr₀ := hu.1.trans_le hr.1
  have hPr := hdown hr₀.le hr.2 hPb
  have before (t : ℝ) (ht : 0 < t) (htr : t < r) : f t < 0 := by
    by_contra! hft
    have hlt := rise ht htr hPr hft
    rw [hfr] at hlt
    exact hlt.not_ge hft
  have after (t : ℝ) (hrt : r < t) (hPt : P t) : 0 < f t := by
    simpa only [hfr] using rise hr₀ hrt hPt hfr.ge
  refine ⟨r, hr₀, hPr, hfr, before, after, ?_⟩
  intro t ht hPt hft
  rcases lt_trichotomy t r with h | h | h
  · exact ((before t ht h).ne hft).elim
  · exact h
  · exact ((after t h hPt).ne' hft).elim

end Jevons
