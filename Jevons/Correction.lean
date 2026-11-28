import Jevons.Dynamics

namespace Jevons

open Real Set

private theorem monoOn_of_nonneg_derivative {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ u ∈ D, HasDerivAt f (f' u) u)
    (hpos : ∀ u ∈ D, 0 ≤ f' u) : MonotoneOn f D := by
  apply monotoneOn_of_deriv_nonneg hD
  · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(hf u (interior_subset hu)).deriv]
    exact hpos u (interior_subset hu)

/-- Freeze the weight at the left endpoint. Since the path increases, this frozen
weight times `-log (1 - x)` grows at least as fast as the correction `J`. -/
private theorem correction_increment {q x0 sig a b : ℝ} {x J : ℝ → ℝ}
    (hq : 0 < q) (hx0 : 0 < x0) (hsig : 0 < sig)
    (hx : ∀ u ≥ 0, HasDerivAt x (q * x u * (1 - x u) * (x u / x0) ^ sig) u)
    (hx01 : ∀ u ≥ 0, 0 < x u ∧ x u < 1)
    (hJ : ∀ u ≥ 0, HasDerivAt J (q * x u) u) (hmono : MonotoneOn x (Ici 0))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    J b - J a ≤ exp (-sig * log (x a / x0)) * log ((1 - x a) / (1 - x b)) := by
  let c := exp (-sig * log (x a / x0))
  let L (u : ℝ) := -log (1 - x u)
  have hL (u : ℝ) (hu : 0 ≤ u) : HasDerivAt L (q * x u * (x u / x0) ^ sig) u := by
    have hn : 1 - x u ≠ 0 := (sub_pos.mpr (hx01 u hu).2).ne'
    have h := (((hx u hu).const_sub 1).log hn).neg
    convert h using 1
    dsimp
    field_simp [hn]
  have hcmp : MonotoneOn (fun u => c * L u - J u) (Icc a b) := by
    apply monoOn_of_nonneg_derivative (convex_Icc (𝕜 := ℝ) a b)
      (f' := fun u => c * (q * x u * (x u / x0) ^ sig) - q * x u)
    · intro u hu
      exact ((hL u (ha.trans hu.1)).const_mul c).sub (hJ u (ha.trans hu.1))
    · intro u hu
      have hu0 := ha.trans hu.1
      have hxau : x a ≤ x u := hmono ha hu0 hu.1
      have hlog : log (x a / x0) ≤ log (x u / x0) :=
        (Real.log_le_log_iff (div_pos (hx01 a ha).1 hx0) (div_pos (hx01 u hu0).1 hx0)).2
          (div_le_div_of_nonneg_right hxau hx0.le)
      have hfactor : 1 ≤ c * (x u / x0) ^ sig := by
        rw [Real.rpow_def_of_pos (div_pos (hx01 u hu0).1 hx0)]
        dsimp [c]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith only [mul_nonneg hsig.le (sub_nonneg.mpr hlog)]
      nlinarith only [mul_nonneg (mul_nonneg hq.le (hx01 u hu0).1.le) (sub_nonneg.mpr hfactor)]
  have h := hcmp (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change c * -log (1 - x a) - J a ≤ c * -log (1 - x b) - J b at h
  change J b - J a ≤ c * log ((1 - x a) / (1 - x b))
  rw [Real.log_div (sub_pos.mpr (hx01 a ha).2).ne' (sub_pos.mpr (hx01 b (ha.trans hab)).2).ne']
  linarith only [h]

/-- Lemma 5: upper bound on the saturation term in the algebraic spending test.
For the fixed observation time `t`, split the path where it reaches
`z = x0 * exp ((1-lam)*w)`. No prior bound on `J` is assumed. -/
theorem correction_bound {q x0 sig lam t : ℝ} {x : ℝ → ℝ}
    (hq : 0 < q) (hx0 : 0 < x0) (hsig : 0 < sig)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hx : ∀ u ≥ 0, HasDerivAt x (q * x u * (1 - x u) * (x u / x0) ^ sig) u)
    (hx01 : ∀ u ≥ 0, 0 < x u ∧ x u < 1) (hstart : x 0 = x0) (ht : 0 ≤ t) :
    let w := log (x t / x0)
    q * t - (1 - exp (-sig * w)) / sig ≤
      log ((1 - x0) / (1 - x0 * exp ((1 - lam) * w))) +
      exp (-sig * (1 - lam) * w) * log ((1 - x0 * exp ((1 - lam) * w)) / (1 - x t)) := by
  let J (u : ℝ) := q * u - (1 - exp (-sig * log (x u / x0))) / sig
  let w := log (x t / x0)
  let z := x0 * exp ((1 - lam) * w)
  change J t ≤ log ((1 - x0) / (1 - z)) + exp (-sig * (1 - lam) * w) * log ((1 - z) / (1 - x t))
  have hJ (u : ℝ) (hu : 0 ≤ u) : HasDerivAt J (q * x u) u :=
    time_identity_deriv_at hx0 hsig (hx u hu) (hx01 u hu).1
  have hJzero : J 0 = 0 := by simp [J, hstart, hx0.ne']
  have hmono : MonotoneOn x (Ici 0) := by
    apply monoOn_of_nonneg_derivative (convex_Ici (𝕜 := ℝ) 0) hx
    intro u hu
    exact mul_nonneg (mul_nonneg (mul_nonneg hq.le (hx01 u hu).1.le) (sub_nonneg.mpr (hx01 u hu).2.le))
      (Real.rpow_nonneg (div_nonneg (hx01 u hu).1.le hx0.le) _)
  have hx0t : x0 ≤ x t := hstart ▸ hmono (show (0 : ℝ) ≤ 0 from le_rfl) ht ht
  have hw0 : 0 ≤ w := Real.log_nonneg ((one_le_div hx0).mpr hx0t)
  have hzlo : x 0 ≤ z := by
    rw [hstart]
    exact le_mul_of_one_le_right hx0.le (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam1.le) hw0))
  have hzhi : z ≤ x t := calc
    z ≤ x0 * exp w := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hlam.le hw0] : (1 - lam) * w ≤ w)) hx0.le
    _ = x t := by
      rw [show exp w = x t / x0 from Real.exp_log (div_pos (hx01 t ht).1 hx0)]
      field_simp [hx0.ne']
  have hcont : ContinuousOn x (Icc 0 t) := fun u hu => (hx u hu.1).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc ht hcont (show z ∈ Icc (x 0) (x t) from ⟨hzlo, hzhi⟩)
  have hleft := correction_increment hq hx0 hsig hx hx01 hJ hmono (a := 0) le_rfl hs.1
  simp only [hstart, div_self hx0.ne', log_one, mul_zero, exp_zero, one_mul, hJzero, sub_zero, hsz] at hleft
  have hright := correction_increment hq hx0 hsig hx hx01 hJ hmono hs.1 hs.2
  have hzratio : z / x0 = exp ((1 - lam) * w) := by
    dsimp only [z]
    field_simp [hx0.ne']
  rw [hsz, hzratio, Real.log_exp, ← mul_assoc (-sig) (1 - lam) w] at hright
  linarith only [hleft, hright]

end Jevons
