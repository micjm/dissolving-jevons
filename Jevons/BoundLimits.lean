import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Vanishing bounds in Theorem A, Part 3

At zero launch share the two log ratios have argument `1`. Positivity of the
limiting multiple suffices for continuity of the real powers, even for
arbitrary real `lam` and `sig`.
-/

namespace Jevons

open Filter Real
open scoped Topology

/-- Both bounds are jointly continuous in the launch share and the multiple at `(0, M)`. -/
theorem continuousAt_part3Bounds (lam sig : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousAt (fun p : ℝ × ℝ => -log ((1 - p.1) / (1 - p.1 * p.2 ^ (1 - lam)))) (0, M) ∧
    ContinuousAt (fun p : ℝ × ℝ => p.2 ^ (-sig * (1 - lam)) *
      log ((1 - p.1 * p.2 ^ (1 - lam)) / (1 - p.1 * p.2))) (0, M) := by
  have hx : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, M) := continuous_fst.continuousAt
  have hm : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, M) := continuous_snd.continuousAt
  have hp (r : ℝ) := hm.rpow_const (p := r) (Or.inl hM.ne')
  have ha := continuousAt_const (y := (1 : ℝ)) |>.sub hx
  have hb := continuousAt_const (y := (1 : ℝ)) |>.sub (hx.mul (hp (1 - lam)))
  have hc := continuousAt_const (y := (1 : ℝ)) |>.sub (hx.mul hm)
  exact ⟨((ha.div hb (by simp)).log (by simp)).neg,
    (hp (-sig * (1 - lam))).mul ((hb.div hc (by simp)).log (by simp))⟩

/-- Along any filter, convergence of just the launch shares and multiples suffices
for both Part 3 bounds to vanish. For fixed `M`, use `m := fun _ => M` and
`tendsto_const_nhds` as the last argument. -/
theorem tendsto_part3Bounds {ι : Type*} {l : Filter ι} (lam sig : ℝ) {M : ℝ}
    {x0 m : ι → ℝ} (hM : 0 < M) (hx0 : Tendsto x0 l (𝓝 0)) (hm : Tendsto m l (𝓝 M)) :
    Tendsto (fun i => -log ((1 - x0 i) / (1 - x0 i * m i ^ (1 - lam)))) l (𝓝 0) ∧
    Tendsto (fun i => m i ^ (-sig * (1 - lam)) *
      log ((1 - x0 i * m i ^ (1 - lam)) / (1 - x0 i * m i))) l (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := continuousAt_part3Bounds lam sig hM
  have h := hx0.prodMk_nhds hm
  constructor
  · simpa [Function.comp_def] using h₁.tendsto.comp h
  · simpa [Function.comp_def] using h₂.tendsto.comp h

end Jevons
