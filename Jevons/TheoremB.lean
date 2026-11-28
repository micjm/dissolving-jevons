import Jevons.TheoremBDynamics
import Jevons.TheoremBThreshold
import Jevons.GrowthPhase

/-! # Theorem B (§4.3): cumulative-usage learning with saturation

Combines Steps 1–3 (`Jevons.TheoremBDynamics`) with the threshold characterization
(`Jevons.TheoremBThreshold`) to prove that in Model U, once `L(t) ≥ L*` in the first
half `x(t) ≤ 1/2`, total spending is strictly higher than at the frozen launch price
(hence `R(t) ≥ 1` as stated in `PROOF.md`). Also proves that the natural starting path
from Proposition 2 satisfies the initial-rate hypothesis. -/

namespace Jevons

open Real

/-- **Theorem B (strict form).** Under Model U with initial cumulative-usage growth rate
`ρ(0) = x0 / Q0 ≤ q / (1 - b * epsU)`, spending is strictly higher than at the frozen
launch price at every forward time with `L(t) ≥ thresholdB b epsU epsS` and `x(t) ≤ 1/2`. -/
theorem theoremB_strict {b epsU epsS q x0 Q0 : ℝ} {x y Q : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * exp (epsS * (b * log (Q t / Q0)))) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (x t * exp (epsU * (b * log (Q t / Q0)))) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1)
    (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hQpos : ∀ t ≥ 0, 0 < Q t)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) (hQstart : Q 0 = Q0)
    (hrho0 : x0 / Q0 ≤ q / (1 - b * epsU)) :
    ∀ t ≥ 0, thresholdB b epsU epsS ≤ b * log (Q t / Q0) → x t ≤ 1 / 2 →
      1 < modelUSpendingRatio epsU (x t) (y t) (b * log (Q t / Q0)) := by
  have hQ0 : 0 < Q0 := hQstart ▸ hQpos 0 le_rfl
  have hrho0' : usageRate epsU Q0 b (x 0) (Q 0) ≤ q / (1 - b * epsU) := by
    simpa [usageRate, hxstart, hQstart, div_self hQ0.ne'] using hrho0
  have hstart : y 0 = x 0 := hystart.trans hxstart.symm
  have hA := logOddsGap_ge_bound hb hb1 heu1 hes hq hQ0 hx hy hQ hx01 hy01 hQpos hstart hQstart hrho0'
  have hLstar_pos : 0 < thresholdB b epsU epsS := (thresholdB_spec hb hb1 heu1 hes).1
  intro t ht hLge hhalf
  have hL_nonneg : 0 ≤ b * log (Q t / Q0) := hLstar_pos.le.trans hLge
  have hphi : log 2 ≤ phiB b epsU epsS (b * log (Q t / Q0)) :=
    (log_two_le_phiB_iff hb hb1 heu1 hes hL_nonneg).mpr hLge
  have hinvk : 1 / kappaB b epsU = (1 - b * epsU) / b := by
    unfold kappaB
    rw [one_div_div]
  have hgap : (1 - epsU) * (b * log (Q t / Q0)) + log 2 ≤ logOddsGap (x t) (y t) := by
    have hAt := hA t ht
    unfold phiB at hphi
    rw [hinvk] at hphi
    linarith
  exact one_lt_modelUSpendingRatio_of_gap (hx01 t ht).1 hhalf (hy01 t ht).1 (hy01 t ht).2 hgap

/-- **Theorem B (§4.3).** Non-strict paper statement: `1 ≤ R(t)` at every forward time
with `L(t) ≥ L*` and `x(t) ≤ 1/2`. -/
theorem theoremB {b epsU epsS q x0 Q0 : ℝ} {x y Q : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q)
    (hx : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * exp (epsS * (b * log (Q t / Q0)))) t)
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (x t * exp (epsU * (b * log (Q t / Q0)))) t)
    (hx01 : ∀ t ≥ 0, 0 < x t ∧ x t < 1)
    (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hQpos : ∀ t ≥ 0, 0 < Q t)
    (hxstart : x 0 = x0) (hystart : y 0 = x0) (hQstart : Q 0 = Q0)
    (hrho0 : x0 / Q0 ≤ q / (1 - b * epsU)) :
    ∀ t ≥ 0, thresholdB b epsU epsS ≤ b * log (Q t / Q0) → x t ≤ 1 / 2 →
      1 ≤ modelUSpendingRatio epsU (x t) (y t) (b * log (Q t / Q0)) := fun t ht hLge hhalf =>
  (theoremB_strict hb hb1 heu1 hes hq hx hy hQ hx01 hy01 hQpos hxstart hystart hQstart hrho0
    t ht hLge hhalf).le

/-- The natural starting path `Q0 = naturalQ0 b epsU epsS q x0` from Proposition 2
strictly satisfies Theorem B's initial-rate assumption `x0 / Q0 ≤ q / (1 - b * epsU)`. -/
theorem natural_path_satisfies_theoremB {b epsU epsS q x0 : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (heu1 : epsU < 1) (hes : 0 < epsS) (hq : 0 < q) (hx0 : 0 < x0) :
    x0 / naturalQ0 b epsU epsS q x0 ≤ q / (1 - b * epsU) := by
  have h1 : 0 < 1 - b * epsU := by
    have : b * epsU < b := by simpa only [mul_one] using mul_lt_mul_of_pos_left heu1 hb
    linarith
  have h2 : 1 - b * epsU < 1 - b * epsU + b * epsS := by linarith [mul_pos hb hes]
  have hC : 0 < 1 - b * epsU + b * epsS := h1.trans h2
  have heq : x0 / naturalQ0 b epsU epsS q x0 = q / (1 - b * epsU + b * epsS) := by
    unfold naturalQ0
    field_simp [hx0.ne', hC.ne', hq.ne']
  rw [heq]
  exact (div_lt_div_of_pos_left hq h1 h2).le

end Jevons
