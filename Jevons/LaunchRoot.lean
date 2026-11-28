import Jevons.Shape
import Jevons.Crossover

namespace Jevons

open Real Set

/-- The paper's `m*`: the exponential of the unique root beyond the turning point,
not the root `m = 1` at time zero and not the sufficient threshold `m₁`. -/
noncomputable def growthMultiple (lam sig : ℝ) : ℝ :=
  exp (sInf {w | wTurn lam sig < w ∧ hw lam sig w = 0})

theorem growthMultiple_spec {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    wTurn lam sig < log (growthMultiple lam sig) ∧ hw lam sig (log (growthMultiple lam sig)) = 0 := by
  obtain ⟨w, hw', hu⟩ := exists_unique_root hlam hlam1 hsig
  have he : {v | wTurn lam sig < v ∧ hw lam sig v = 0} = {w} := by
    ext v
    exact ⟨fun hv => hu v hv, fun h => (mem_singleton_iff.mp h) ▸ hw'⟩
  simpa [growthMultiple, he] using hw'

theorem one_lt_growthMultiple {lam sig : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hsig : 0 < sig) :
    1 < growthMultiple lam sig := by
  have hp := (wTurn_pos hlam hlam1 hsig).trans (growthMultiple_spec hlam hlam1 hsig).1
  exact (one_lt_exp_iff.mpr hp).trans_eq (exp_log (exp_pos _))

/-- The six existing trajectory hypotheses, grouped so the starting share can vary.
No continuity of the trajectories *in the starting share* is required. -/
structure ModelAPath (sig q a : ℝ) (x y : ℝ → ℝ) : Prop where
  learning : ∀ t ≥ 0, HasDerivAt x (q * x t * (1 - x t) * (x t / a) ^ sig) t
  frozen : ∀ t ≥ 0, HasDerivAt y (q * y t * (1 - y t)) t
  xrange : ∀ t ≥ 0, 0 < x t ∧ x t < 1
  yrange : ∀ t ≥ 0, 0 < y t ∧ y t < 1
  xstart : x 0 = a
  ystart : y 0 = a

/-- Infimum of all strictly positive break-even times (including times past the midpoint).
Only used as a first return after proving a least element exists. -/
noncomputable def firstCrossoverTime (lam a : ℝ) (x y : ℝ → ℝ) : ℝ :=
  sInf {t | 0 < t ∧ spendingRatio lam a (x t) (y t) = 1}

noncomputable def firstCrossoverMultiple (lam a : ℝ) (x y : ℝ → ℝ) : ℝ :=
  x (firstCrossoverTime lam a x y) / a

theorem firstCrossoverTime_eq {lam a r : ℝ} {x y : ℝ → ℝ} (hr : IsFirstHalfCrossover lam a x y r) :
    firstCrossoverTime lam a x y = r := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hr.1, hr.2.2.1⟩, ?_⟩
  rintro t ⟨ht, he⟩
  exact le_of_not_gt fun h => (hr.2.2.2.1 t ht h).ne he

end Jevons
