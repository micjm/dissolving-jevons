import Mathlib

namespace Jevons

open Real

/-- The growth-phase log spending ratio at log multiple `w`. -/
noncomputable def hw (lam sig w : ℝ) : ℝ :=
  (1 - lam) * w - (1 - exp (-sig * w)) / sig

/-- Log multiple at the minimum of `hw`. -/
noncomputable def wTurn (lam sig : ℝ) : ℝ := -log (1 - lam) / sig

/-- Total spending in the learning world relative to spending at the frozen price. -/
noncomputable def spendingRatio (lam x0 x y : ℝ) : ℝ := x / y * (x / x0) ^ (-lam)

end Jevons
