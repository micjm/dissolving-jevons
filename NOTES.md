# Jevons after launch — formalization notes

Formalization of **Theorem A (Parts 1–3 and Corollary)**, **Propositions 1–2**, and **Theorem B** from `PROOF.md`.

## What to build

From this directory, with [Elan](https://lean-lang.org/install/) installed:

```sh
lake exe cache get
lake build
lake env lean JevonsAfterLaunch.lean
```

`lean-toolchain` pins Lean 4.28.0. The Lake manifest pins Mathlib v4.28.0 and its dependencies. The last command re-elaborates the entry point and prints the axiom audits even if the build is already up to date. The Python scripts are numerical checks, not inputs to the proof.

## Verification

`lake build` succeeded for all three parts of Theorem A, the launch corollary, the Part 3 scope check, Propositions 1–2, and Theorem B. The entry point prints:

```text
'Jevons.theoremA_part1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremA_part1_modelA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremA_part2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.launch_crossover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremA_part3_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.eventually_firstCrossover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremA_part3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremA_part3_bound_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.upperBound_atTop_of_late_crossover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition1_log_spendingRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition1_spendingRatio_gt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition2_logPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition2_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition2_beta_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition2_beta_lt_one_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.proposition2_from_modelA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.thresholdB_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.thresholdB_le_closedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.usageRate_le_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.logOddsGap_ge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremB_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jevons.natural_path_satisfies_theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no `sorry`/`admit` placeholders, project axiom declarations, or uses of `native_decide` in the project Lean sources. Neither Part 1 nor Part 2 needed an extra mathematical premise.

## Statement and correspondence

- `Jevons.theoremA_part1` uses the reduced parameters `0 < λ < 1`, `σ > 0` and `q > 0`. `Jevons.theoremA_part1_modelA` specializes it to the primitive parameters `β`, `ε_s` and `ε_u` from §2. `spendingRatio` is literally `(x/y) * (x/x0)^(-λ)`, using real powers.
- `launchMultiple λ σ` is **defined**, not a free threshold with a postulated inequality. It is the exponential of the infimum of the set of solutions of the log-coordinate threshold equation beyond `wTurn`. `exists_unique_threshold` proves that set is a singleton for the allowed parameters, and `launchMultiple_eq_iff` characterizes the multiple uniquely. `root_lt_threshold` distinguishes this threshold from the smaller growth-phase root.
- As requested, neither existence nor uniqueness of ODE solutions is claimed. The theorem is conditional on paths solving the stated equations, taking values in `(0,1)`, with the same start. The ODE and range hypotheses are required only at `t ≥ 0`, rather than at *every real time* as in the draft. There is no assumption of path monotonicity, a time identity, a saturation estimate, or a formula for the frozen path in the final theorem.
- `0 < x0` follows from the common start and range. Since `log m₁ > wTurn > 0`, the threshold is greater than one; `x0 < 1/2` therefore follows from `x0*m₁ ≤ 1/2`. These are not additional assumptions. The global launch premise is retained to match the paper, although at an individual time it follows from the two window inequalities. Both endpoints of the window are included.

## Differences from the derivation

| Source | Lean treatment |
| --- | --- |
| Lemma 1 (`Jevons/Shape.lean`) | Work throughout in `w = log m`. Prove the turning point, strict monotonicity on each branch, divergence, the positive root and its signs, and the unique threshold on the increasing branch. |
| Lemma 2 (`Jevons/Dynamics.lean`) | For the frozen path, differentiate the normalized odds `(y/(1-y))/exp(q*t)` and show the derivative is zero. This proves the same identity without solving a logistic IVP. Keep the all-real draft identity and also prove its forward-time version. |
| Lemma 3 (`Jevons/Dynamics.lean`) | Use `J(t) = q*t - (1-exp(-σ*w))/σ`. Its zero initial value and derivative `q*x(t)` are the needed characterization. The integral representation is not assumed or needed. The draft's real-power derivative is also retained. |
| Lemma 5 (`Jevons/Correction.lean`) | Prove the side of the bound needed for Part 1. For a fixed observation time, use continuity and monotonicity to split the time interval where `x(s)=z`. On each piece, compare `J` with `-log(1-x)` multiplied by the weight at the left endpoint. This implements the paper's two integral estimates by derivative comparison, without differentiating a moving split point. |
| Lemma 4 & §3.4 (`Jevons/Spending.lean`) | Only the strict direction needed for Part 1 is used. Exponentiating the strict time comparison orders the odds and hence the shares. The strict step is `(1-z)/(1-x) < 2` because `z > 0` and `x ≤ 1/2`; it does not require being strictly past launch. The draft parameter named `hw` shadows the function, so the threshold hypothesis uses `Jevons.hw`. |

## Part 2 — classification and exact crossover

`Jevons.theoremA_part2` uses the same forward-time ODEs, common start, ranges, and reduced parameters as Part 1, **without** the launch-window assumption. It assumes the paper's disjunction `1 ≤ sig ∨ x0 ≤ smallBase lam sig`, including equality in either branch. Then either `R(t) < 1` for **all** positive times with `x(t) ≤ 1/2`, or there is an `IsFirstHalfCrossover`: a positive time with `R = 1`, strict signs before and after it, and no other positive-time equality through the midpoint. Time zero is excluded; the midpoint is included. The reduced parameters are `sig = β ε_s` and `lam = β (1 − ε_u)` as in Part 1.

- **Driver (`Jevons/CrossoverDriver.lean`).** `D(m)` is strictly increasing through `x = σ/(1+σ)`. Beyond that cutoff in the first half, the small-base bound makes `D` strictly positive. These statements prove exactly the implication needed: if `D(a) ≥ 0`, then `D(b) > 0` at every later first-half multiple. Monotonicity of `D` all the way to the midpoint is *not* assumed.
- **Comparison (`Jevons/CrossoverOdds.lean`).** Instead of the paper's `φ = log R`, use `F = log(z/(1−z)) − log(y/(1−y))`, with `z = x0 m^(1−λ)`. Since the odds are strictly increasing and `R = z/y`, the signs of `F` and `R−1` agree, including equality. Differentiation gives `F′ = q D(m)/(1−z)`. The positive factor makes the sign of the derivative independent of `y−z`.
- **No first-return assumption (`Jevons/SingleCrossing.lean`, assembled in `Jevons/Crossover.lean`).** `F(0) = 0` and `F′(0) < 0`, so there are negative values immediately after launch. If `F(a) ≥ 0` for some `a > 0`, the mean value theorem gives a nonnegative derivative strictly between zero and `a`. The driver implication then gives positive slopes on every later interval. The intermediate value theorem supplies a root when needed; the strict inequalities exclude any second root. This replaces Steps 4–5 without assuming roots are isolated or derivatives are continuous.
- **Corollary (`Jevons.launch_crossover`).** Adding `x0*m₁ ≤ 1/2` excludes the all-below case. Reachability is not an added hypothesis: `Jevons/Adoption.lean` proves the path is strictly increasing and reaches any target in `(x0,1/2]`. Until it reaches such a target, its speed is at least `q*x0/2`. At the time it reaches `x0*m₁`, Part 1 gives `R > 1`; thus the unique crossing has `1 < x(r)/x0 < m₁`.

The supplied `check_single_crossing.py` was also rerun: 1,200 parameter sets, 661 satisfying the disjunction, zero multiple crossings in those 661, and 12 multiple crossings overall. This is a numerical cross-check, not evidence used by Lean.

## Part 3 — how long is launch?

For fixed `λ, σ, q` in the Model A ranges, let `a = x0` approach zero from the right. `Jevons.theoremA_part3` proves that the first positive-time crossover multiple converges to `growthMultiple λ σ`, the paper's `m*` (not `m₁`). The input is any family of paths satisfying the original ODE, range and common-start assumptions for sufficiently small positive `a`; the paths need not depend continuously on `a`.

| Result | What is established |
| --- | --- |
| `theoremA_part3_bounds` (`Jevons/LaunchBounds.lean`) | At **every** forward-time equality `R = 1`, the literal lower and upper bounds in §3.2(3) enclose `hw λ σ (log m)`. No midpoint or uniqueness premise. `crossGap_bounds` bounds the discrepancy even away from equality: the known upper estimate on `J` gives one side, and `J′ = q*x ≥ 0`, `J(0) = 0` gives the other. |
| `eventually_firstCrossover` (`Jevons/LaunchLength.lean`) | For sufficiently small positive `a`, the infimum of the set of **all** strictly positive break-even times is attained, lies in the first half and is its unique crossing. Thus the limit is not about an unspecified root or the equality at time zero. |
| `theoremA_part3` (`Jevons/LaunchLength.lean`) | A `Tendsto` statement at `𝓝[>] 0`, with the first crossover and `m*` both defined in `Jevons/LaunchRoot.lean`. |
| `theoremA_part3_bound_limits` (`Jevons/LaunchLength.lean`) | For **any** selection of positive-time first-half crossovers, each actual bound tends to zero. This follows from eventual uniqueness and joint continuity at `(a,m) = (0,m*)`, proved in `Jevons/BoundLimits.lean`. |

**Difference from §3.4.** Choose fixed test multiples just below and just above `m*`, both greater than one. For small bases each is reached before the midpoint, and the two correction bounds there tend to zero. Thus the signs of spending minus one at the two tests agree with the opposite signs of `h`. Part 2 applies automatically for small bases (`smallBase λ σ > 0`), so the first crossing lies between the tests. This avoids both the paper's uniform convexity estimate near `m=1` and the mistake of inferring the desired positive root merely from `h → 0` (since `h(1)=0` too).

**Scope.** Only the finite inequalities are global in time. `upperBound_atTop_of_late_crossover` proves that if a family of selected crossovers instead stays at or beyond the midpoint, the upper bound tends to infinity, not zero. See the dated erratum appended to `PROOF.md`. This clarifies the midpoint restriction already stated in §2; it does not add a launch or uniqueness hypothesis to the first-crossover limit.

`check_theorem_a_part3.py` was rerun: zero bound violations in 900 parameter sets. For example, for `(β, ε_s, ε_u) = (0.32, 1, 0)` the sampled `m_c/m*` went from `1.1223` at `a=10⁻²` to `1.0009` at `a=10⁻⁴`. The numerical checks are unchanged and are not part of the proof.

## Propositions 1 and 2 — growth-phase laws (`Jevons/GrowthPhase.lean`)

**Time-domain correction.** The unsaturated model satisfies `(x(t)/x0)^(-σ) = 1 − σ q t`. Its left side is positive while the path is positive and finite, so with `q, σ > 0` the model cannot hold for all future time. The earlier Lean signatures required just such a path. The propositions now assume the equations and positivity only on a finite interval `[0,T]` and give their conclusions there; no global solution is required. This corrects the formalization of the paper’s growth phase, not the saturated theorems.

- **Proposition 1 (`proposition1_log_spendingRatio`, `proposition1_spendingRatio_gt_one_iff`).** Dropping the saturation factors `(1 - x)` and `(1 - y)` from Model A yields `log (spendingRatio lam x0 (x t) (y t)) = hw lam sig (log (x t / x0))` throughout `[0,T]`, proved by differentiating `log (y / x0) - q * t` and `q * t - (1 - exp (-sig * log (x / x0))) / sig`. For `0 < lam < 1`, `1 < R(t)` holds if and only if `growthMultiple lam sig < x t / x0`.
- **Proposition 2 (`proposition2_logPrice_eq`, `proposition2_reduction`, `proposition2_from_modelA`).** Rather than invoking a general ODE uniqueness theorem as in §4.2, the forward reduction uses the Lyapunov energy `d(t)^2` for `d(t) = (x t / Q t) * exp ((epsU - epsS) * L t) - q / (1 - b * epsU + b * epsS)`: its derivative is nonpositive and `d(0) = 0`, forcing `d ≡ 0` and hence `L t = naturalBeta b epsU epsS * log (x t / x0)` on `[0,T]`. Note that the effective loss exponent `λ = β(1 - ε_u) = b(1 - ε_u)/(1 - b ε_u + b ε_s)` already satisfies `0 < λ < 1` for all `0 < b < 1`, `ε_u < 1`, `ε_s > 0`, even when `β ≥ 1`; the criterion `β < 1 ↔ b(1 + ε_u - ε_s) < 1` and the sufficient condition `b ≤ 1/2` are also proved (`proposition2_beta_lt_one_iff`, `proposition2_beta_lt_one_of_le_half`), along with the converse construction from unsaturated Model A (`proposition2_from_modelA`).

## Theorem B — cumulative-usage learning with saturation (`Jevons/TheoremB*.lean`)

| File | Content |
| --- | --- |
| `Jevons/TheoremBThreshold.lean` | Defines `kappaB`, `phiB`, and `thresholdB := sSup {L | phiB b epsU epsS L = log 2}`. Expresses `phiB` as `(1 / kappaB) * hw (kappaB * (1 - epsU)) epsS L` to reuse `Jevons/Shape.lean`. Proves `thresholdB_spec` (positive and greatest real root), `thresholdB_eq_iff` (unique positive root), `log_two_le_phiB_iff` (on `L ≥ 0`), and `thresholdB_lt_closedForm` / `thresholdB_le_closedForm`. |
| `Jevons/TheoremBDynamics.lean` | Step 1: exact log-odds identity (`modelUSpendingRatio_eq`), equivalence (`one_le_modelUSpendingRatio_iff`), and strict first-half sufficiency (`one_lt_modelUSpendingRatio_of_gap`). Step 2: generic barrier lemma (`le_zero_of_hasDerivAt_neg_of_pos`) and `usageRate_le_barrier`. Step 3: integral-free lower bound `logOddsGap_ge_bound` via `monotoneOn_of_deriv_nonneg`. |
| `Jevons/TheoremB.lean` | Assembles `theoremB_strict` (`1 < R(t)`), `theoremB` (`1 ≤ R(t)`), and `natural_path_satisfies_theoremB`. |

**Differences from §4.3:**
- **No missing hypotheses; slightly stronger conclusions.** Neither `0 ≤ epsU` nor `L(t) ≥ 0` needs to be assumed separately (`0 < b < 1` and `epsU < 1` already yield `0 < 1 - b * epsU`, and `L(t) ≥ L* > 0`). Because `x(t) > 0` implies `ω(x) > 0`, Step 1 actually gives strict inequality `1 < R(t)` (`theoremB_strict`), and the closed-form bound on `L*` is strict (`thresholdB_lt_closedForm`).
- **Step 2 barrier comparison (flagged in `PROOF.md`).** Replaced the informal "cannot cross" wording with `le_zero_of_hasDerivAt_neg_of_pos`: if `g(t) = ρ(t) - ρ̄(t) > 0`, compactness of `[0, t]` yields a maximizer `c ∈ (0, t]` where `g(c) > 0` forces `g'(c) < 0`, contradicting maximality via a left-hand slope. No continuity of `g'` or Lipschitz/Gronwall machinery is used.
- **Step 3 without integration.** `logOddsGap (x t) (y t)` plays the role of `A(t)` directly; its excess over `(1/κ)(L - (1 - e^{-ε_s L})/ε_s)` starts at `0` and has nonnegative derivative everywhere on `[0, ∞)`.
- **Step 4 domain note.** `PROOF.md` writes `Φ ≥ ln 2` on `[L*, ∞)`; this characterization (`log_two_le_phiB_iff`) is on `[0, ∞)`, where `L(t)` lives, since `Φ(L)` also grows above `ln 2` for sufficiently negative `L` (which is why `L*` is defined as the *largest* root).

`check_usage_learning.py` (64 unsaturated sets, max error `8.9e-12`; 56 saturated runs, 0 fall-backs) and `check_theorem_b.py` (126 runs, 0 violations) were rerun as numerical cross-checks; they are not inputs to Lean. All theorems and propositions in `PROOF.md` are now formalized.
