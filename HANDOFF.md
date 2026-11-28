# Handoff: formalise "Jevons after launch" in Lean 4

> **Milestone update (2026-11-27):** All layers of the build plan — Theorem A (Parts 1–3 and Corollary), Propositions 1–2, and Theorem B — now build in Lean 4 with no proof placeholders. See [NOTES.md](NOTES.md) for commands, proof notes, and axiom audits, and the dated erratum in [PROOF.md](PROOF.md) on Part 3's scope. The handoff below records the starting state.

Read this file first. It tells you what the project is, what exists, and what to do next.

## Goal

Produce a Lean 4 / Mathlib proof, compiling with no `sorry`, of **Theorem A, Part 1** in `PROOF.md`:

> In Model A, if x0·m₁ ≤ 1/2, then the spending ratio R(t) > 1 at every time with x0·m₁ ≤ x(t) ≤ 1/2.

That is the first milestone. Parts 2 and 3, Propositions 1 and 2, and Theorem B come after it, and only
if the owner asks for them.

## What the result says, in plain words

A technology spreads by word of mouth. Its cost falls with experience, price follows cost, and lower
prices make it spread faster by any positive amount. Compare it with the same technology at a frozen
launch price. After a launch phase, and through 50% adoption, total spending is higher in the
falling-price world than in the frozen-price world. No demand elasticity is assumed to exceed 1.

## Files

| File | What it is |
| --- | --- |
| `HANDOFF.md` | This file |
| `PROOF.md` | The paper proof: models, definitions, lemmas, Theorems A and B, Propositions 1 and 2 |
| `JevonsAfterLaunch.lean` | Draft Lean statements, all `sorry`. NEVER COMPILED. Expect errors. |
| `check_*.py` | Numerical checks of every lemma and theorem (Python 3, numpy, scipy) |
| `results.txt` | Output of one full run of the check scripts |
| `README.txt` | One line per script |

## Status

- The paper proof was written by one author (an AI assistant) and checked numerically on up to 1,200
  parameter sets. No check contradicts a proven statement.
- Nobody else has reviewed it. Treat every step as unverified until Lean accepts it.
- The checks overturned one earlier claim: "market > 2·m* × initial base" is NOT sufficient. The correct
  premise is x0·m₁ ≤ 1/2. `PROOF.md` already uses the correct one.
- Lean and Mathlib were not available where this was written, so nothing has been compiled.

## Design choices to keep

1. **Do not formalise existence of ODE solutions.** Take x, y : ℝ → ℝ as functions assumed to satisfy the
   equations via `HasDerivAt`, and prove the conclusion from those hypotheses.
2. **Work in w = ln m.** Then h(m) becomes hw(w) = (1 − λ)·w − (1 − exp(−σ·w))/σ, which avoids real powers.
3. **Avoid the integral J where possible.** Define J(t) := q·t − (1 − m^(−σ))/σ, prove its derivative is
   q·x, and get the bound of Lemma 5 by comparing derivatives of two functions of t that agree at t = 0.

## Build order

| Layer | Content | Paper source | Difficulty |
| --- | --- | --- | --- |
| 2 | From three integrated facts to R > 1. Pure inequalities in exp and log. | Lemma 4, Lemma 5 lower bound, Part 1 | Low to moderate |
| 1 | Shape of h: derivative, turning point, unique positive root, signs | Lemma 1 | Moderate |
| 3a | Frozen world: log-odds linear in time | Lemma 2 | Moderate |
| 3b | Time identity and the bound on J | Lemma 3, Lemma 5 | Moderate to hard |
| 4 | Assemble Theorem A, Part 1 from ODE hypotheses | Section 3.4 | Low once layers exist |
| 5 | Single crossover | Part 2 | Hard |
| 6 | Limit of the launch multiple | Part 3 | Hard |
| 7 | Theorem B | Section 4.3 | Hard |

Start with Layer 2: it needs no calculus and fixes the exact hypotheses the later layers must deliver.

## Steps

1. Set up a Lean 4 project with Mathlib, following the current Mathlib instructions for new projects,
   and fetch the prebuilt cache. Confirm `import Mathlib` builds.
2. Put `JevonsAfterLaunch.lean` in the project and get it to parse with every proof still `sorry`.
   Fix statements as needed. Keep a note of every change in `NOTES.md`.
3. Prove Layer 2 (`spending_ratio_gt_one`).
4. Prove Layer 1, then 3a, then 3b.
5. State and prove the assembled theorem (Layer 4) directly from the `HasDerivAt` hypotheses on x and y.
6. Stop and report. Do not start Layers 5 to 7 unless asked.

## Rules

- **Never weaken a statement silently.** If a lemma needs an extra hypothesis, add it, record it in
  `NOTES.md`, and say whether the paper proof has the same gap. A missing hypothesis in Lean is very
  likely a gap in `PROOF.md` too, and the owner wants to know.
- **If a statement looks false, test it numerically before spending time on a proof.** The check scripts
  show how each quantity is computed. A false restatement usually fails on the parameter grid at once.
- **No `sorry`, no `axiom`, no `native_decide`** in anything reported as done. Run `#print axioms` on the
  final theorem and include the output in the report.
- **Do not edit `PROOF.md`** except to append a dated "Errata" section at the end.
- Lemma names from Mathlib in this handoff are from memory and may be wrong. Search the library.

## Definition of done for the first milestone

- The project builds with no errors and no `sorry` in Layers 1 to 4.
- The final theorem's hypotheses are exactly: parameter ranges, `HasDerivAt` for x and y, values in
  (0, 1), common start x0, and x0·m₁ ≤ 1/2 with m₁ characterised as in Lemma 1.
- `#print axioms` shows only the standard Lean and Mathlib axioms.
- `NOTES.md` lists every deviation from `PROOF.md`.

## Prompt to start with

> Read HANDOFF.md and PROOF.md in this folder. Set up a Lean 4 project with Mathlib here, get
> JevonsAfterLaunch.lean to parse, then work through the build order in HANDOFF.md, starting with
> Layer 2. Follow the rules in HANDOFF.md. Stop after the first milestone and report what compiled,
> what changed from the paper proof, and the output of #print axioms.
