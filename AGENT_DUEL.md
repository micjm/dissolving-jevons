# Agent Duel: what happened each turn

The author reports using Astra 6.2 and Gemini 4 Neon for the formalization and recalls that Astra won most rounds. The project contains the resulting proofs and the sequence of requests, but no per-turn vote record. The table summarizes the work, not votes; no numerical score is claimed.

| Turn | Request | Outcome |
| --- | --- | --- |
| 1 | Take over from the handoff | Proved the spending guarantee from the launch threshold through 50% adoption (Theorem A, Part 1). |
| 2 | Continue | Proved when there can be at most one crossover and when one must occur (Part 2 and the corollary). |
| 3 | Do Part 3 | Proved the limit of the first crossover as the starting market share shrinks; clarified why the same limit does not describe late crossovers. |
| 4 | Take the next step | Formalized the two growth-phase propositions and the spending guarantee for learning from cumulative use (Theorem B). |
| 5 | Check completion and write a short README | Removed an unnecessary all-future-time assumption from the growth-phase proofs, rebuilt the project, and summarized the results. |
| 6 | Restate the premises and conclusion | Set out the seven premises in plain language and distinguished spending on the same date from spending growth over time. |
| 7 | Revise premise 5 and explain Lean | Clarified why an individual buyer’s bill can fall and what a proof checker can and cannot establish. |

For the mathematical results and reproduction commands, see the [verification notes](NOTES.md).
