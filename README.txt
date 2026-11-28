For the premises and conclusions in plain language, see README.md.
File index and numerical checks (Python 3 with numpy and scipy):

check_theorem_a.py        Theorem A: exact test (Lemma 4), lower bound (Lemma 5), Part 1 window. 900 parameter sets.
check_theorem_a_part2.py  Lemma 3 identity, Lemma 1 shape of h, independent time integration of the ODEs.
check_theorem_a_part3.py  Two-sided bound on the saturation correction; convergence of the crossover to m*.
check_single_crossing.py  Theorem A Part 2: derivative identity, monotonicity of D, single crossover. 1,200 sets.
check_fallback_example.py Fall-back examples outside the premises, with an independent integrator.
check_market_size.py      Proven and simulated market-size requirements.
check_usage_learning.py   Proposition 2 (exact reduction) and Model U with saturation.
check_theorem_b.py        Theorem B: the three inequalities and the conclusion. 126 sets.
JevonsAfterLaunch.lean    Theorem A (Parts 1–3 & Corollary), Propositions 1–2, Theorem B, and axiom audits; imports Jevons/.
NOTES.md                  Build instructions, proof map, and differences from the handoff.
results.txt               Output of one run of every script.
HANDOFF.md                Start here: goal, status, build order and rules for the Lean work.
PROOF.md                  The paper proof (Sections 2 to 4 of the proof document).
