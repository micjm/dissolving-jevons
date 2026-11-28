# Jevons after launch: the paper proof

This is the mathematical core of the proof document (Sections 2 to 4), reproduced for local work.
Status: written and numerically checked by one author. Not reviewed by anyone else. Nothing compiled in Lean.

## 2. Setup

Two worlds share one technology and one starting point. In the learning world, price falls as the
technology spreads. In the frozen world, price stays at its launch level. Jevons, in the causal sense
used here, means total spending is higher in the learning world on the same date.

### Notation

| Symbol | Meaning | Range |
| --- | --- | --- |
| x(t) | Adoption share in the learning world | 0 < x < 1 |
| y(t) | Adoption share in the frozen world | 0 < y < 1 |
| x0 | Common starting share | 0 < x0 < 1/2 |
| m = x / x0 | Adoption multiple since the start | m ≥ 1 |
| q | Word-of-mouth rate | q > 0 |
| β | Learning exponent: price falls as m^(−β) | 0 < β < 1 |
| ε_s | Adoption-speed response to price | ε_s > 0 |
| ε_u | Usage response to price | 0 ≤ ε_u < 1 |
| σ = β·ε_s | Speed exponent | σ > 0 |
| λ = β·(1 − ε_u) | Loss exponent | 0 < λ < 1 |
| R(t) | Spending in the learning world divided by spending in the frozen world | R > 0 |

### Model A: price tied to adoption

```latex
\begin{aligned}
P &= P_0\, m^{-\beta}, \qquad u = u_0\,(P/P_0)^{-\varepsilon_u} \\
x' &= q\,x\,(1-x)\,(P/P_0)^{-\varepsilon_s} = q\,x\,(1-x)\,m^{\sigma}, \qquad x(0)=x_0 \\
y' &= q\,y\,(1-y), \qquad y(0)=x_0 \\
R(t) &= \frac{P\,u\,x}{P_0\,u_0\,y} = \frac{x(t)}{y(t)}\; m(t)^{-\lambda}
\end{aligned}
```

### Premises

1. Diffusion with word of mouth: both worlds follow the logistic equation; the claim covers x ≤ 1/2.
2. Costs fall with experience: a fixed share per doubling, 0 < β < 1.
3. Price follows cost.
4. Adoption speed responds to price: ε_s > 0, at any size.
5. Usage never falls when price falls: ε_u ≥ 0. (ε_u ≥ 1 is the classical elastic case, excluded as trivial.)
6. Cost declines begin with the first adopters: both worlds start at x0 with price P0.
7. Launch ends before the midpoint: x0·m₁ ≤ 1/2 (m₁ defined below).

## 3. Theorem A

### 3.1 Definitions

```latex
\begin{aligned}
h(m) &= (1-\lambda)\ln m \;-\; \frac{1-m^{-\sigma}}{\sigma} \\
m_t &= (1-\lambda)^{-1/\sigma} \\
m^* &= \text{the root of } h \text{ in } (m_t,\infty), \qquad m^* = e^{v^*/\sigma},\quad 1-e^{-v^*} = (1-\lambda)\,v^* \\
m_1 &= \text{the root in } (m_t,\infty) \text{ of }\; h(m) = \ln 2\cdot m^{-\sigma(1-\lambda)} \\
z &= x_0\,m^{1-\lambda} \;=\; x\,m^{-\lambda} \\
D(m) &= (1-\lambda)(1-x_0 m)\,m^{\sigma} \;-\; \bigl(1-x_0 m^{1-\lambda}\bigr) \\
\bar{x} &= \frac{\sigma}{1+\sigma}\Bigl(\frac{1-\lambda}{2}\Bigr)^{1/\sigma}
\end{aligned}
```

### 3.2 Statement

**Theorem A.** In Model A:

1. **Guaranteed window.** If x0·m₁ ≤ 1/2, then R(t) > 1 at every time with x0·m₁ ≤ x(t) ≤ 1/2.
2. **Single crossover.** If σ ≥ 1 or x0 ≤ x̄, then R = 1 at most once in the first half after t = 0.
   R < 1 before that time and R > 1 after it, up to x = 1/2.
3. **Launch length.** At any crossover, with multiple m_c, share x_c and z_c = x0·m_c^(1−λ):

```latex
-\ln\frac{1-x_0}{1-z_c} \;\le\; h(m_c) \;\le\; m_c^{-\sigma(1-\lambda)}\,\ln\frac{1-z_c}{1-x_c}
```

   Both bounds tend to 0 as x0 → 0, and the first crossover multiple tends to m*.

**Corollary (launch and post-launch).** Suppose x0·m₁ ≤ 1/2, and σ ≥ 1 or x0 ≤ x̄. Then there is exactly
one crossover multiple m_c, with 1 < m_c < m₁. Spending is lower in the learning world for 1 < m < m_c,
and higher for m > m_c up to 50% adoption.

### 3.3 Lemmas

**Lemma 1 (shape of h).** h(1) = 0. h is strictly decreasing on [1, m_t] and strictly increasing on
[m_t, ∞), and h(m) → ∞. So h < 0 on (1, m*) and h > 0 on (m*, ∞). The threshold m₁ exists, is unique,
and m₁ > m*.

*Proof.* h′(m) = (1 − λ − m^(−σ))/m, negative for m < m_t and positive for m > m_t. The second term of h
is bounded by 1/σ and the first is unbounded, so h → ∞. For m₁, let f(m) = h(m) − ln 2·m^(−σ(1−λ)).
On [m_t, ∞), h increases and the subtracted term decreases, so f is strictly increasing. f(m_t) < 0 and
f → ∞, so f has one root m₁. Since f(m*) < 0, m₁ > m*. ∎

**Lemma 2 (log-odds).** Both equations have unique solutions for all t ≥ 0, with values in (0, 1), strictly
increasing. Writing ω(v) = v/(1 − v):

```latex
\frac{d}{dt}\ln\omega(y) = q, \qquad \frac{d}{dt}\ln\omega(x) = q\,m^{\sigma}, \qquad\text{so}\qquad \omega(y(t)) = \omega(x_0)\,e^{qt}
```

*Proof.* The right-hand sides are continuously differentiable on (0, ∞), and 0 and 1 are constant
solutions, so solutions starting in (0, 1) stay there and exist for all time. The derivative of ln ω(v)
is v′/(v(1 − v)). ∎

**Lemma 3 (time identity).** For all t ≥ 0:

```latex
q\,t \;=\; \frac{1-m^{-\sigma}}{\sigma} \;+\; J(x), \qquad J(x) = \int_{x_0}^{x}\frac{(x_0/\xi)^{\sigma}}{1-\xi}\,d\xi
```

*Proof.* Both sides are 0 at t = 0. The derivative of the right side is
m^(−σ)·x′/x + m^(−σ)·x′/(1 − x) = m^(−σ)·x′/(x(1 − x)) = q. ∎

**Lemma 4 (exact test).** Let G(x) = h(m) + C(x), with C(x) = ln((1 − x0)/(1 − z)) − J(x).
Then R > 1 iff G > 0, R = 1 iff G = 0, R < 1 iff G < 0.

*Proof.* R > 1 means y < z. Since ω is increasing, this is ω(x0)·e^(qt) < z/(1 − z). Taking logs and
using ln z − ln x0 = (1 − λ) ln m, it becomes qt < (1 − λ) ln m + ln((1 − x0)/(1 − z)). Substituting
Lemma 3 for qt gives G > 0. The other cases are identical. ∎

**Lemma 5 (bounds on the saturation correction).** For m ≥ 1:

```latex
-\,m^{-\sigma(1-\lambda)}\,\ln\frac{1-z}{1-x} \;\le\; C(x) \;\le\; \ln\frac{1-x_0}{1-z}
```

*Proof.* x0 ≤ z ≤ x, and ln((1 − x0)/(1 − z)) is the integral of 1/(1 − ξ) from x0 to z. So

```latex
C(x) = \int_{x_0}^{z}\frac{1-(x_0/\xi)^{\sigma}}{1-\xi}\,d\xi \;-\; \int_{z}^{x}\frac{(x_0/\xi)^{\sigma}}{1-\xi}\,d\xi
```

The first integrand lies between 0 and 1/(1 − ξ). In the second, (x0/ξ)^σ ≤ (x0/z)^σ = m^(−σ(1−λ)). ∎

### 3.4 Proof of Theorem A

**Part 1.** Let m ≥ m₁ and x ≤ 1/2. Then (1 − z)/(1 − x) ≤ 2(1 − z) < 2. By Lemma 5 and the definition of m₁:

```latex
G \;\ge\; h(m) - m^{-\sigma(1-\lambda)}\ln\frac{1-z}{1-x} \;>\; h(m) - \ln 2\cdot m^{-\sigma(1-\lambda)} \;\ge\; 0
```

By Lemma 4, R > 1. ∎

**Part 2.** Let φ = ln R. Differentiating, and using −(1 − y) = −(1 − z) + (y − z):

```latex
\varphi' \;=\; q\bigl[(1-\lambda)(1-x)\,m^{\sigma} - (1-y)\bigr] \;=\; q\bigl[D(m) + (y - z)\bigr]
```

φ > 0 exactly when y < z, and φ = 0 exactly when y = z.

*Step 1: D is strictly increasing while x ≤ σ/(1 + σ).* Its derivative is
(1 − λ)·m^(σ−1)·[σ(1 − x) − x] + (1 − λ)·x0·m^(−λ). The bracket is non-negative there and the last term is positive.

*Step 2: D > 0 when σ/(1 + σ) ≤ x ≤ 1/2.* If σ ≥ 1, Step 1 already covers the whole first half and this
step is not needed. If σ < 1 and x0 ≤ x̄, then m ≥ σ/((1 + σ)·x0) ≥ (2/(1 − λ))^(1/σ), so
(1 − λ)(1 − x)·m^σ ≥ 1 > 1 − z.

*Step 3.* D(1) = −λ(1 − x0) < 0. With Steps 1 and 2, the set where D > 0 in the first half is an interval
(m_D, 1/(2·x0)], possibly empty, and D ≤ 0 below it.

*Step 4.* φ(0) = 0 and φ′(0) = q·D(1) < 0, so φ < 0 just after the start. If φ never returns to 0 in the
first half, there is nothing to prove. Otherwise let t_c be the first return. φ < 0 before t_c, so
φ′(t_c) ≥ 0. At t_c, y = z, so φ′(t_c) = q·D(m_c) ≥ 0. Hence m_c ≥ m_D, and D > 0 at every later time in
the first half.

*Step 5: φ > 0 after t_c.* First, φ > 0 at times arbitrarily close after t_c. If instead φ ≤ 0 on an
interval after t_c, then y ≥ z there, so φ′ ≥ q·D > 0, and φ would rise above φ(t_c) = 0, a contradiction.
Now suppose φ returned to 0 at a later time, and take the first such time t₂ after a point where φ > 0.
Then φ′(t₂) ≤ 0. But y = z at t₂, so φ′(t₂) = q·D(m(t₂)) > 0, a contradiction. ∎

**Part 3.** At a crossover G = 0, so h(m_c) = −C(x_c), and Lemma 5 gives the stated bounds. For the limit, fix ε > 0.

*Above.* At m = m* + ε, Lemma 5 gives G ≥ h(m* + ε) + ln(1 − x0·(m* + ε)). The first term is a positive
constant and the second tends to 0. So for small x0, R > 1 at m* + ε, and the first crossover is at or
below m* + ε.

*Below.* Write w = ln m and w₂ = ln(m* − ε). As a function of w, h is convex with h = 0 at w = 0, so
h ≤ −κ·w on [0, w₂], where κ = −h(m* − ε)/w₂ > 0. Also
ln((1 − x0)/(1 − z)) ≤ (z − x0)/(1 − z) ≤ x0·(1 − λ)·w·e^((1−λ)w₂)/(1 − x0·m*).
By Lemma 5, G ≤ w·[−κ + x0·(1 − λ)·e^((1−λ)w₂)/(1 − x0·m*)], negative for small x0.
So R < 1 for all 1 < m ≤ m* − ε.

Together, the first crossover lies in (m* − ε, m* + ε] for small x0. ∎

**Proof of the Corollary.** R < 1 just after the start and R > 1 at m₁ by Part 1, so a crossover exists
below m₁. Part 2 makes it unique and gives the two phases. ∎

### 3.5 Growth-phase special case

**Proposition 1.** Drop the saturation factors, so x′ = q·x·m^σ and y′ = q·y. Then ln R = h(m) exactly.
So R > 1 iff m > m*.

*Proof.* ln(y/x0) = qt, and Lemma 3 holds without J, so qt = (1 − m^(−σ))/σ. Then
ln R = ln m − qt − λ·ln m = h(m). ∎

### 3.6 Numbers

Market multiple = market size / initial adopter base = 1/x0.

| β | ε_s | ε_u | m* | Launch doublings | Proven sufficient multiple, 2·m₁ | Smallest multiple in simulation |
| --- | --- | --- | --- | --- | --- | --- |
| 0.32 | 1.0 | 0 | 13.3 | 3.7 | 74 | 44 |
| 0.32 | 0.5 | 0.5 | 9.46 | 3.2 | 109 | 38 |
| 0.32 | 0.5 | 0 | 177 | 7.5 | 1,200 | 831 |
| 0.32 | 0.25 | 0 | 31,300 | 14.9 | 248,000 | 190,000 |
| 0.32 | 0.5 | 0.8 | 2.31 | 1.2 | 42 | 5.6 |
| 0.32 | 1.0 | 0.8 | 1.52 | 0.6 | 14 | 3.2 |
| 0.15 | 1.0 | 0 | 9.29 | 3.2 | 117 | 38 |
| 0.15 | 0.5 | 0.5 | 8.22 | 3.0 | 337 | 37 |

## 4. Learning on cumulative usage

### 4.1 Model U

Q is cumulative usage, L = ln(P0/P). Units: launch usage per adopter is 1. 0 < b < 1.

```latex
\begin{aligned}
L &= b\,\ln(Q/Q_0), \qquad Q' = x\,e^{\varepsilon_u L}, \qquad Q(0)=Q_0 \\
x' &= q\,x\,(1-x)\,e^{\varepsilon_s L}, \qquad y' = q\,y\,(1-y), \qquad x(0)=y(0)=x_0 \\
R &= \frac{x}{y}\,e^{-(1-\varepsilon_u)L}
\end{aligned}
```

### 4.2 Reduction to Model A in the growth phase

**Proposition 2.** Drop the saturation factors in Model U, and start on the natural path:

```latex
Q_0 = \frac{x_0\,(1 - b\,\varepsilon_u + b\,\varepsilon_s)}{q}, \qquad \beta = \frac{b}{1 - b\,\varepsilon_u + b\,\varepsilon_s}
```

Then L = β·ln m at every time. So the model is exactly Model A without saturation, with learning
exponent β, and by Proposition 1 ln R = h(m). Launch ends exactly at m*, with σ = β·ε_s and λ = β·(1 − ε_u).

*Proof.* Let x solve x′ = q·x·m^(β·ε_s) and define Q = Q0·m^(β/b), so L = β·ln m. Then
Q′ = (β/b)·Q0·q·m^(β/b + β·ε_s), and x·e^(ε_u·L) = x0·m^(1 + β·ε_u). Exponents agree because
β·(1/b + ε_s − ε_u) = 1. Coefficients agree because (β/b)·Q0·q = x0. So this pair solves Model U, and
solutions are unique. ∎

Theorem A needs β < 1, which holds when b·(1 + ε_u − ε_s) < 1, so for every b ≤ 1/2.
With saturation the natural path is not exactly preserved, so Proposition 2 is exact only for the growth
phase. Simulation of the full Model U puts the crossover within 0.21% of the formula for x0 ≤ 1e-6.

### 4.3 A bound that covers saturation

**Theorem B.** In Model U, let ρ = Q′/Q and assume ρ(0) ≤ q/(1 − b·ε_u). Define

```latex
\kappa = \frac{b}{1-b\,\varepsilon_u}, \qquad a = 1-\varepsilon_u, \qquad \Phi(L) = \frac{1}{\kappa}\Bigl[L - \frac{1-e^{-\varepsilon_s L}}{\varepsilon_s}\Bigr] - a\,L
```

and let L* be the largest root of Φ(L) = ln 2. Then R(t) ≥ 1 at every time with L(t) ≥ L* and x(t) ≤ 1/2.
Also L* ≤ [(1 − b·ε_u)/ε_s + b·ln 2]/(1 − b). The natural path satisfies the assumption.

*Proof.* Step 1. ω(x) = ω(y)·e^A with A = q·∫(e^(ε_s·L) − 1)dt. This gives

```latex
R = \frac{\bigl(e^{A} + \omega(x)\bigr)\,e^{-aL}}{1+\omega(x)}, \qquad R \ge 1 \iff e^{A} \ge e^{aL} + \omega(x)\bigl(e^{aL}-1\bigr)
```

In the first half ω(x) ≤ 1, so A ≥ a·L + ln 2 is enough.

Step 2. Differentiating ln ρ = ln x + ε_u·L − ln Q gives ρ′ = ρ·[q·(1 − x)·e^(ε_s·L) − (1 − b·ε_u)·ρ].
Let ρ̄ = q·e^(ε_s·L)/(1 − b·ε_u), which never decreases. Whenever ρ > ρ̄ the bracket is negative, so ρ is
decreasing while ρ̄ is not. Since ρ(0) ≤ ρ̄(0), ρ can never get above ρ̄. Hence L′ = b·ρ ≤ κ·q·e^(ε_s·L).

Step 3. Using q ≥ L′/(κ·e^(ε_s·L)) inside A, and integrating in L:

```latex
A \;\ge\; \frac{1}{\kappa}\int_0^{L}\bigl(1-e^{-\varepsilon_s \ell}\bigr)\,d\ell \;=\; \frac{1}{\kappa}\Bigl[L - \frac{1-e^{-\varepsilon_s L}}{\varepsilon_s}\Bigr]
```

Step 4. So A − a·L ≥ Φ(L). Φ is convex, Φ(0) = 0, Φ′(0) = −a < 0, and its slope tends to
1/κ − a = (1 − b)/b > 0. So Φ ≥ ln 2 exactly on [L*, ∞). The closed-form bound follows from
(1 − e^(−ε_s·L))/ε_s ≤ 1/ε_s. ∎

## Known limits and the correction

- **Correction.** An earlier version of premise 7 said "market > 2·m* × initial base". That is false:
  with a weak price response, spending can rise above the frozen world and fall back before 50%
  (see check_fallback_example.py). The correct premise is x0·m₁ ≤ 1/2.
- **Simulation only:** exact launch length for Model U with saturation; Model U off the natural path.
- **Not covered:** responses that change with price; other diffusion shapes or a moving ceiling;
  goods bought once; anything after x = 1/2.
- **Steps worth a second look:** Part 2 Step 5 (first-return argument); Part 3 lower half (convexity
  bound near m = 1); Theorem B Step 2 (comparison of ρ with ρ̄); Lemma 2 (global existence asserted).

## Errata — 2026-11-27: scope of Part 3

In §3.2(3), the **inequalities** hold at every break-even time. The statement that **both bounds tend to zero** is about positive-time crossovers **through the midpoint**, as specified in §2. For fixed Model A parameters the first such crossover exists for all sufficiently small positive `x0`, and its multiple tends to `m*`. No separate uniqueness premise is needed in the limit: the small-base alternative in Part 2 eventually holds.

The vanishing claim cannot be extended to an arbitrary choice of later crossovers. At any crossover with `x_c ≥ 1/2`, `m_c ≥ 1/(2x0)`; hence along a family of such crossovers `m_c → ∞` and `h(m_c) → ∞`. The displayed upper bound is at least `h(m_c)`, so it also diverges. This conditional statement is formalized as `upperBound_atTop_of_late_crossover`; it does not assume or prove that a later crossover exists for purposes of the launch result.
