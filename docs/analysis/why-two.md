# Why two? A first account (draft of 2026-11-30)

**Status: a draft built on other people's work, read once.** The global argument summarised here is OpenAI's
(reference [1]); what follows is our reading of it through one AI audit (`../readings/audits/oai-quintic-paper-audit.md`),
not an independent derivation. The slow-fast picture is from [3], [4], [5], [6] and our own notes. Nothing here is new
mathematics.

## The theorem and who proved it

Every classical Liénard system `ẋ = y − F(x), ẏ = −x` with `deg F ≤ 5` has at most two limit cycles, and two occurs
[1]. The Lean proof in [1] was rebuilt, statement-pinned and axiom-audited by this repository's CI
(`../quintic-check.md`). The degree-five case had been open since Lins Neto, de Melo and Pugh (1977).

## The global mechanism of [1], in five steps

1. **Arch coordinates.** On each half-plane put `u = x²/2` and use `y` as the independent variable. A half-orbit becomes
   an arch of the scalar equation `du/dy = φ(u) − y`, with `φ_±(u) = F(±√(2u))`. Even and odd parts of `F` separate:
   `φ_± = E(u) ± p(u)`, where `E` comes from the even part and `p` from the odd part.
2. **Matching.** At base height zero each arch has a half-width `r` and a midpoint `M_±(r)`. Periodic orbits are exactly
   the zeros of `Δ(r) = M_+(r) − M_−(r)`, isolated orbits are isolated zeros, and no hyperbolicity is assumed.
3. **Quadratic fit.** Every arch can be fitted, uniquely and smoothly, by the arch of a quadratic profile
   `λu + κu²/2` with the same midpoint and the same derivative of the midpoint (a global diffeomorphism). The fitted
   slope and curvature obey a transport law along the arch and move only when the fitted slope disagrees with the true
   slope at the base.
4. **Why the quadratic family.** For a quadratic profile the arch equation is a Riccati equation, so it linearises, and
   the correspondence between the two endpoints of an arch has an explicit Schwarzian derivative. That gives a sign for
   the transport coefficient (their Theorem 4.1).
5. **Sign partition.** With `p(u) = e u^{1/2} + c u^{3/2} + a u^{5/2}` and `a ≥ 0` (by a reflection), the four sign choices of
   `(e, c)` are four one-signed conditions. Three of them give at most one cycle or none. In the fourth, `e ≥ 0, c < 0`,
   the fitted curvatures satisfy `κ_+` increasing and `κ_−` decreasing in the width, and
   `Δ′ = AΔ + B(κ_+ − κ_−)` with `B > 0`: a linear equation with a monotone source has at most two zeros, multiplicity
   included.

**Why degree five, and why not six** (from the audit's reading). Degree five is used twice. The even part of a quintic
is at most quartic in `x`, hence quadratic in `u`: it lies *inside* the comparison family, so it adds nothing to the
third derivative that the sign conditions test. And the odd part has exactly three coefficients, which split into four
one-signed cases. A degree-six term adds a cubic in `u` to the even part and every sign condition then fails at large
amplitude; a degree-seven term adds a fourth odd coefficient and the partition is no longer complete. Both failures are
required, since four cycles exist in degrees six and seven ([7], [8]).

## What is counted: limit cycles, and all periodic orbits

The theorem of [1] counts **limit cycles**: periodic orbits isolated among periodic orbits. A centre has infinitely many
periodic orbits and no limit cycles, and the theorem says nothing about it (for an even `F` the matching function
vanishes identically). Our own statements count **all** periodic orbits in a window, so the two differ exactly when
there is a continuum of periodic orbits.

Reading the Lean development of [1] (the other working session, 2026-11-30; read-only) shows how close the two are:
its library proves that *every* periodic orbit, isolated or not, gives a zero of the matching function `Δ`, and that
`Δ` is analytic on its domain. So either `Δ` vanishes identically (a centre reaching out to infinity) or all its zeros
are isolated, and then the count of [1] bounds all periodic orbits. What remains for an unconditional statement about
our family is therefore one fact that [1] never needs: `Δ` is not identically zero. It is true for the expected reason
(dissipation at infinity, since the leading odd coefficient is positive), supported numerically, and not yet proved in
Lean: see [`p23-not-identically-zero.md`](p23-not-identically-zero.md).

## Where the configuration we studied sits

Our family is `ẋ = F(x) − y, ẏ = ε(x − λ)` with `F′ = −x(x − a)(x − b)(x − 1)`. With `X = x − λ`, `y = −√ε W` and time
`√ε t` it becomes `X′ = W − G(X), W′ = −X`, `G(X) = −F(X + λ)/√ε`. The odd coefficients of `G` have the signs of
`−F′(λ)`, `−F‴(λ)` and `+1`. On a box of half-width `0.03` around our reference point, `F′(λ) < 0` and
`F‴(λ) ∈ [0.24, 0.50]` (our computation), so `e > 0, c < 0, a > 0`: **our configuration lies in the one case of [1] where
two cycles are possible, and the one that needs the Schwarzian estimate.**

## Two views of the same count

| | Global argument [1] | Slow-fast picture ([3]-[6]) |
|---|---|---|
| What is matched | midpoints of the right and left arches at equal width | crossing heights of four excursion maps on `x = λ` |
| The scalar that decides | `κ_+ − κ_−` (fitted curvatures) | `r = log(αn/(βp))` (log-ratio of sensitivities) |
| The counting identity | `Δ′ = AΔ + B(κ_+ − κ_−)`, `B > 0` | `D′ = (βp/n)(e^r − 1)` |
| Why at most two | the source is monotone in the width | `r` is decreasing at each of its zeros; in the singular limit this is "the slow divergence integral has at most one zero, simple" (Li-Lu, Assertion 16) |
| Small parameter | none | `ε → 0`, blow-up at folds, transitory cycles |
| What it tells you | the number, for every `F` and every amplitude | where the cycles are, which singular cycle they follow, their stability |

Both are a matching function whose derivative is a positive factor times a quantity with at most one sign change.

**How the two deciding scalars are related (our reasoning, 2026-11-30; not checked by anyone).** At a periodic orbit the
matching function vanishes, so `Δ′ = B(κ_+ − κ_−)` and `D′ = (βp/n)(e^r − 1)`. Each is the derivative, in its own
parametrisation, of a displacement that vanishes exactly on periodic orbits, times a positive factor; and the derivative
of a return displacement at a fixed point is (multiplier − 1) times a positive factor. Hence at every periodic orbit

    sign(κ_+ − κ_−) = sign(r) = sign(log of the Floquet multiplier),

up to one fixed orientation convention for each parametrisation. In the slow-fast regime the log-multiplier is the
slow divergence integral divided by `ε`, to leading order. So *on cycles* the three quantities carry the same sign and
no computation is needed to see it. What differs is what each argument proves **off** the cycles, and that is where the
content is:

- [1] proves `κ_+ − κ_−` is monotone in the width for *all* arches, cycles or not, at every amplitude and with no small
  parameter. Monotonicity off the cycles is what turns "sign at a cycle" into "at most two cycles".
- The slow-fast argument needs only `r′ < 0` *at zeros of* `r`. We found numerically that `r` is **not** monotone
  along matched families (it rises where it is positive; our scan record is not part of this repository), so the slow-fast scalar
  is a weaker object than the fitted-curvature difference: it has the right sign behaviour only where it matters.
- This suggests the quadratic fit of [1] is the natural global replacement for the slow divergence integral: a quantity
  defined for every arch whose difference across the two half-planes is monotone. Whether `κ_+ − κ_−` converges, after
  scaling, to the derivative of the slow divergence integral as `ε → 0` is a precise question we have not answered; the
  audit of [1] could not run its fit in the canard regime.

## References and credit

1. OpenAI, *Two limit cycles for quintic Liénard systems*, OpenAI Math Release preprint, 24 September 2026, family 143 of
   `github.com/openai/math`, with Lean formalization `OAI.QuinticLienard.main`. Cite with the BibTeX block in its
   directory (`OAI:two-limit-cycles-for-quintic-lienard-systems-September-24-2026`).
2. OpenAI, *Uniform bounds for planar polynomial limit cycles*, same release and family (not formalized; unverified).
3. H. Chen, L. Chen, Y. Xiao, *Slow–fast quintic Liénard systems admit at most 2 limit cycles*, arXiv:2610.13080 (2026).
4. C. Li, K. Lu, *Slow divergence integral and its application to classical Liénard equations of degree 5*,
   J. Differential Equations 257 (2014) 4437-4469.
5. P. De Maesschalck, F. Dumortier, R. Roussarie, *Canard cycle transition at a slow-fast passage through a jump point*,
   C. R. Math. Acad. Sci. Paris 352 (2014) 317-320.
6. P. De Maesschalck, F. Dumortier, R. Roussarie, *Canard Cycles: From Birth to Transition*, Springer, 2021.
7. F. Dumortier, D. Panazzolo, R. Roussarie, *More limit cycles than expected in Liénard equations*, Proc. Amer. Math.
   Soc. 135 (2007) 1895-1904.
8. P. De Maesschalck, F. Dumortier, *Classical Liénard equations of degree n ≥ 6 can have [(n−1)/2] + 2 limit cycles*,
   J. Differential Equations 250 (2011) 2162-2176.
9. A. Lins Neto, W. de Melo, C. C. Pugh, *On Liénard's equation*, Lecture Notes in Math. 597 (1977).
