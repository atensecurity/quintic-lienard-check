# Is the matching function identically zero? Notes and numerical evidence

Written 2026-11-30. **Our reasoning and numerics, unchecked.** Context: OpenAI's library
(family 143, `IsPeriodicOrbit.matching`) sends every periodic orbit to a zero of their matching function `Δ`, and that
`Δ` is analytic on its domain. So "at most two periodic orbits" follows from their count as soon as `Δ` is not
identically zero, i.e. as soon as the system is not a centre reaching out to infinity. Their paper never needs this and
does not prove it.

## An exact identity

For `X′ = W − G(X), W′ = −X` and `E = (X² + W²)/2`: `dE/dt = −X G(X)`. Hence on any periodic orbit

    ∮ X G(X) dt = 0,   equivalently   ∬_D G′(X) dX dW = 0

over the region `D` it encloses (use `X dt = −dW` and Green's theorem; a constant in `G` does not matter). For a quintic
`G` with positive leading coefficient, `G′ > 0` outside a bounded strip `|X| ≤ X₀`, so a very large periodic orbit would
need the strip to cancel a much larger positive contribution. Making that rigorous needs a lower bound on how much of a
large orbit's interior lies at large `|X|`; this is the classical dissipativity argument and is not done here.

## Numerical checks (`energy_identity.py`)

1. **The identity on a known cycle.** For `G = 3x⁵ − 50x³ + 135x` (the sharp example of Chen-Chen-Xiao, arXiv:2610.13080,
   at `ε = 1`), on the attracting cycle through `(0, 216.687854)`: the return displacement is `−8·10⁻¹³` and
   `∮ X G dt = −1.6·10⁻⁹`, against `2.2·10⁴` for a nearby non-periodic turn. (A start at `W₀ = 60` does not return: it is
   inside the repelling cycle and falls to the node.)
2. **Large orbits of our family are not periodic.** With `G(X) = −(F(X + λ) − F(λ))/√ε` at the reference coefficients, the
   return displacement `W₁ − W₀` on the positive `W`-axis is negative and grows in size with amplitude:

   | `ε` | `W₀ = 0.5` | `1` | `2` | `4` | `8` |
   |---|---|---|---|---|---|
   | `1` | `−9.4·10⁻⁴` | `−0.15` | `−1.04` | `−3.04` | `−7.04` |
   | `0.1` | `−3.1·10⁻³` | `−0.27` | `−1.24` | `−3.24` | `−7.24` |
   | `0.01` | `−1.2·10⁻²` | `−0.39` | `−1.39` | `−3.39` | `−7.39` |

   So at these parameters the matching function is far from zero at large amplitude, as dissipation at infinity
   predicts. This is evidence for the hypothesis, at one coefficient point and three values of `ε`; it is not a proof.

## Status

The hypothesis "`Δ` is not identically zero" is believed, supported numerically, and **unproved**. Until it is proved in
Lean, the bridge theorem should carry it as an explicit, named hypothesis.
