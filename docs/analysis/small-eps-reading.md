# The small-`ε` theorem in the bridge package: a reading of its statements, and the argument in words

Written 2026-11-30. **A reading by an AI system, not a verification.** The proofs are in Lean
(`lean-bridge/Bridge/InnerEnd.lean`, `Local.lean`, `MainForm.lean`) and rest on OpenAI's quintic Liénard theorem
(family 143 of `github.com/openai/math`, Apache-2.0). What a machine checked is listed at the end. The account of the
argument in the second half was written separately from the proof and then checked against the Lean.

## The statements (as pinned in `lean-bridge/Challenge.lean`, Mathlib only)

1. **`Lie5.periodicOrbits_encard_le_two_small_eps`.** For `ε > 0` with `f(λ) < 0`, `F‴(λ) > 0` and `√ε ≤ −f(λ)/8`: the
   system `ẋ = F(x) − y`, `ẏ = ε(x − λ)` has at most two periodic orbits in the plane.
2. **`Lie5.local_two_cycle_bound_small_eps`.** For `1/2 < λ₊ < b_p` there are a compact neighbourhood `Θ` of
   `(a_p, b_p, λ₊)` of admissible coefficients and `d, Δ, ε₀ > 0` such that for `θ ∈ Θ` and `0 < ε < ε₀` at most two
   periodic orbits lie in the apex window.
3. **`Lie5.local_two_cycle_bound`.** The same conclusion under `IsBalanceParameter λ₊`: word for word the statement of
   the main package (`lean/Lie5/Statement.lean`), which stays `sorry` there because the main package cannot import the
   bridge.

## Reading the definitions against the mathematics

| Definition | Checked by hand | Result |
|---|---|---|
| `F`, `f` | `d/dx` of `F` equals `−x(x−a)(x−b)(x−1)`; `F(0) = 0` | agree |
| `field` | `(F(x) − y, ε(x − λ))` | as intended |
| `IsPeriodicSolution`, `IsPeriodicOrbit` | period `T > 0`, nonconstant, the ODE at every time; an orbit is the range | standard; an equilibrium is excluded by "nonconstant"; distinct orbits are distinct sets, so `encard` counts orbits |
| `F3` | third derivative of `F` at `λ` | agrees |
| `k2`, `k3`, `k4` (used inside the proof only, no longer in the challenge file) | `−F″(λ)/2`, `−F‴(λ)/6`, `−F⁗(λ)/24` | agree |
| `aP`, `bP` | `(√5 − 1)/4`, `(5 − √5)/4` | as in the main package |
| `AdmissibleCoeffs` | `0 < a < λ < b < 1`, `λ > 1/2` | as in the main package |
| change of variables (not in the statements; `toCl`, `Gpoly`) | `X = x − λ`, `W = −y/√ε`, `τ = √ε t` gives `X′ = W − G(X)`, `W′ = −X`, `G(X) = −F(X + λ)/√ε` | agrees, constant term included |
| OpenAI's `IsPeriodicOrbit` | same shape as ours | agrees |

No mismatch found between the Lean statements and the mathematics they are meant to express.

## Observations a reader should know (none is an error)

- **An earlier form of statement 1 carried dead hypotheses** (bounds `|kᵢ| ≤ B` on three Taylor coefficients, with `B`
  appearing nowhere else). This reading flagged it; the pinned statement is now the clean corollary above, and the
  earlier form (`periodicOrbits_encard_le_two_of_node`) remains as a lemma.
- **Statement 1 does not need admissible coefficients**, only `f(λ) < 0` and `F‴(λ) > 0`.
- **The window in statements 2 and 3 plays no role.** The proof takes `d = Δ = 1` and bounds all periodic orbits in the
  plane. As formalized, the "local" statement is a corollary of a global one. The balance integral in
  `IsBalanceParameter` is not used either; only `1/2 < λ₊ < b_p` is.
- **`ε₀` is not sharp.** The proof needs `√ε ≤ −f(λ)/8`; the node condition itself is `√ε ≤ −f(λ)/2`. At the reference
  point `−f(λ₊) ≈ 0.005`, so `ε₀` is about `4·10⁻⁷`. Our numerical check at `ε = 10⁻⁶` lies in the node regime but
  outside this `ε₀`.
- **Everything rests on OpenAI's theorem.** For larger `ε` the result is still conditional on the hypothesis
  `MatchingNotIdenticallyZero`.

## The argument in words (checked against the Lean)

OpenAI's library shows that every periodic orbit of a quintic Liénard system gives a zero of an analytic matching
function `Δ(r) = M₊(r) − M₋(r)` on an interval of widths `r`, and bounds its isolated zeros by two in our sign case. An
analytic function on an interval is identically zero or has isolated zeros, so it is enough to find one width with
`Δ ≠ 0`. (If the domain is empty there is no periodic orbit at all.)

When `G′(0) = −f(λ)/√ε` is large the equilibrium is an attracting node, and near it the graph of `G` is steep:
`G(x) − G(0) > 2x` for small `x > 0`. For arches on the right half-plane, in the scalar form `du/dy = φ(u) − y` with
`u = x²/2`, three facts follow.

1. **Small arches do not return** (`lower_ge_of_steep`). If the steepness inequality holds up to the peak, the parabola
   `u = (y − G(0))²/2` is a barrier, and the lower end of the arch stays at or above the height `G(0)` of the
   equilibrium. Such an arch is not a transverse crossing of the axis.
2. **Near-degeneracy** (`lower_endpoint_right_limit`, `Steep.lower_degenerate`). Let `t₀` be the infimum of the
   transverse peaks. It is not itself transverse (that set is open), and the lower endpoint there is at or above
   `G(0)`. Then there are peaks above `t₀` whose lower endpoint is within any `η` of `G(0)`, and monotonicity of the
   endpoint in the peak spreads this to all smaller admissible widths: for widths below some `ρ₊`, `r − M₊ < η`.
3. **A gap at the far endpoint, for every admissible width** (`Steep.upper_gap`). The upper endpoint stays above `G(0)`
   by a fixed amount: `M₊ + r ≥ d₊ > 0`. (At a small peak the upper endpoint exceeds `φ(peak) > G(0)`; it is monotone in
   the peak; transverse peaks lie above the steep range.)

The left half-plane is handled by applying the same lemmas to the system rotated by `π`, `G̃(x) = −G(−x)`, whose
endpoints are the negatives of the left arch's, with the same widths and the midpoint negated. That gives
`r − M₋ ≥ d₋ > 0` for every admissible width, and `r + M₋ < η` for widths below some `ρ₋`.

Then `Δ ≠ 0` at a suitable width, with no case split on which side degenerates first:

- at a domain point `r ≤ ρ₊`: `Δ = (M₊ − r) + (r − M₋) > −d₋/2 + d₋ > 0`;
- at a domain point `r ≤ ρ₋`: `Δ = (M₊ + r) − (r + M₋) > d₊ − d₊/2 > 0`.

Such a point exists: any `r₁` in the domain is below `ρ₊` or below `ρ₋`, or else `max(ρ₊, ρ₋)` lies in both width sets,
because they are order-connected. The "inner end of the domain" is a picture of this, not an object in the proof.

For our family the steepness inequality follows from `√ε ≤ −f(λ)/8` on a small interval, using bounds on the next three
Taylor coefficients that are internal to the proof; and `−f(λ)` is bounded below on a compact neighbourhood of the
reference point, which gives a uniform `ε₀`.

## What a machine has checked (CI, `lean_bridge.yml`, on a clean Linux runner)

- The package builds with no `sorry`; nine theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The definition block of `Challenge.lean` is identical, character for character, to `Bridge/Defs.lean`, and the Bridge
  proves the three challenge statements.
- All eight Bridge modules replay with `leanchecker`.
- **Comparator** (the standalone tool, built at this package's Lean `v4.34.1`) accepts the solution: same statements as
  the challenge file, permitted axioms only, Lean kernel. A second run with **nanoda**, an independent kernel written in
  Rust, also accepts it. Comparator first failed ("Const does not match" on `AdmissibleCoeffs`) while the definitions
  were spread over several proof files; it passed once they were moved into one file mirroring the challenge.
- Not done: any review by a specialist. The statements are only as good as the reading above.
