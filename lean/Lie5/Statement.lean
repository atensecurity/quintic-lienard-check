import Lie5.Balance

/-!
# Statements of the proposed local two-cycle theorem

**STATUS: UNPROVEN, UNVERIFIED.** The theorems below are the claims of
`docs/manuscript/local_two_cycle_manuscript_2026-09-07.tex` (Theorem `thm:main`, Corollary `cor:multiplicity`
and the Hausdorff consequence). Per the repository README the underlying argument is subject to an unresolved
expert challenge (intermediate fold vs. Bogdanov–Takens replacement). Mathlib has no limit-cycle / return-map /
geometric singular perturbation theory, so the proofs are left as `sorry`. Nothing here establishes a claim; this
file only fixes its precise meaning.

Statement-fidelity notes:

* `Θ` is a **compact** neighborhood, as in the manuscript, and is explicitly kept in `λ > 1/2`. At `λ = 1/2` with
  `b = 1 − a` the field is reversible about `x = 1/2` and has a period annulus (uncountably many periodic orbits),
  so any `Θ` meeting `λ = 1/2` would make the theorem false. `λ_+ > 1/2` strictly (`Balance.lean`).
* The window `(d, Δ)` and radius `η` are existentially quantified, as in the manuscript; shrinking them only makes the
  conclusion easier, which is why the Hausdorff form (`hausdorff_two_cycle_bound`, in `Hausdorff.lean`, where it is *derived* from
  `local_two_cycle_bound`) is stated separately: it is the statement about all orbits near the singular cycle `Γ_*`.
* `multiplicity_bound` formalizes the multiplicity half of `cor:multiplicity` (the stability ordering is not stated).
* In Li–Lu's classification (J. Differential Equations 257 (2014)) the reference point `(a_p, b_p)` is their point
  `P = C1 ∩ C2`, case (5): `F(b) = 0` and `F(1) = F(a)`. Away from `P` (with `F(1) > F(a)`) the transitory shape (g2) is,
  on our reading of the literature (not expert-checked), already covered by the 2021
  canard-cycles monograph; what these statements add is the corner `P` itself and uniformity near it.
* None of these statements asserts that two cycles are realized.
-/

open Set Filter Topology

namespace Lie5

/-- **Proposed Theorem (manuscript Thm. `thm:main`) — UNPROVEN.**
There exist a compact neighborhood `Θ` of `θ_* = (a_p, b_p, λ_+)` of admissible coefficients, and constants
`d, Δ, ε_* > 0`, such that for all `θ = (a, b, λ) ∈ Θ` and `0 < ε < ε_*`, the system has at most two distinct
periodic orbits in the apex window. -/
theorem local_two_cycle_bound (lamPlus : ℝ) (hlam : IsBalanceParameter lamPlus) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2 := by
  sorry

/-- **Multiplicity bound (manuscript `cor:multiplicity`, multiplicity half) — UNPROVEN.** In the setting of
`local_two_cycle_bound`, every window orbit crosses the lower half-ray at a height `y₀`, and its first-return
displacement `D` (a smooth function) has `D'(y₀) ≠ 0` (a simple, hyperbolic orbit) or `D'(y₀) = 0`, `D''(y₀) ≠ 0`
(multiplicity exactly two) with that orbit the only one in the window. In particular the total multiplicity over the
window orbits is at most two. -/
theorem multiplicity_bound (lamPlus : ℝ) (hlam : IsBalanceParameter lamPlus) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ O ∈ windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ, ∀ y₀ : ℝ, ∀ D : ℝ → ℝ,
          (θ.2.2, y₀) ∈ O → y₀ < F θ.1 θ.2.1 θ.2.2 →
          IsLowerReturnDisplacement θ.1 θ.2.1 θ.2.2 ε y₀ D → ContDiffAt ℝ 2 D y₀ →
          deriv D y₀ ≠ 0 ∨
            (deriv D y₀ = 0 ∧ iteratedDeriv 2 D y₀ ≠ 0 ∧
              windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ = {O}) := by
  sorry

end Lie5
