import Bridge.Local

/-!
# The main-package form of the local statement

`Lie5.local_two_cycle_bound` of `lean/Lie5/Statement.lean`, word for word, with `lStar` and `IsBalanceParameter`
copied from `lean/Lie5/Defs.lean`. It is an immediate consequence of `local_two_cycle_bound_small_eps`, which uses
only `1/2 < λ₊ < b_p` from the balance condition, and which rests on OpenAI's quintic Liénard theorem
(`OAI.Analysis.LienardCycles`, Apache-2.0). It is proved here, in the bridge package; the main package cannot import
it, and its own statement stays unproved there.
-/

open Set Filter Topology

namespace Lie5

/-- The statement of `Lie5.local_two_cycle_bound` of the main package, from OpenAI's theorem. The integral
condition in `IsBalanceParameter` is not used. -/
theorem local_two_cycle_bound (lamPlus : ℝ) (hlam : IsBalanceParameter lamPlus) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2 :=
  local_two_cycle_bound_small_eps lamPlus hlam.1 hlam.2.1

end Lie5
