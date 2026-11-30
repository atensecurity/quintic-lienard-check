module

public import Mathlib


/-!
# Challenge file for `lake comparator`

This file is what a reviewer needs to read. It imports only Mathlib and restates, verbatim and under the same names,
every definition used by the target statements, followed by the target theorems with `sorry`. `lake comparator`
(Linux only; see `VERIFY.md`) checks that the theorems of the same names in the solution module `Lie5` prove exactly
these statements, use only `propext`, `Quot.sound`, `Classical.choice`, and pass the kernel.

* `comparator.json` lists the headline theorems. It fails by design while `local_two_cycle_bound` and
  `multiplicity_bound` are unproved in `Lie5` (they are `sorry` there too).
* `comparator-proved.json` lists theorems that are proved today; it should pass.

Do not edit a definition here without making the identical edit in `lean/Lie5/`: Comparator requires them to agree.
System: `ẋ = F(x) − y`, `ẏ = ε (x − λ)`, `F' = −x (x − a)(x − b)(x − 1)`, `F(0) = 0`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace Lie5

/-! ### Definitions (verbatim copies) -/

/-- The quintic `F_{a,b}` with `F(0) = 0` and `F'(x) = -x (x-a) (x-b) (x-1)`. -/
noncomputable def F (a b x : ℝ) : ℝ :=
  -(x ^ 5 / 5 - (1 + a + b) * x ^ 4 / 4 + (a * b + a + b) * x ^ 3 / 3 - a * b * x ^ 2 / 2)

/-- The derivative `f = F'`. -/
noncomputable def f (a b x : ℝ) : ℝ := -x * (x - a) * (x - b) * (x - 1)

/-- The Liénard vector field `(x, y) ↦ (F(x) − y, ε (x − λ))`. -/
noncomputable def field (a b lam ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (F a b p.1 - p.2, ε * (p.1 - lam))

/-- `γ` is a nonconstant periodic solution of the system (a periodic orbit's parametrization). -/
structure IsPeriodicSolution (a b lam ε : ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  period : ∃ T > 0, ∀ t, γ (t + T) = γ t
  nonconst : ∃ s t, γ s ≠ γ t
  ode : ∀ t, HasDerivAt γ (field a b lam ε (γ t)) t

/-- A periodic orbit is the image of a periodic solution. -/
def IsPeriodicOrbit (a b lam ε : ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∃ γ, IsPeriodicSolution a b lam ε γ ∧ range γ = O

/-- `a_p = (√5 − 1)/4`. -/
noncomputable def aP : ℝ := (Real.sqrt 5 - 1) / 4
/-- `b_p = (5 − √5)/4 = 1 − a_p`. -/
noncomputable def bP : ℝ := (5 - Real.sqrt 5) / 4
/-- `ℓ_* = 1 − √5/2`. -/
noncomputable def lStar : ℝ := 1 - Real.sqrt 5 / 2
/-- `v_* = √5/2`. -/
noncomputable def vStar : ℝ := Real.sqrt 5 / 2
/-- `H = (5√5 − 11)/80`. -/
noncomputable def H : ℝ := (5 * Real.sqrt 5 - 11) / 80
/-- The balance parameter `λ_+`: zero in `(1/2, b_p)` of the slow-divergence balance
`G_*(λ) = ∫_{ℓ_*}^0 f_*² /(x−λ) dx + ∫_{b_p}^1 f_*² /(x−λ) dx`. -/
def IsBalanceParameter (lam : ℝ) : Prop :=
  1 / 2 < lam ∧ lam < bP ∧
    (∫ x in lStar..0, f aP bP x ^ 2 / (x - lam)) + (∫ x in bP..1, f aP bP x ^ 2 / (x - lam)) = 0

/-- Upper apex `x_max` of an orbit: the supremum of its `x`-coordinates. -/
noncomputable def xMax (O : Set (ℝ × ℝ)) : ℝ := sSup (Prod.fst '' O)

/-- Lower apex `x_min` of an orbit: the infimum of its `x`-coordinates. -/
noncomputable def xMin (O : Set (ℝ × ℝ)) : ℝ := sInf (Prod.fst '' O)

/-- The apex window of the manuscript, eq. `(apex-domain)`:
`|x_max − 1| < d`, and `x_min < 0` with `F_θ(x_min) = s` for some `|s − F_θ(a)| < Δ`
(i.e. `x_min = L_θ(s)` where `L_θ` is the inverse of `F_θ` on `(−∞, 0)`). -/
def InApexWindow (a b d Δ : ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  |xMax O - 1| < d ∧ xMin O < 0 ∧ |F a b (xMin O) - F a b a| < Δ

/-- The set of periodic orbits of system `(a, b, λ, ε)` lying in the apex window. -/
def windowOrbits (a b lam ε d Δ : ℝ) : Set (Set (ℝ × ℝ)) :=
  {O | IsPeriodicOrbit a b lam ε O ∧ InApexWindow a b d Δ O}

/-- The reference singular circuit `Γ_*` (manuscript, `eq:itinerary`):
`(ℓ_*, H) →slow (0, 0) →fast (b_p, 0) →slow (1, H) →fast (a_p, H) →fast (ℓ_*, H)`,
as a subset of the plane: two slow arcs on the critical curve and two horizontal fast segments. -/
def referenceCycle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc lStar 0 ∧ p.2 = F aP bP p.1} ∪ {p | p.1 ∈ Icc bP 1 ∧ p.2 = F aP bP p.1} ∪
  {p | p.1 ∈ Icc 0 bP ∧ p.2 = 0} ∪ {p | p.1 ∈ Icc lStar 1 ∧ p.2 = H}

/-- The coefficient region of the family: `0 < a < λ < b < 1`, and `λ > 1/2` (excluding the reversible
configuration `λ = 1/2`, `b = 1 − a`, which has a period annulus). -/
def AdmissibleCoeffs (θ : ℝ × ℝ × ℝ) : Prop :=
  0 < θ.1 ∧ θ.1 < θ.2.2 ∧ θ.2.2 < θ.2.1 ∧ θ.2.1 < 1 ∧ 1 / 2 < θ.2.2

/-- The first-return displacement `D` of the lower half-ray `{x = λ, y < F_θ(λ)}` near height `y₀`: for all `y` near
`y₀` the orbit from `(λ, y)` returns to the half-ray for the first time at height `y + D y`. -/
def IsLowerReturnDisplacement (a b lam ε y₀ : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 y₀, ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ,
    (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (field a b lam ε (γ t)) (Icc 0 T) t) ∧
    γ 0 = (lam, y) ∧ γ T = (lam, y + D y) ∧
    ∀ t ∈ Ioo 0 T, ¬ ((γ t).1 = lam ∧ (γ t).2 < F a b lam)

/-! ### Headline theorems (`comparator.json`) -/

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

/-- **Hausdorff form (manuscript §5.3).** At most two periodic orbits lie in a sufficiently small fixed Hausdorff
neighborhood of the singular circuit `Γ_*`. **Not an independent claim:** this is `hausdorff_of_window` applied to
`local_two_cycle_bound`, and is unproven exactly to the extent that theorem is. -/
theorem hausdorff_two_cycle_bound (lamPlus : ℝ) (hlam : IsBalanceParameter lamPlus) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ η > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        {O : Set (ℝ × ℝ) | IsPeriodicOrbit θ.1 θ.2.1 θ.2.2 ε O ∧
          hausdorffDist O referenceCycle < η}.encard ≤ 2 := by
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

/-- **Existence and uniqueness of `λ_+`.** -/
theorem exists_unique_balance_parameter : ∃! lam, IsBalanceParameter lam := by
  sorry

/-! ### Theorems proved today (`comparator-proved.json`) -/

/-- **The Hausdorff consequence, proved from the window count.** -/
theorem hausdorff_of_window {lamPlus : ℝ}
    (h : ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ η > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        {O : Set (ℝ × ℝ) | IsPeriodicOrbit θ.1 θ.2.1 θ.2.2 ε O ∧
          hausdorffDist O referenceCycle < η}.encard ≤ 2 := by
  sorry

/-- **The two-cycle count.** On an interval, let `D' = P (e^r − 1)` with `P > 0`, and suppose `r' < 0` at every
zero of `r`. Then `D` has at most two zeros. -/
theorem at_most_two_zeros {I : Set ℝ} (hI : I.OrdConnected) {D P r r' : ℝ → ℝ}
    (hD : ∀ x ∈ I, HasDerivAt D (P x * (Real.exp (r x) - 1)) x) (hP : ∀ x ∈ I, 0 < P x)
    (hr : ∀ x ∈ I, HasDerivAt r (r' x) x) (hneg : ∀ x ∈ I, r x = 0 → r' x < 0) :
    {x ∈ I | D x = 0}.encard ≤ 2 := by
  sorry

/-- **The manuscript's barrier.** Let `k` solve `k' = −F'(x) + ε (λ − x) / k` on `[a, b]`, where
`|F'| ≤ M` and `λ − x ≥ d > 0` there. Then `k ≥ c ε` with `c = d / (2 (M + 1))` as soon as it starts above:
at the level `k = c ε` the right side is at least `−M + d/c = M + 2 > 0`. -/
theorem gap_barrier {F' k : ℝ → ℝ} {M d lam ε a b : ℝ} (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hF' : ∀ x ∈ Icc a b, |F' x| ≤ M) (hdrift : ∀ x ∈ Icc a b, d ≤ lam - x)
    (hk : ContinuousOn k (Icc a b))
    (hode : ∀ x ∈ Ico a b, HasDerivAt k (-F' x + ε * (lam - x) / k x) x)
    (h0 : d / (2 * (M + 1)) * ε ≤ k a) :
    ∀ x ∈ Icc a b, d / (2 * (M + 1)) * ε ≤ k x := by
  sorry

/-- The same barrier for a solution `γ` of the project's quintic Liénard field (`Basic.lean`). -/
theorem lienard_gap_barrier_field {a b lam ε M d t₁ t₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hγ : ∀ t ∈ Icc t₁ t₀, HasDerivAt γ (field a b lam ε (γ t)) t)
    (hF' : ∀ t ∈ Icc t₁ t₀, |f a b (γ t).1| ≤ M) (hdrift : ∀ t ∈ Icc t₁ t₀, d ≤ lam - (γ t).1)
    (h0 : d / (2 * (M + 1)) * ε ≤ (γ t₀).2 - F a b (γ t₀).1) :
    ∀ t ∈ Icc t₁ t₀, d / (2 * (M + 1)) * ε ≤ (γ t).2 - F a b (γ t).1 := by
  sorry

/-- The same trajectory for the project's quintic Liénard `field`: `γ = (X, Y)` solves
`γ' = field a b λ ε (γ)` on `[0, T]` with the gap `Y − F(X) ≥ c ε`. -/
theorem lienard_trajectory_exists_field {a b' M R d lam ε χ b k₀ : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hM : 0 ≤ M) (hχb : χ ≤ b) (hF' : ∀ x ∈ Icc χ b, |f a b' x| ≤ M)
    (hdrift : ∀ x ∈ Icc χ b, d ≤ lam - x) (hR : ∀ x ∈ Icc χ b, lam - x ≤ R)
    (h0 : d / (2 * (M + 1)) * ε ≤ k₀) :
    ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 ≤ T ∧ T ≤ (b - χ) / (d / (2 * (M + 1)) * ε) ∧
      (γ 0).1 = b ∧ (γ T).1 = χ ∧ (γ T).2 = k₀ + F a b' χ ∧
      ∀ t ∈ Icc 0 T, (γ t).1 ∈ Icc χ b ∧ d / (2 * (M + 1)) * ε ≤ (γ t).2 - F a b' (γ t).1 ∧
        HasDerivWithinAt γ (field a b' lam ε (γ t)) (Icc 0 T) t := by
  sorry

end Lie5
