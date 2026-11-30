module

public import Mathlib


/-!
# Definitions used by the statements

All definitions that appear in a target statement live in this one module, in this order, so that
`lean/Challenge.lean` can mirror it exactly. `lake comparator` compares elaborated constants, including the hidden
auxiliary proofs Lean creates for numerals (named after the first declaration of the module that needs them), so the
challenge and the solution must declare these definitions in the same module-relative order.
**Any edit here must be made identically in `lean/Challenge.lean`.**
-/

@[expose] public section

open Set Filter Topology Metric

namespace Lie5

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

end Lie5
