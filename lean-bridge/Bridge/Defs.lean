import Mathlib

/-!
# Definitions for the bridge statements

The definitions used in the statements about our system, in one Mathlib-only module, in the same order and with
the same text as the definition block of `Challenge.lean` (and as `lean/Lie5/Defs.lean` where the main package has
them). Keep the two blocks identical: Comparator compares the definitions constant by constant.
-/

open Set Filter Topology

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

/-- `F'''(λ)` for `F = F_{a,b}`. -/
noncomputable def F3 (a b lam : ℝ) : ℝ := -(12 * lam ^ 2 - 6 * (1 + a + b) * lam + 2 * (a * b + a + b))

/-- `a_p = (√5 − 1)/4`. -/
noncomputable def aP : ℝ := (Real.sqrt 5 - 1) / 4
/-- `b_p = (5 − √5)/4 = 1 − a_p`. -/
noncomputable def bP : ℝ := (5 - Real.sqrt 5) / 4

/-- Upper apex `x_max` of an orbit: the supremum of its `x`-coordinates. -/
noncomputable def xMax (O : Set (ℝ × ℝ)) : ℝ := sSup (Prod.fst '' O)

/-- Lower apex `x_min` of an orbit: the infimum of its `x`-coordinates. -/
noncomputable def xMin (O : Set (ℝ × ℝ)) : ℝ := sInf (Prod.fst '' O)

def InApexWindow (a b d Δ : ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  |xMax O - 1| < d ∧ xMin O < 0 ∧ |F a b (xMin O) - F a b a| < Δ

def windowOrbits (a b lam ε d Δ : ℝ) : Set (Set (ℝ × ℝ)) :=
  {O | IsPeriodicOrbit a b lam ε O ∧ InApexWindow a b d Δ O}

def AdmissibleCoeffs (θ : ℝ × ℝ × ℝ) : Prop :=
  0 < θ.1 ∧ θ.1 < θ.2.2 ∧ θ.2.2 < θ.2.1 ∧ θ.2.1 < 1 ∧ 1 / 2 < θ.2.2

/-- `ℓ_* = 1 − √5/2`. -/
noncomputable def lStar : ℝ := 1 - Real.sqrt 5 / 2

/-- The balance parameter `λ_+`: zero in `(1/2, b_p)` of the slow-divergence balance
`G_*(λ) = ∫_{ℓ_*}^0 f_*² /(x−λ) dx + ∫_{b_p}^1 f_*² /(x−λ) dx`. -/
def IsBalanceParameter (lam : ℝ) : Prop :=
  1 / 2 < lam ∧ lam < bP ∧
    (∫ x in lStar..0, f aP bP x ^ 2 / (x - lam)) + (∫ x in bP..1, f aP bP x ^ 2 / (x - lam)) = 0

end Lie5
