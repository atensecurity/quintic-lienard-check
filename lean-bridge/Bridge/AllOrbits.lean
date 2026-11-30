import OAI.Analysis.LienardCycles.Main

/-!
# From limit cycles to all periodic orbits (bridge to OpenAI's quintic Liénard formalization)

Built on `OAI.Analysis.LienardCycles` (OpenAI, github.com/openai/math at commit 3344da59, Apache-2.0), which proves
that a classical Liénard system of degree at most five has at most two *limit cycles* (isolated periodic orbits).

Their library shows (`IsPeriodicOrbit.matching`) that **every** periodic orbit gives a zero of the analytic matching
function `matchingDelta a (reflectX a)` on the open interval `matchingDomain a (reflectX a)`, injectively. Their count
is of isolated zeros. Here we add: the matching function is analytic on a connected open set, so unless it vanishes
identically there, every zero is isolated. Hence, in their case 2 (`0 ≤ a₁`, `a₃ < 0`, `0 ≤ a₅`), if the matching
function is not identically zero then the system has at most two periodic orbits in total.

The hypothesis "not identically zero" says there is no period annulus filling the whole matching domain. It is not
discharged here.
-/

open Set Filter Topology

namespace Lie5Bridge

open OAI OAI.QuinticLienard OAI.QuinticLienard.AxisFlow OAI.QuinticLienard.RealAnalysis
  OAI.QuinticLienard.ScaledProfile

/-- The matching function is analytic on its domain. -/
lemma matchingDelta_analyticOnNhd (a b : Fin 6 → ℝ) :
    AnalyticOnNhd ℝ (matchingDelta a b) (matchingDomain a b) := by
  intro r hr
  exact ((axisM_analytic a hr.1).sub (axisM_analytic b hr.2)).analyticAt

/-- If the matching function is not identically zero on its domain, each of its zeros is isolated. -/
lemma zero_isolated {a b : Fin 6 → ℝ}
    (hne : ∃ r ∈ matchingDomain a b, matchingDelta a b r ≠ 0) {x : ℝ}
    (hx : x ∈ matchingDomain a b) (h0 : matchingDelta a b x = 0) :
    IsIsolatedZeroOn (matchingDelta a b) (matchingDomain a b) x := by
  have han := matchingDelta_analyticOnNhd a b
  have hpre : IsPreconnected (matchingDomain a b) :=
    (convex_iff_ordConnected.mpr (matchingDomain_ordConnected a b)).isPreconnected
  rcases (han x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hfreq : ∃ᶠ z in 𝓝[≠] x, matchingDelta a b z = 0 :=
      (h.filter_mono nhdsWithin_le_nhds).frequently
    have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hx hfreq
    obtain ⟨r, hr, hr0⟩ := hne
    exact hr0 (hz hr)
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, hball⟩ := h
    refine ⟨hx, h0, ε, hε, fun y hy _ hy0 => ?_⟩
    by_contra hne'
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]) hne' hy0

/-- **All periodic orbits, case 2.** If the matching function is not identically zero, a case-2 system has at most
two periodic orbits (isolated or not). -/
theorem periodicOrbits_encard_le_two_case2 {F : Polynomial ℝ} {a : Fin 6 → ℝ}
    (hF : ∀ x, F.eval x = poly a x) (h1 : 0 ≤ a 1) (h3 : a 3 < 0) (h5 : 0 ≤ a 5)
    (hne : ∃ r ∈ matchingDomain a (reflectX a), matchingDelta a (reflectX a) r ≠ 0) :
    {C : Set Plane | IsPeriodicOrbit F C}.encard ≤ 2 := by
  choose f hf using fun C : {C : Set Plane // IsPeriodicOrbit F C} => C.prop.matching hF
  have hi : Function.Injective f := by
    intro C D he
    apply Subtype.ext
    have hD := (hf D).2.2.1
    rw [← he] at hD
    exact C.prop.eq_of_common D.prop (hf C).2.2.1 hD
  have hm : Set.MapsTo f univ
      {r | IsIsolatedZeroOn (matchingDelta a (reflectX a)) (matchingDomain a (reflectX a)) r} :=
    fun C _ => zero_isolated hne (hf C).1 (hf C).2.1
  have H := (Set.encard_le_encard_of_injOn hm hi.injOn).trans (matching_isolated_case2 h1 h3 h5)
  rw [Set.encard_univ] at H
  exact H

end Lie5Bridge
