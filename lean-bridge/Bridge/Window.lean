import Bridge.AllOrbits
import Bridge.System

/-!
# At most two periodic orbits for our system, from OpenAI's quintic theorem

Uses `Bridge.AllOrbits` (which rests on `OAI.Analysis.LienardCycles`, OpenAI, Apache-2.0) and the change of variables
of `Bridge.System`.

* `periodicOrbits_encard_le_two`: if `f(λ) ≤ 0`, `F'''(λ) > 0` (the classical form is then in their case 2) and the
  matching function of the classical form is not identically zero, the system `ẋ = F(x) − y, ẏ = ε(x − λ)` has at most
  two periodic orbits in the whole plane.
* `local_two_cycle_bound_of_matching`: the statement of `Lie5.local_two_cycle_bound` of the main package, under the
  single hypothesis `MatchingNotIdenticallyZero` on admissible coefficients. **That hypothesis is not proved here.**
-/

open Set Filter Topology

namespace Lie5

open OAI.QuinticLienard OAI.QuinticLienard.AxisFlow OAI.QuinticLienard.ScaledProfile

/-- The one hypothesis not yet discharged: the matching function of the classical form of the system is not
identically zero on its domain (no period annulus filling the whole matching domain). -/
def MatchingNotIdenticallyZero (a b lam ε : ℝ) : Prop :=
  ∃ r ∈ matchingDomain (gcoef a b lam (Real.sqrt ε)) (reflectX (gcoef a b lam (Real.sqrt ε))),
    matchingDelta (gcoef a b lam (Real.sqrt ε)) (reflectX (gcoef a b lam (Real.sqrt ε))) r ≠ 0

/-- **Global form.** At most two periodic orbits in the plane. -/
theorem periodicOrbits_encard_le_two {a b lam ε : ℝ} (hε : 0 < ε) (hf : f a b lam ≤ 0)
    (h3 : 0 < F3 a b lam) (hne : MatchingNotIdenticallyZero a b lam ε) :
    {O : Set (ℝ × ℝ) | IsPeriodicOrbit a b lam ε O}.encard ≤ 2 := by
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have himg : Function.Injective (Set.image (toCl lam s)) := Set.image_injective.2 (toCl_injective hs.ne')
  have hsub : Set.image (toCl lam s) '' {O | IsPeriodicOrbit a b lam ε O} ⊆
      {C | OAI.QuinticLienard.IsPeriodicOrbit (Gpoly a b lam s) C} := by
    rintro _ ⟨O, hO, rfl⟩
    exact toClassical hε hO
  have hF : ∀ x, (Gpoly a b lam s).eval x = poly (gcoef a b lam s) x := fun x => by
    rw [Gpoly_eval_gcoef]; rfl
  have h1 : 0 ≤ gcoef a b lam s 1 := by
    have : gcoef a b lam s 1 = -(1 / s) * f a b lam := rfl
    rw [this]; have := one_div_pos.2 hs; nlinarith
  have h3' : gcoef a b lam s 3 < 0 := by
    have : gcoef a b lam s 3 = -(1 / s) * F3 a b lam / 6 := rfl
    rw [this]; have := one_div_pos.2 hs; nlinarith [mul_pos this h3]
  have h5 : 0 ≤ gcoef a b lam s 5 := by
    have : gcoef a b lam s 5 = (1 / s) / 5 := rfl
    rw [this]; positivity
  calc {O | IsPeriodicOrbit a b lam ε O}.encard
      = (Set.image (toCl lam s) '' {O | IsPeriodicOrbit a b lam ε O}).encard := (himg.encard_image _).symm
    _ ≤ {C | OAI.QuinticLienard.IsPeriodicOrbit (Gpoly a b lam s) C}.encard := Set.encard_le_encard hsub
    _ ≤ 2 := Lie5Bridge.periodicOrbits_encard_le_two_case2 hF h1 h3' h5 hne

/-! ### The window statement of the main package -/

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

private lemma sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- At the reference shape, `F'''(λ) > 0` for every `λ ∈ (1/2, b_p)`. -/
lemma F3_ref_pos {lam : ℝ} (h1 : 1 / 2 < lam) (h2 : lam < bP) : 0 < F3 aP bP lam := by
  obtain ⟨hlo, hhi⟩ := sqrt5_bounds
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold F3 aP bP at *
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h1), hsq]

/-- **The local two-cycle bound, conditional on the matching function not vanishing identically.** -/
theorem local_two_cycle_bound_of_matching (lamPlus : ℝ) (hl1 : 1 / 2 < lamPlus) (hl2 : lamPlus < bP)
    (hne : ∀ a b lam ε : ℝ, 0 < ε → AdmissibleCoeffs (a, b, lam) → 0 < F3 a b lam →
      MatchingNotIdenticallyZero a b lam ε) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt5_bounds
  set U : Set (ℝ × ℝ × ℝ) := {θ | AdmissibleCoeffs θ ∧ 0 < F3 θ.1 θ.2.1 θ.2.2} with hU
  have hUo : IsOpen U := by
    have c1 : Continuous fun θ : ℝ × ℝ × ℝ => θ.1 := continuous_fst
    have c2 : Continuous fun θ : ℝ × ℝ × ℝ => θ.2.1 := continuous_snd.fst
    have c3 : Continuous fun θ : ℝ × ℝ × ℝ => θ.2.2 := continuous_snd.snd
    have cF : Continuous fun θ : ℝ × ℝ × ℝ => F3 θ.1 θ.2.1 θ.2.2 := by unfold F3; fun_prop
    simp only [hU, AdmissibleCoeffs, Set.ofPred_and]
    exact (((((isOpen_lt continuous_const c1).inter (isOpen_lt c1 c3)).inter (isOpen_lt c3 c2)).inter
      (isOpen_lt c2 continuous_const)).inter (isOpen_lt continuous_const c3)).inter (isOpen_lt continuous_const cF)
      |> fun h => by simpa [inter_assoc] using h
  have hmem : (aP, bP, lamPlus) ∈ U := by
    refine ⟨⟨?_, ?_, hl2, ?_, hl1⟩, F3_ref_pos hl1 hl2⟩
    · show 0 < aP; unfold aP; linarith
    · show aP < lamPlus; unfold aP; linarith
    · show bP < 1; unfold bP; linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUo _ hmem
  refine ⟨Metric.closedBall (aP, bP, lamPlus) (ρ / 2), isCompact_closedBall _ _,
    Metric.closedBall_mem_nhds _ (by positivity),
    fun θ hθ => (hball (Metric.closedBall_subset_ball (by linarith) hθ)).1, 1, one_pos, 1, one_pos, 1, one_pos, ?_⟩
  intro θ hθ ε hε _
  obtain ⟨hadm, hF3⟩ := hball (Metric.closedBall_subset_ball (by linarith) hθ)
  have hf : f θ.1 θ.2.1 θ.2.2 ≤ 0 := by
    obtain ⟨h1, h2, h3, h4, _⟩ := hadm
    unfold f
    have : 0 < θ.2.2 * (θ.2.2 - θ.1) * ((θ.2.1 - θ.2.2) * (1 - θ.2.2)) := by
      have hlam : 0 < θ.2.2 := h1.trans h2
      exact mul_pos (mul_pos hlam (sub_pos.2 h2)) (mul_pos (sub_pos.2 h3) (sub_pos.2 (h3.trans h4)))
    nlinarith
  have hall := periodicOrbits_encard_le_two hε hf hF3 (hne _ _ _ ε hε hadm hF3)
  exact le_trans (Set.encard_le_encard (fun O hO => hO.1)) hall

end Lie5
