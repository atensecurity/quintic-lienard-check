import Bridge.Window
import Bridge.InnerEnd

/-!
# The local two-cycle bound, without the matching hypothesis

Built on `OAI.Analysis.LienardCycles` (OpenAI, Apache-2.0; their theorem that a quintic Liénard system has at most
two limit cycles is theirs) through `Bridge.AllOrbits`, and on `Bridge.InnerEnd`.

For small `ε` the equilibrium of `ẋ = F(x) − y`, `ẏ = ε(x − λ)` is an attracting node: in classical form,
`G(x) − G(0) > 2x` for small `x > 0` and `< 2x` for small `x < 0`, because `G'(0) = −f(λ)/√ε` is large. By
`matchingDelta_ne_zero_of_steep` the matching function is then not identically zero, so every zero is isolated and
OpenAI's count applies to all periodic orbits.

* `periodicOrbits_encard_le_two_of_node`: at most two periodic orbits in the plane, for `√ε ≤ m/8`.
* `local_two_cycle_bound_small_eps`: the window statement, with an `ε₀` uniform on a compact neighbourhood.
-/

open Set Filter Topology

namespace Lie5Bridge

open OAI OAI.QuinticLienard OAI.QuinticLienard.AxisFlow OAI.QuinticLienard.ScaledProfile

/-- **All periodic orbits, case 2, node at the origin.** No hypothesis on the matching function. -/
theorem periodicOrbits_encard_le_two_of_steep {F : Polynomial ℝ} {a : Fin 6 → ℝ} {Ta Tb : ℝ}
    (hF : ∀ x, F.eval x = poly a x) (h1 : 0 ≤ a 1) (h3 : a 3 < 0) (h5 : 0 ≤ a 5)
    (ha : Steep a Ta) (hb : Steep (-reflectX a) Tb) :
    {C : Set Plane | IsPeriodicOrbit F C}.encard ≤ 2 := by
  by_cases hne : (matchingDomain a (reflectX a)).Nonempty
  · exact periodicOrbits_encard_le_two_case2 hF h1 h3 h5 (matchingDelta_ne_zero_of_steep ha hb hne)
  · have : {C : Set Plane | IsPeriodicOrbit F C} = ∅ := by
      ext C
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hC
      obtain ⟨r, hr, -⟩ := hC.matching hF
      exact hne ⟨r, hr⟩
    rw [this]; simp

end Lie5Bridge

namespace Lie5

open OAI.QuinticLienard OAI.QuinticLienard.AxisFlow OAI.QuinticLienard.ScaledProfile Lie5Bridge

/-- Taylor coefficients of `F_{a,b}` at `λ` of orders 2, 3, 4 (up to sign). -/
noncomputable def k2 (a b lam : ℝ) : ℝ :=
  (4 * lam ^ 3 - 3 * (1 + a + b) * lam ^ 2 + 2 * (a * b + a + b) * lam - a * b) / 2
noncomputable def k3 (a b lam : ℝ) : ℝ := -F3 a b lam / 6
noncomputable def k4 (a b lam : ℝ) : ℝ := lam - (1 + a + b) / 4

lemma F_taylor (a b lam x : ℝ) :
    F a b (x + lam) - F a b lam =
      -(-f a b lam * x + k2 a b lam * x ^ 2 + k3 a b lam * x ^ 3 + k4 a b lam * x ^ 4 + x ^ 5 / 5) := by
  unfold F f k2 k3 k4 F3; ring

lemma poly_gcoef (a b lam s x : ℝ) : poly (gcoef a b lam s) x = -(1 / s) * F a b (x + lam) := by
  rw [← Gpoly_eval, Gpoly_eval_gcoef]; rfl

lemma poly_neg_reflectX (c : Fin 6 → ℝ) (x : ℝ) : poly (-reflectX c) x = -poly c (-x) := by
  rw [poly_neg]
  simp only [poly, reflectX_one, reflectX_two, reflectX_three, reflectX_four, reflectX_five]
  have : reflectX c 0 = c 0 := rfl
  rw [this]; ring

/-- **The node condition for our system.** If `−f(λ) ≥ m > 0`, the next three Taylor coefficients are bounded by
`B`, and `0 < s ≤ m/8`, then the classical form with `s = √ε` is steep on both sides. -/
theorem steep_gcoef {a b lam s m B : ℝ} (hs : 0 < s) (hm : 0 < m) (hB : 0 ≤ B) (hsm : s ≤ m / 8)
    (hf : m ≤ -f a b lam) (h2 : |k2 a b lam| ≤ B) (h3 : |k3 a b lam| ≤ B) (h4 : |k4 a b lam| ≤ B) :
    ∃ T > 0, Steep (gcoef a b lam s) T ∧ Steep (-reflectX (gcoef a b lam s)) T := by
  set X₀ := min 1 (m / (8 * (B + 1))) with hX₀
  have hX₀pos : 0 < X₀ := by positivity
  have hX₀1 : X₀ ≤ 1 := min_le_left _ _
  have hBX : B * X₀ ≤ m / 8 := by
    have h : X₀ ≤ m / (8 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hT : 0 < X₀ ^ 2 / 2 := by positivity
  -- the common estimates for `x = √(2v)`, `v ∈ (0, X₀²/2]`
  have hx : ∀ v ∈ Ioc 0 (X₀ ^ 2 / 2), 0 < Real.sqrt (2 * v) ∧ Real.sqrt (2 * v) ≤ X₀ := by
    intro v hv
    refine ⟨Real.sqrt_pos.2 (by linarith [hv.1]), ?_⟩
    rw [show X₀ = Real.sqrt (X₀ ^ 2) from (Real.sqrt_sq hX₀pos.le).symm]
    exact Real.sqrt_le_sqrt (by linarith [hv.2])
  have hinv : 0 < 1 / s := one_div_pos.2 hs
  have key : ∀ x : ℝ, 0 < x → x ≤ X₀ →
      2 * s * x < -f a b lam * x + k2 a b lam * x ^ 2 + k3 a b lam * x ^ 3 + k4 a b lam * x ^ 4 + x ^ 5 / 5 ∧
      -(-f a b lam * x) + k2 a b lam * x ^ 2 - k3 a b lam * x ^ 3 + k4 a b lam * x ^ 4 - x ^ 5 / 5 < -(2 * s * x) := by
    intro x hx0 hxX
    have hx1 : x ≤ 1 := hxX.trans hX₀1
    have e2 : x ^ 2 ≤ X₀ * x := by nlinarith
    have e3 : x ^ 3 ≤ X₀ * x := by nlinarith [mul_nonneg hx0.le hx0.le]
    have e4 : x ^ 4 ≤ X₀ * x := by nlinarith [mul_nonneg hx0.le hx0.le, pow_nonneg hx0.le 3]
    have p2 : 0 ≤ x ^ 2 := by positivity
    have p3 : 0 ≤ x ^ 3 := by positivity
    have p4 : 0 ≤ x ^ 4 := by positivity
    have p5 : 0 < x ^ 5 := by positivity
    have b2 : |k2 a b lam * x ^ 2| ≤ B * (X₀ * x) := by
      rw [abs_mul, abs_of_nonneg p2]; exact mul_le_mul h2 e2 p2 hB
    have b3 : |k3 a b lam * x ^ 3| ≤ B * (X₀ * x) := by
      rw [abs_mul, abs_of_nonneg p3]; exact mul_le_mul h3 e3 p3 hB
    have b4 : |k4 a b lam * x ^ 4| ≤ B * (X₀ * x) := by
      rw [abs_mul, abs_of_nonneg p4]; exact mul_le_mul h4 e4 p4 hB
    have hBx : B * (X₀ * x) ≤ m / 8 * x := by nlinarith
    have hfx : m * x ≤ -f a b lam * x := by nlinarith
    have hsx : 2 * s * x ≤ m / 4 * x := by nlinarith
    have hmx : 0 < m * x := by positivity
    obtain ⟨l2, u2⟩ := abs_le.1 b2
    obtain ⟨l3, u3⟩ := abs_le.1 b3
    obtain ⟨l4, u4⟩ := abs_le.1 b4
    constructor <;> linarith
  refine ⟨X₀ ^ 2 / 2, hT, ⟨hT, fun v hv => ?_⟩, ⟨hT, fun v hv => ?_⟩⟩
  · obtain ⟨hx0, hxX⟩ := hx v hv
    have hk := (key _ hx0 hxX).1
    show poly (gcoef a b lam s) 0 + 2 * Real.sqrt (2 * v) < poly (gcoef a b lam s) (root v)
    rw [show root v = Real.sqrt (2 * v) from rfl, poly_gcoef, poly_gcoef, zero_add]
    have hT' := F_taylor a b lam (Real.sqrt (2 * v))
    set x := Real.sqrt (2 * v)
    have : 2 * x < 1 / s * (-(F a b (x + lam) - F a b lam)) := by
      rw [hT', neg_neg, one_div, inv_mul_eq_div, lt_div_iff₀ hs]
      linarith
    linarith
  · obtain ⟨hx0, hxX⟩ := hx v hv
    have hk := (key _ hx0 hxX).2
    show poly (-reflectX (gcoef a b lam s)) 0 + 2 * Real.sqrt (2 * v) <
      poly (-reflectX (gcoef a b lam s)) (root v)
    rw [show root v = Real.sqrt (2 * v) from rfl, poly_neg_reflectX, poly_neg_reflectX, poly_gcoef, poly_gcoef,
      neg_zero, zero_add]
    have hT' := F_taylor a b lam (-Real.sqrt (2 * v))
    set x := Real.sqrt (2 * v)
    have : 1 / s * (-(F a b (-x + lam) - F a b lam)) < -(2 * x) := by
      rw [hT', neg_neg, one_div, inv_mul_eq_div, div_lt_iff₀ hs]
      have e : (-x) ^ 2 = x ^ 2 ∧ (-x) ^ 3 = -x ^ 3 ∧ (-x) ^ 4 = x ^ 4 ∧ (-x) ^ 5 = -x ^ 5 := by
        refine ⟨by ring, by ring, by ring, by ring⟩
      rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
      linarith
    linarith

/-- **Global form, small `ε`.** At most two periodic orbits in the plane. -/
theorem periodicOrbits_encard_le_two_of_node {a b lam ε m B : ℝ} (hε : 0 < ε) (hm : 0 < m) (hB : 0 ≤ B)
    (hsm : Real.sqrt ε ≤ m / 8) (hf : m ≤ -f a b lam) (h3 : 0 < F3 a b lam)
    (hk2 : |k2 a b lam| ≤ B) (hk3 : |k3 a b lam| ≤ B) (hk4 : |k4 a b lam| ≤ B) :
    {O : Set (ℝ × ℝ) | IsPeriodicOrbit a b lam ε O}.encard ≤ 2 := by
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  obtain ⟨T, -, hTa, hTb⟩ := steep_gcoef hs hm hB hsm hf hk2 hk3 hk4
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
    _ ≤ 2 := periodicOrbits_encard_le_two_of_steep hF h1 h3' h5 hTa hTb

/-- **At most two periodic orbits in the plane, small `ε`.** If `f(λ) < 0`, `F'''(λ) > 0` and `√ε ≤ −f(λ)/8`,
the system `ẋ = F(x) − y`, `ẏ = ε(x − λ)` has at most two periodic orbits. -/
theorem periodicOrbits_encard_le_two_small_eps {a b lam ε : ℝ} (hε : 0 < ε) (hf : f a b lam < 0)
    (h3 : 0 < F3 a b lam) (hs : Real.sqrt ε ≤ -f a b lam / 8) :
    {O : Set (ℝ × ℝ) | IsPeriodicOrbit a b lam ε O}.encard ≤ 2 :=
  periodicOrbits_encard_le_two_of_node (m := -f a b lam)
    (B := max |k2 a b lam| (max |k3 a b lam| |k4 a b lam|)) hε (neg_pos.2 hf)
    (le_max_of_le_left (abs_nonneg _)) hs le_rfl h3 (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

/-- **The local two-cycle bound for small `ε`**, with no hypothesis on the matching function: the statement of
`Lie5.local_two_cycle_bound` of the main package, for any `λ₊ ∈ (1/2, b_p)`. The bound is in fact global (all
periodic orbits in the plane), so the window sizes are taken to be `1`; `ε₀` is where the node condition holds
uniformly on the compact parameter set. -/
theorem local_two_cycle_bound_small_eps (lamPlus : ℝ) (hl1 : 1 / 2 < lamPlus) (hl2 : lamPlus < bP) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2 := by
  have hlo : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < 2.3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c1 : Continuous fun θ : ℝ × ℝ × ℝ => θ.1 := continuous_fst
  have c2 : Continuous fun θ : ℝ × ℝ × ℝ => θ.2.1 := continuous_snd.fst
  have c3 : Continuous fun θ : ℝ × ℝ × ℝ => θ.2.2 := continuous_snd.snd
  set U : Set (ℝ × ℝ × ℝ) := {θ | AdmissibleCoeffs θ ∧ 0 < F3 θ.1 θ.2.1 θ.2.2} with hU
  have hUo : IsOpen U := by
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
  set Θ := Metric.closedBall ((aP, bP, lamPlus) : ℝ × ℝ × ℝ) (ρ / 2) with hΘ
  have hΘc : IsCompact Θ := isCompact_closedBall _ _
  have hΘne : Θ.Nonempty := ⟨_, Metric.mem_closedBall_self (by positivity)⟩
  have hΘU : ∀ θ ∈ Θ, θ ∈ U := fun θ hθ => hball (Metric.closedBall_subset_ball (by linarith) hθ)
  have hfneg : ∀ θ ∈ Θ, 0 < -f θ.1 θ.2.1 θ.2.2 := by
    intro θ hθ
    obtain ⟨h1, h2, h3, h4, _⟩ := (hΘU θ hθ).1
    unfold f
    have : 0 < θ.2.2 * (θ.2.2 - θ.1) * ((θ.2.1 - θ.2.2) * (1 - θ.2.2)) :=
      mul_pos (mul_pos (h1.trans h2) (sub_pos.2 h2)) (mul_pos (sub_pos.2 h3) (sub_pos.2 (h3.trans h4)))
    nlinarith
  have cf : Continuous fun θ : ℝ × ℝ × ℝ => -f θ.1 θ.2.1 θ.2.2 := by unfold f; fun_prop
  have ck : Continuous fun θ : ℝ × ℝ × ℝ =>
      |k2 θ.1 θ.2.1 θ.2.2| + |k3 θ.1 θ.2.1 θ.2.2| + |k4 θ.1 θ.2.1 θ.2.2| := by
    unfold k2 k3 k4 F3; fun_prop
  obtain ⟨θm, hθm, hmin⟩ := hΘc.exists_isMinOn hΘne cf.continuousOn
  obtain ⟨θM, hθM, hmax⟩ := hΘc.exists_isMaxOn hΘne ck.continuousOn
  set m := -f θm.1 θm.2.1 θm.2.2 with hm
  set B := |k2 θM.1 θM.2.1 θM.2.2| + |k3 θM.1 θM.2.1 θM.2.2| + |k4 θM.1 θM.2.1 θM.2.2| with hB
  have hmpos : 0 < m := hfneg θm hθm
  have hBnn : 0 ≤ B := by positivity
  refine ⟨Θ, hΘc, Metric.closedBall_mem_nhds _ (by positivity), fun θ hθ => (hΘU θ hθ).1,
    1, one_pos, 1, one_pos, (m / 8) ^ 2, by positivity, ?_⟩
  intro θ hθ ε hε hε₀
  have hs : Real.sqrt ε ≤ m / 8 := ((Real.sqrt_lt' (by positivity)).2 hε₀).le
  have hfm : m ≤ -f θ.1 θ.2.1 θ.2.2 := hmin hθ
  have hkB : |k2 θ.1 θ.2.1 θ.2.2| + |k3 θ.1 θ.2.1 θ.2.2| + |k4 θ.1 θ.2.1 θ.2.2| ≤ B := hmax hθ
  have a2 := abs_nonneg (k2 θ.1 θ.2.1 θ.2.2)
  have a3 := abs_nonneg (k3 θ.1 θ.2.1 θ.2.2)
  have a4 := abs_nonneg (k4 θ.1 θ.2.1 θ.2.2)
  have hall := periodicOrbits_encard_le_two_of_node hε hmpos hBnn hs hfm (hΘU θ hθ).2
    (by linarith) (by linarith) (by linarith)
  exact le_trans (Set.encard_le_encard (fun O hO => hO.1)) hall

end Lie5
