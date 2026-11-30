module

public import Mathlib


/-!
# The variational step for the height map `T`

Left appendix, "Complete upper continuation": for the backward height field `dy/dx = G(x, y)` let
`T(y₀)` be the height reached at `x = λ` from `y(χ) = y₀`. With `a(x) = G_y`, `g(x) = G_yy` along the
trajectory, the first and second variations satisfy

  `J' = a J,  J(χ) = 1`,        `J₂' = a J₂ + g J²,  J₂(χ) = 0`,        `T' = J(λ)`, `T'' = J₂(λ)`.

* **Layer A** (this section): the pure linear-ODE facts. `J = exp ∫ a ∈ (0, 1]` when `a ≤ 0`, and
  `J₂ = J ∫ g J`, so `T''/T' = ∫ g J ≥ 0` when `g ≥ 0`.
* **Layer B**: derives the variational equations from a `C³` family of solutions of the ODE.

Fully proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Lie5

/-! ### Layer A: linear ODEs -/

/-- Uniqueness for the homogeneous linear ODE `K' = a K` with `K(c) = 0`. -/
theorem linear_ode_zero {a K : ℝ → ℝ} {c b : ℝ} (_hcb : c ≤ b) (ha : Continuous a)
    (hK : ∀ x ∈ Icc c b, HasDerivAt K (a x * K x) x) (h0 : K c = 0) :
    ∀ x ∈ Icc c b, K x = 0 := by
  set A : ℝ → ℝ := fun x => ∫ t in c..x, a t with hA
  have hAd : ∀ x, HasDerivAt A (a x) x := fun x => (ha.integral_hasStrictDerivAt c x).hasDerivAt
  have hE : ∀ x, HasDerivAt (fun x => Real.exp (-A x)) (Real.exp (-A x) * (-a x)) x :=
    fun x => (hAd x).neg.exp
  have hP : ∀ x ∈ Icc c b,
      HasDerivAt (fun x => K x * Real.exp (-A x)) 0 x := by
    intro x hx
    have := (hK x hx).mul (hE x)
    convert this using 1
    ring
  have hcont : ContinuousOn (fun x => K x * Real.exp (-A x)) (Icc c b) :=
    fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun x hx => (hP x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
  intro x hx
  have h1 := hconst x hx
  have hAc : A c = 0 := by simp [hA]
  rw [h0, hAc] at h1
  simpa using h1

/-- `J' = a J`, `J(c) = 1` forces `J = exp ∫ a`. -/
theorem linear_ode_exp {a J : ℝ → ℝ} {c b : ℝ} (hcb : c ≤ b) (ha : Continuous a)
    (hJ : ∀ x ∈ Icc c b, HasDerivAt J (a x * J x) x) (h0 : J c = 1) :
    ∀ x ∈ Icc c b, J x = Real.exp (∫ t in c..x, a t) := by
  set A : ℝ → ℝ := fun x => ∫ t in c..x, a t with hA
  have hAd : ∀ x, HasDerivAt A (a x) x := fun x => (ha.integral_hasStrictDerivAt c x).hasDerivAt
  have hK : ∀ x ∈ Icc c b,
      HasDerivAt (fun x => J x - Real.exp (A x)) (a x * (J x - Real.exp (A x))) x := by
    intro x hx
    have := (hJ x hx).sub (hAd x).exp
    convert this using 1
    ring
  have hAc : A c = 0 := by simp [hA]
  have := linear_ode_zero hcb ha hK (by simp [h0, hAc])
  intro x hx
  have := this x hx
  simp only [hA] at this
  linarith

/-- **First variation.** If `a ≤ 0` then `0 < J ≤ 1`: the height map is a (weak) contraction, `T' ∈ (0, 1]`. -/
theorem first_variation_bounds {a J : ℝ → ℝ} {c b : ℝ} (hcb : c ≤ b) (ha : Continuous a)
    (hJ : ∀ x ∈ Icc c b, HasDerivAt J (a x * J x) x) (h0 : J c = 1)
    (hneg : ∀ x ∈ Icc c b, a x ≤ 0) : ∀ x ∈ Icc c b, 0 < J x ∧ J x ≤ 1 := by
  intro x hx
  rw [linear_ode_exp hcb ha hJ h0 x hx]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
  have h : 0 ≤ ∫ t in c..x, -a t := by
    apply intervalIntegral.integral_nonneg hx.1
    intro t ht
    have := hneg t ⟨ht.1, ht.2.trans hx.2⟩
    linarith
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- **Second variation (variation of constants).** If `J' = a J`, `J(c) = 1`,
`J₂' = a J₂ + g J²`, `J₂(c) = 0`, then `J₂ = J · ∫ g J`; i.e. `T''/T' = ∫_χ^λ G_yy J dx`. -/
theorem second_variation {a g J J₂ : ℝ → ℝ} {c b : ℝ} (hcb : c ≤ b) (ha : Continuous a)
    (hg : Continuous g)
    (hJ : ∀ x ∈ Icc c b, HasDerivAt J (a x * J x) x) (h0 : J c = 1)
    (hJ₂ : ∀ x ∈ Icc c b, HasDerivAt J₂ (a x * J₂ x + g x * J x ^ 2) x) (h₂0 : J₂ c = 0) :
    ∀ x ∈ Icc c b, J₂ x = J x * ∫ t in c..x, g t * J t := by
  -- clamp J to a globally continuous function agreeing with J on [c, b]
  set cl : ℝ → ℝ := fun x => max c (min x b) with hcl
  have hclc : Continuous cl := by simp only [hcl]; fun_prop
  have hclI : ∀ x ∈ Icc c b, cl x = x := by
    intro x hx; simp only [hcl]; rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclm : ∀ x, cl x ∈ Icc c b := fun x =>
    ⟨le_max_left _ _, max_le hcb (min_le_right _ _)⟩
  have hJc : ContinuousOn J (Icc c b) := fun x hx => (hJ x hx).continuousAt.continuousWithinAt
  have hJcl : Continuous fun x => J (cl x) := hJc.comp_continuous hclc hclm
  set I : ℝ → ℝ := fun x => ∫ t in c..x, g t * J (cl t) with hI
  have hIc : Continuous fun t => g t * J (cl t) := hg.mul hJcl
  have hId : ∀ x, HasDerivAt I (g x * J (cl x)) x := fun x => (hIc.integral_hasStrictDerivAt c x).hasDerivAt
  have hK : ∀ x ∈ Icc c b,
      HasDerivAt (fun x => J₂ x - J x * I x) (a x * (J₂ x - J x * I x)) x := by
    intro x hx
    have := (hJ₂ x hx).sub ((hJ x hx).mul (hId x))
    rw [hclI x hx] at this
    convert this using 1
    ring
  have hI0 : I c = 0 := by simp [hI]
  have hz := linear_ode_zero hcb ha hK (by simp [h₂0, h0, hI0])
  intro x hx
  have h1 := hz x hx
  have h2 : I x = ∫ t in c..x, g t * J t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    simp only [hclI t ⟨ht.1, ht.2.trans hx.2⟩]
  rw [← h2]; linarith

/-- If moreover `g ≥ 0` and `J > 0` (e.g. `a ≤ 0`), then `T'' / T' = J₂ / J ≥ 0`. -/
theorem second_variation_nonneg {a g J J₂ : ℝ → ℝ} {c b : ℝ} (hcb : c ≤ b) (ha : Continuous a)
    (hg : Continuous g)
    (hJ : ∀ x ∈ Icc c b, HasDerivAt J (a x * J x) x) (h0 : J c = 1)
    (hJ₂ : ∀ x ∈ Icc c b, HasDerivAt J₂ (a x * J₂ x + g x * J x ^ 2) x) (h₂0 : J₂ c = 0)
    (hneg : ∀ x ∈ Icc c b, a x ≤ 0) (hgpos : ∀ x ∈ Icc c b, 0 ≤ g x) :
    ∀ x ∈ Icc c b, 0 ≤ J₂ x / J x := by
  intro x hx
  have hb := first_variation_bounds hcb ha hJ h0 hneg
  rw [second_variation hcb ha hg hJ h0 hJ₂ h₂0 x hx, mul_div_cancel_left₀ _ (hb x hx).1.ne']
  apply intervalIntegral.integral_nonneg hx.1
  intro t ht
  exact mul_nonneg (hgpos t ⟨ht.1, ht.2.trans hx.2⟩) (hb t ⟨ht.1, ht.2.trans hx.2⟩).1.le

/-! ### Layer B: the variational equations of a `C³` family of solutions -/


/-- Derivative of `t ↦ (fderiv W (line t)) w` along a line. -/
theorem deriv_fderiv_along {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hW : ContDiffAt ℝ 2 W p)
    (u w : ℝ × ℝ) {line : ℝ → ℝ × ℝ} {t₀ : ℝ} (hline : HasDerivAt line u t₀) (hp : line t₀ = p) :
    HasDerivAt (fun t => fderiv ℝ W (line t) w) (fderiv ℝ (fderiv ℝ W) p u w) t₀ := by
  subst hp
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ W) (line t₀) := hW.fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) (line t₀)) (line t₀) :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt
  have h3 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (line t₀) h2
  have h4 := h3.comp_hasDerivAt t₀ hline
  exact h4

/-- Symmetry of the second derivative. -/
theorem fderiv_fderiv_symm {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hW : ContDiffAt ℝ 2 W p) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ W) p v w = fderiv ℝ (fderiv ℝ W) p w v :=
  (hW.isSymmSndFDerivAt (by simp)) v w

/-- **First variation equation.** For a `C²` family `Y(s, x)` of solutions of `∂ₓ Y = G(x, Y)` on an open
set `U`, `J = ∂ₛ Y` satisfies `∂ₓ J = G_y(x, Y) J`. -/
theorem first_variation_eq {Y : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hY : ContDiffOn ℝ 2 Y U) {G Gy : ℝ → ℝ → ℝ}
    (hode : ∀ q ∈ U, fderiv ℝ Y q (0, 1) = G q.2 (Y q))
    (hG : ∀ q ∈ U, HasDerivAt (G q.2) (Gy q.2 (Y q)) (Y q))
    {s x : ℝ} (hq : (s, x) ∈ U) :
    HasDerivAt (fun t => fderiv ℝ Y (s, t) (1, 0))
      (Gy x (Y (s, x)) * fderiv ℝ Y (s, x) (1, 0)) x := by
  have hYq : ContDiffAt ℝ 2 Y (s, x) := hY.contDiffAt (hU.mem_nhds hq)
  have hlx : HasDerivAt (fun t : ℝ => (s, t)) ((0, 1) : ℝ × ℝ) x :=
    (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
  have hls : HasDerivAt (fun r : ℝ => (r, x)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have hs1 := deriv_fderiv_along hYq (0, 1) (1, 0) hlx rfl
  have hs2 := deriv_fderiv_along hYq (1, 0) (0, 1) hls rfl
  have hYline : HasDerivAt (fun r => Y (r, x)) (fderiv ℝ Y (s, x) (1, 0)) s := by
    have := ((hYq.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s hls
    exact this
  have hcomp : HasDerivAt (fun r => G x (Y (r, x)))
      (Gy x (Y (s, x)) * fderiv ℝ Y (s, x) (1, 0)) s :=
    (hG (s, x) hq).comp s hYline
  have hev : (fun r => G x (Y (r, x))) =ᶠ[𝓝 s] (fun r => fderiv ℝ Y (r, x) (0, 1)) := by
    have hopen : IsOpen ((fun r : ℝ => (r, x)) ⁻¹' U) :=
      hU.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact (hode (r, x) hr).symm
  have hcomp' := hcomp.congr_of_eventuallyEq hev.symm
  have huniq := hs2.unique hcomp'
  rw [fderiv_fderiv_symm hYq (0, 1) (1, 0), huniq] at hs1
  exact hs1

/-- `J = ∂ₛ Y` as a function on the plane. -/
noncomputable def Jfun (Y : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => fderiv ℝ Y q (1, 0)

/-- **Second variation equation.** For a `C³` family of solutions, `J₂ = ∂ₛ J` satisfies
`∂ₓ J₂ = G_y J₂ + G_yy J²`. -/
theorem second_variation_eq {Y : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hY : ContDiffOn ℝ 3 Y U) {G Gy Gyy : ℝ → ℝ → ℝ}
    (hode : ∀ q ∈ U, fderiv ℝ Y q (0, 1) = G q.2 (Y q))
    (hG : ∀ q ∈ U, HasDerivAt (G q.2) (Gy q.2 (Y q)) (Y q))
    (hGy : ∀ q ∈ U, HasDerivAt (Gy q.2) (Gyy q.2 (Y q)) (Y q))
    {s x : ℝ} (hq : (s, x) ∈ U) :
    HasDerivAt (fun t => fderiv ℝ (Jfun Y) (s, t) (1, 0))
      (Gy x (Y (s, x)) * fderiv ℝ (Jfun Y) (s, x) (1, 0)
        + Gyy x (Y (s, x)) * Jfun Y (s, x) ^ 2) x := by
  have hY2 : ContDiffOn ℝ 2 Y U := hY.of_le (by norm_num)
  -- `Jfun Y` is `C²` at every point of `U`
  have hJ2 : ∀ r ∈ U, ContDiffAt ℝ 2 (Jfun Y) r := by
    intro r hr
    have h3 : ContDiffAt ℝ 3 Y r := hY.contDiffAt (hU.mem_nhds hr)
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ Y) r := h3.fderiv_right (by norm_num)
    exact h2.clm_apply contDiffAt_const
  have hYq : ContDiffAt ℝ 2 Y (s, x) := hY2.contDiffAt (hU.mem_nhds hq)
  have hJq := hJ2 (s, x) hq
  have hlx : HasDerivAt (fun t : ℝ => (s, t)) ((0, 1) : ℝ × ℝ) x :=
    (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
  have hls : HasDerivAt (fun r : ℝ => (r, x)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  -- ∂ₓ (Jfun) = G_y J on all of U
  have hxJ : ∀ r ∈ U, fderiv ℝ (Jfun Y) r (0, 1) = Gy r.2 (Y r) * Jfun Y r := by
    intro r hr
    have hr2 : ContDiffAt ℝ 2 Y r := hY2.contDiffAt (hU.mem_nhds hr)
    have hfv := first_variation_eq hU hY2 hode hG (s := r.1) (x := r.2) (by simpa using hr)
    have hlr : HasDerivAt (fun t : ℝ => (r.1, t)) ((0, 1) : ℝ × ℝ) r.2 :=
      (hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2)
    have hd : HasDerivAt (fun t => Jfun Y (r.1, t)) (fderiv ℝ (Jfun Y) r (0, 1)) r.2 := by
      have := (((hJ2 r hr).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt r.2 hlr
      exact this
    exact hd.unique hfv
  have hs1 := deriv_fderiv_along hJq (0, 1) (1, 0) hlx rfl
  have hs2 := deriv_fderiv_along hJq (1, 0) (0, 1) hls rfl
  have hYline : HasDerivAt (fun r => Y (r, x)) (Jfun Y (s, x)) s := by
    have := ((hYq.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s hls
    exact this
  have hJline : HasDerivAt (fun r => Jfun Y (r, x)) (fderiv ℝ (Jfun Y) (s, x) (1, 0)) s := by
    have := ((hJq.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s hls
    exact this
  have hGyline : HasDerivAt (fun r => Gy x (Y (r, x))) (Gyy x (Y (s, x)) * Jfun Y (s, x)) s :=
    (hGy (s, x) hq).comp s hYline
  have hprod := hGyline.mul hJline
  have hev : (fun r => Gy x (Y (r, x)) * Jfun Y (r, x)) =ᶠ[𝓝 s]
      (fun r => fderiv ℝ (Jfun Y) (r, x) (0, 1)) := by
    have hopen : IsOpen ((fun r : ℝ => (r, x)) ⁻¹' U) :=
      hU.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact (hxJ (r, x) hr).symm
  have hprod' := hprod.congr_of_eventuallyEq hev.symm
  have huniq := hs2.unique hprod'
  rw [fderiv_fderiv_symm hJq (0, 1) (1, 0), huniq] at hs1
  convert hs1 using 1
  simp only [Jfun]
  ring


/-! ### Assembly: `T'` and `T''` of the height map -/

/-- **The variational step.** Let `Y(r, x)` be a `C³` family of solutions of `∂ₓ Y = G(x, Y)` with
`Y(r, χ) = r`, defined near the segment `{s} × [χ, λ]`, and let `T(r) = Y(r, λ)`. Along the trajectory put
`a = G_y`, `g = G_yy`, `J = ∂ₛ Y`, `J₂ = ∂ₛ J`. Then

* `T' = J(λ) = exp ∫_χ^λ a` and `T'' = J₂(λ) = T' · ∫_χ^λ g J`;
* if `a ≤ 0` along the trajectory then `0 < T' ≤ 1`;
* if moreover `g ≥ 0` then `T'' / T' ≥ 0`. -/
theorem height_map_variation {Y : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hY : ContDiffOn ℝ 3 Y U) {G Gy Gyy : ℝ → ℝ → ℝ}
    (hode : ∀ q ∈ U, fderiv ℝ Y q (0, 1) = G q.2 (Y q))
    (hG : ∀ q ∈ U, HasDerivAt (G q.2) (Gy q.2 (Y q)) (Y q))
    (hGy : ∀ q ∈ U, HasDerivAt (Gy q.2) (Gyy q.2 (Y q)) (Y q))
    {χ lam s : ℝ} (hcl : χ ≤ lam) (hseg : ∀ x ∈ Icc χ lam, (s, x) ∈ U)
    (hini : ∀ r, (r, χ) ∈ U → Y (r, χ) = r)
    (hac : ContinuousOn (fun x => Gy x (Y (s, x))) (Icc χ lam))
    (hgc : ContinuousOn (fun x => Gyy x (Y (s, x))) (Icc χ lam)) :
    HasDerivAt (fun r => Y (r, lam)) (Jfun Y (s, lam)) s ∧
    HasDerivAt (fun r => Jfun Y (r, lam)) (fderiv ℝ (Jfun Y) (s, lam) (1, 0)) s ∧
    Jfun Y (s, lam) = Real.exp (∫ x in χ..lam, Gy x (Y (s, x))) ∧
    fderiv ℝ (Jfun Y) (s, lam) (1, 0)
      = Jfun Y (s, lam) * ∫ x in χ..lam, Gyy x (Y (s, x)) * Jfun Y (s, x) ∧
    ((∀ x ∈ Icc χ lam, Gy x (Y (s, x)) ≤ 0) → 0 < Jfun Y (s, lam) ∧ Jfun Y (s, lam) ≤ 1) ∧
    ((∀ x ∈ Icc χ lam, Gy x (Y (s, x)) ≤ 0) → (∀ x ∈ Icc χ lam, 0 ≤ Gyy x (Y (s, x))) →
      0 ≤ fderiv ℝ (Jfun Y) (s, lam) (1, 0) / Jfun Y (s, lam)) := by
  have hY2 : ContDiffOn ℝ 2 Y U := hY.of_le (by norm_num)
  have hYat : ∀ r ∈ U, ContDiffAt ℝ 2 Y r := fun r hr => hY2.contDiffAt (hU.mem_nhds hr)
  have hJ2 : ∀ r ∈ U, ContDiffAt ℝ 2 (Jfun Y) r := by
    intro r hr
    have h3 : ContDiffAt ℝ 3 Y r := hY.contDiffAt (hU.mem_nhds hr)
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ Y) r := h3.fderiv_right (by norm_num)
    exact h2.clm_apply contDiffAt_const
  have hls : ∀ x : ℝ, HasDerivAt (fun r : ℝ => (r, x)) ((1, 0) : ℝ × ℝ) s :=
    fun x => (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have hopen : ∀ x : ℝ, IsOpen ((fun r : ℝ => (r, x)) ⁻¹' U) :=
    fun x => hU.preimage (continuous_id.prodMk continuous_const)
  have hJχ : ∀ r, (r, χ) ∈ U → Jfun Y (r, χ) = 1 := by
    intro r hr
    have hl : HasDerivAt (fun t : ℝ => (t, χ)) ((1, 0) : ℝ × ℝ) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r χ)
    have hd : HasDerivAt (fun t => Y (t, χ)) (Jfun Y (r, χ)) r :=
      (((hYat _ hr).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt r hl
    have hev : (fun t => Y (t, χ)) =ᶠ[𝓝 r] (fun t => t) := by
      filter_upwards [(hopen χ).mem_nhds hr] with t ht using hini t ht
    exact hd.unique ((hasDerivAt_id r).congr_of_eventuallyEq hev)
  have hsχ : (s, χ) ∈ U := hseg χ ⟨le_rfl, hcl⟩
  have hJ₂χ : fderiv ℝ (Jfun Y) (s, χ) (1, 0) = 0 := by
    have hd : HasDerivAt (fun t => Jfun Y (t, χ)) (fderiv ℝ (Jfun Y) (s, χ) (1, 0)) s := by
      have := (((hJ2 _ hsχ).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s (hls χ)
      exact this
    have hev : (fun t => Jfun Y (t, χ)) =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
      filter_upwards [(hopen χ).mem_nhds hsχ] with t ht using hJχ t ht
    exact hd.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  set cl : ℝ → ℝ := fun x => max χ (min x lam) with hcl'
  have hclc : Continuous cl := by simp only [hcl']; fun_prop
  have hclI : ∀ x ∈ Icc χ lam, cl x = x := by
    intro x hx; simp only [hcl']; rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclm : ∀ x, cl x ∈ Icc χ lam := fun x =>
    ⟨le_max_left _ _, max_le hcl (min_le_right _ _)⟩
  have hA : Continuous fun x => Gy (cl x) (Y (s, cl x)) := hac.comp_continuous hclc hclm
  have hGg : Continuous fun x => Gyy (cl x) (Y (s, cl x)) := hgc.comp_continuous hclc hclm
  have hJode : ∀ x ∈ Icc χ lam, HasDerivAt (fun t => Jfun Y (s, t))
      ((fun x => Gy (cl x) (Y (s, cl x))) x * Jfun Y (s, x)) x := by
    intro x hx
    simp only [hclI x hx]
    exact first_variation_eq hU hY2 hode hG (hseg x hx)
  have hJ₂ode : ∀ x ∈ Icc χ lam, HasDerivAt (fun t => fderiv ℝ (Jfun Y) (s, t) (1, 0))
      ((fun x => Gy (cl x) (Y (s, cl x))) x * fderiv ℝ (Jfun Y) (s, x) (1, 0)
        + (fun x => Gyy (cl x) (Y (s, cl x))) x * Jfun Y (s, x) ^ 2) x := by
    intro x hx
    simp only [hclI x hx]
    exact second_variation_eq hU hY hode hG hGy (hseg x hx)
  have hJ0 : Jfun Y (s, χ) = 1 := hJχ s hsχ
  have hexp := linear_ode_exp hcl hA (J := fun t => Jfun Y (s, t)) hJode hJ0
  have hsv := second_variation hcl hA hGg (J := fun t => Jfun Y (s, t))
    (J₂ := fun t => fderiv ℝ (Jfun Y) (s, t) (1, 0)) hJode hJ0 hJ₂ode hJ₂χ
  have hlamI : lam ∈ Icc χ lam := ⟨hcl, le_rfl⟩
  have hsl : (s, lam) ∈ U := hseg lam hlamI
  have hTd : HasDerivAt (fun r => Y (r, lam)) (Jfun Y (s, lam)) s :=
    (((hYat _ hsl).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s (hls lam)
  have hT'd : HasDerivAt (fun r => Jfun Y (r, lam)) (fderiv ℝ (Jfun Y) (s, lam) (1, 0)) s := by
    have := (((hJ2 _ hsl).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s (hls lam)
    exact this
  have e1 : Jfun Y (s, lam) = Real.exp (∫ x in χ..lam, Gy x (Y (s, x))) := by
    refine Eq.trans (hexp lam hlamI) ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcl] at ht
    simp only [hclI t ht]
  have e2 : fderiv ℝ (Jfun Y) (s, lam) (1, 0)
      = Jfun Y (s, lam) * ∫ x in χ..lam, Gyy x (Y (s, x)) * Jfun Y (s, x) := by
    refine Eq.trans (hsv lam hlamI) ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcl] at ht
    simp only [hclI t ht]
  refine ⟨hTd, hT'd, e1, e2, ?_, ?_⟩
  · intro hneg
    exact first_variation_bounds hcl hA hJode hJ0
      (fun x hx => by simpa [hclI x hx] using hneg x hx) lam hlamI
  · intro hneg hpos
    exact second_variation_nonneg hcl hA hGg hJode hJ0 hJ₂ode hJ₂χ
      (fun x hx => by simpa [hclI x hx] using hneg x hx)
      (fun x hx => by simpa [hclI x hx] using hpos x hx) lam hlamI

end Lie5
