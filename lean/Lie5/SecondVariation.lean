import Lie5.FlowDependence

/-!
# Second variation without a `C³` family

Route B′. For the family `φ r` of solutions with `φ r α = r` (global setting of `FlowDependence.lean`) the first
variation is `J(r, x) = exp ∫_α^x G_u(t, φ r t) dt`, and `∂ᵣ φ r x = J(r, x)` (`hasDerivAt_dependence`). Differentiating
this *explicit formula* under the integral sign gives

  `∂ᵣ J(r, x) = J(r, x) · ∫_α^x G_uu(t, φ r t) · J(r, t) dt`,

which needs only `G_u` differentiable in `u` with a bound along the trajectories near `r₀`; no `C³` regularity of the
family and no two-sided flow. This is exactly the content of the manuscript's `T'' = T' ∫ G_yy J`.

Fully proved (no `sorry`).
-/

open Set Filter Topology

namespace Lie5

/-- The first variation `J(r, x) = exp ∫_α^x G_u(t, φ r t) dt` (with clamping so it is globally defined). -/
noncomputable def firstVar (Gu : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (α β : ℝ) (r x : ℝ) : ℝ :=
  Real.exp (∫ t in α..x, Gu (clampI α β t) (φ r (clampI α β t)))

/-- **Second variation.** Under the hypotheses of `hasDerivAt_dependence`, and if near `r₀` the field `G_u` is
differentiable in `u` along the trajectories with bounded, continuous derivative `G_uu`, then
`r ↦ J(r, x)` is differentiable at `r₀` with derivative `J(r₀, x) · ∫_α^x G_uu(t, φ r₀ t) J(r₀, t) dt`. -/
theorem hasDerivAt_firstVar {G Gu Guu : ℝ → ℝ → ℝ} {α β K N ε₁ : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Icc α β, ∀ u v, |G x u - G x v| ≤ K * |u - v|)
    (hGu : ∀ x ∈ Icc α β, ∀ u, HasDerivAt (G x) (Gu x u) u)
    (hGuK : ∀ x ∈ Icc α β, ∀ u, |Gu x u| ≤ K)
    (hmod : ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc α β, ∀ u s, |s| ≤ σ → |Gu x (u + s) - Gu x u| ≤ η)
    (hGuc : ContinuousOn (fun p : ℝ × ℝ => Gu p.1 p.2) (Icc α β ×ˢ univ))
    {φ : ℝ → ℝ → ℝ} (hφ0 : ∀ r, φ r α = r)
    (hφ : ∀ r, ∀ x ∈ Icc α β, HasDerivWithinAt (φ r) (G x (φ r x)) (Icc α β) x)
    (r₀ : ℝ) (hε₁ : 0 < ε₁)
    (hGuu : ∀ r, |r - r₀| < ε₁ → ∀ t ∈ Icc α β, HasDerivAt (Gu t) (Guu t (φ r t)) (φ r t))
    (hGuuN : ∀ r, |r - r₀| < ε₁ → ∀ t ∈ Icc α β, |Guu t (φ r t)| ≤ N)
    (hGuuc : ∀ r, |r - r₀| < ε₁ → ContinuousOn (fun t => Guu t (φ r t)) (Icc α β))
    {x : ℝ} (hx : x ∈ Icc α β) :
    HasDerivAt (fun r => firstVar Gu φ α β r x)
      (firstVar Gu φ α β r₀ x * ∫ t in α..x, Guu (clampI α β t) (φ r₀ (clampI α β t))
        * firstVar Gu φ α β r₀ t) r₀ := by
  set cl := clampI α β with hcl
  have hclm : ∀ t, cl t ∈ Icc α β := clampI_mem hαβ
  have hcc : Continuous cl := continuous_clampI α β
  have hφc : ∀ r, ContinuousOn (φ r) (Icc α β) := fun r y hy => (hφ r y hy).continuousWithinAt
  -- the integrand `F r t` and its `r`-derivative `F' r t`
  set F : ℝ → ℝ → ℝ := fun r t => Gu (cl t) (φ r (cl t)) with hF
  set J : ℝ → ℝ → ℝ := fun r t => firstVar Gu φ α β r t with hJ
  set F' : ℝ → ℝ → ℝ := fun r t => Guu (cl t) (φ r (cl t)) * J r t with hF'
  have hFc : ∀ r, Continuous (F r) := fun r => by
    have h1 : Continuous fun t => φ r (cl t) := (hφc r).comp_continuous hcc hclm
    exact hGuc.comp_continuous (hcc.prodMk h1) (fun t => ⟨hclm t, mem_univ _⟩)
  have hJc : ∀ r, Continuous (J r) := fun r =>
    (intervalIntegral.continuous_primitive (fun a b => (hFc r).intervalIntegrable a b) α).rexp
  -- bound on `J`
  set M : ℝ := Real.exp (K * (β - α)) with hM
  have hJbd : ∀ r, ∀ y ∈ Icc α β, J r y ≤ M := by
    intro r y hy
    refine Real.exp_le_exp.2 ?_
    have h1 : ‖∫ t in α..y, F r t‖ ≤ K * |y - α| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        rw [Set.uIoc_of_le hy.1] at ht
        have htI : t ∈ Icc α β := ⟨ht.1.le, ht.2.trans hy.2⟩
        simp only [hF, hcl, clampI_of_mem htI, Real.norm_eq_abs]
        exact hGuK t htI _)
    rw [abs_of_nonneg (sub_nonneg.2 hy.1), Real.norm_eq_abs] at h1
    have := (le_abs_self _).trans h1
    nlinarith [hy.2]
  -- differentiate the integral under the integral sign
  have hxI : ∀ t ∈ uIoc α x, t ∈ Icc α β := fun t ht => by
    rw [Set.uIoc_of_le hx.1] at ht; exact ⟨ht.1.le, ht.2.trans hx.2⟩
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := r₀) (a := α) (b := x) (μ := MeasureTheory.volume)
    (s := Metric.ball r₀ ε₁) (bound := fun _ => N * M) (Metric.ball_mem_nhds r₀ hε₁)
    (Filter.Eventually.of_forall fun r => (hFc r).aestronglyMeasurable)
    ((hFc r₀).intervalIntegrable _ _)
    (by
      have h1 : Continuous fun t => Guu (cl t) (φ r₀ (cl t)) := by
        have := (hGuuc r₀ (by simpa using hε₁)).comp_continuous hcc hclm
        exact this
      exact (h1.mul (hJc r₀)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht r hr => by
      have hr' : |r - r₀| < ε₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      have htI := hxI t ht
      simp only [hF', hcl, clampI_of_mem htI, norm_mul, Real.norm_eq_abs]
      have h1 := hGuuN r hr' t htI
      have hJpos : 0 ≤ J r t := (Real.exp_pos _).le
      rw [abs_of_nonneg hJpos]
      exact mul_le_mul h1 (hJbd r t htI) hJpos (le_trans (abs_nonneg _) h1))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht r hr => by
      have hr' : |r - r₀| < ε₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      have htI := hxI t ht
      have hd := hasDerivAt_dependence hαβ hK hlip hGu hGuK hmod hGuc hφ0 hφ r htI
      have hcomp := (hGuu r hr' t htI).comp r hd
      simp only [hF, hF', hcl, clampI_of_mem htI]
      exact hcomp)
  -- chain rule through `exp`
  have hfin := hdom.2.exp
  exact hfin

end Lie5
