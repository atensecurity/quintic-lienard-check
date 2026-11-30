module

public import Mathlib


/-!
# Dependence of ODE solutions on initial data (stage 1: existence and Lipschitz dependence)

Route B toward `FlowSmooth`. For a scalar field `G(x, u)` on `[α, β] × ℝ`, globally Lipschitz in `u`
with constant `K`, bounded by `L`, and continuous in `x`:

* `exists_solution` — for every initial value `r` there is a solution `φ` on all of `[α, β]` with `φ α = r`
  (Mathlib's Picard–Lindelöf);
* `lipschitz_dependence` — two solutions satisfy `|φ x − ψ x| ≤ |φ α − ψ α| · exp (K (x − α))` (Grönwall);
* `hasDerivAt_dependence` — stage 2: `r ↦ φ r x` is differentiable with derivative `exp ∫_α^x G_u(t, φ r₀ t) dt`
  (Grönwall for approximate trajectories applied to `φ r₀ + J · (r − r₀)`);
* `hasFDerivAt_of_partials`, `contDiffOn_one_of_partials` — stage 3: continuous partial derivatives give a `C¹`
  function (not in Mathlib).

Fully proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology NNReal

namespace Lie5

/-- Global existence on `[α, β]` for a bounded, globally Lipschitz field. -/
theorem exists_solution {G : ℝ → ℝ → ℝ} {α β K L : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc α β, ∀ u v, |G x u - G x v| ≤ K * |u - v|)
    (hbd : ∀ x ∈ Icc α β, ∀ u, |G x u| ≤ L)
    (hcont : ∀ u, ContinuousOn (fun x => G x u) (Icc α β)) (r : ℝ) :
    ∃ φ : ℝ → ℝ, φ α = r ∧ ∀ x ∈ Icc α β, HasDerivWithinAt φ (G x (φ x)) (Icc α β) x := by
  let Kn : ℝ≥0 := ⟨K, hK⟩
  let Ln : ℝ≥0 := ⟨L, hL⟩
  let Bn : ℝ≥0 := ⟨β - α, by linarith⟩
  let t₀ : Icc α β := ⟨α, le_rfl, hαβ⟩
  have hPL : IsPicardLindelof G t₀ r (Ln * Bn) 0 Ln Kn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro u _ v _
      rw [Real.dist_eq, Real.dist_eq]
      exact hlip t ht u v
    · intro u _; exact hcont u
    · intro t ht u _
      rw [Real.norm_eq_abs]; exact hbd t ht u
    · have hmax : max (β - (t₀ : ℝ)) ((t₀ : ℝ) - α) = β - α := by
        show max (β - α) (α - α) = β - α
        rw [sub_self]; exact max_eq_left (by linarith)
      rw [hmax, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      exact le_refl _
  obtain ⟨φ, hφ0, hφ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨φ, hφ0, hφ⟩

/-- **Lipschitz dependence on initial data** (Grönwall). -/
theorem lipschitz_dependence {G : ℝ → ℝ → ℝ} {α β K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Icc α β, ∀ u v, |G x u - G x v| ≤ K * |u - v|) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc α β, HasDerivWithinAt φ (G x (φ x)) (Icc α β) x)
    (hψ : ∀ x ∈ Icc α β, HasDerivWithinAt ψ (G x (ψ x)) (Icc α β) x) :
    ∀ x ∈ Icc α β, |φ x - ψ x| ≤ |φ α - ψ α| * Real.exp (K * (x - α)) := by
  rcases lt_or_ge β α with hba | hαβ
  · intro x hx; exact absurd hx.1 (not_le.2 (lt_of_le_of_lt hx.2 hba))
  have hKn : (⟨K, hK⟩ : ℝ≥0) = Real.toNNReal K := by
    ext; simp [Real.coe_toNNReal _ hK]
  have key := dist_le_of_trajectories_ODE_of_mem (K := ⟨K, hK⟩) (s := fun _ => (univ : Set ℝ))
    (v := G) (f := φ) (g := ψ) (a := α) (b := β) (δ := |φ α - ψ α|)
    (fun t ht => LipschitzOnWith.of_dist_le_mul (fun u _ v _ => by
      rw [Real.dist_eq, Real.dist_eq]; exact hlip t ⟨ht.1, ht.2.le⟩ u v))
    (fun x hx => (hφ x hx).continuousWithinAt)
    (fun t ht => (hφ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun _ _ => trivial)
    (fun x hx => (hψ x hx).continuousWithinAt)
    (fun t ht => (hψ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun _ _ => trivial) (by rw [Real.dist_eq])
  intro x hx
  have := key x hx
  rw [Real.dist_eq] at this
  exact this

/-- `e^y − 1 ≤ y e^y` for `y ≥ 0`. -/
private lemma exp_sub_one_le (y : ℝ) (_hy : 0 ≤ y) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

/-- Grönwall's bound with zero initial error is `≤ ε · x · e^{K x}`. -/
private lemma gronwallBound_zero_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · subst h; simp
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have h1 := exp_sub_one_le (K * x) (by positivity)
    have h2 : ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε / K * (K * x * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by field_simp
    simp only [zero_mul]
    nlinarith

/-- First-order Taylor bound, uniform in `(x, u)`, from a uniform modulus of continuity of `G_u`. -/
private lemma taylor_uniform {G Gu : ℝ → ℝ → ℝ} {α β : ℝ}
    (hGu : ∀ x ∈ Icc α β, ∀ u, HasDerivAt (G x) (Gu x u) u)
    (hmod : ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc α β, ∀ u s, |s| ≤ σ → |Gu x (u + s) - Gu x u| ≤ η) :
    ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc α β, ∀ u s, |s| ≤ σ →
      |G x (u + s) - G x u - Gu x u * s| ≤ η * |s| := by
  intro η hη
  obtain ⟨σ, hσ, hσ'⟩ := hmod η hη
  refine ⟨σ, hσ, fun x hx u s hs => ?_⟩
  set S : Set ℝ := Icc (u - |s|) (u + |s|) with hS
  have hd : ∀ w, HasDerivAt (fun w => G x w - Gu x u * w) (Gu x w - Gu x u) w := fun w => by
    have := (hGu x hx w).sub ((hasDerivAt_id w).const_mul (Gu x u))
    exact this.congr_deriv (by ring)
  have hbd : ∀ w ∈ S, ‖Gu x w - Gu x u‖ ≤ η := by
    intro w hw
    have hws : |w - u| ≤ |s| := by
      rw [abs_le]; constructor <;> linarith [hw.1, hw.2, abs_nonneg s]
    have := hσ' x hx u (w - u) (hws.trans hs)
    rw [Real.norm_eq_abs]
    simpa using this
  have hu : u ∈ S := ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
  have hus : u + s ∈ S := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => G x w - Gu x u * w) (f' := fun w => Gu x w - Gu x u)
    (fun w _ => (hd w).hasDerivWithinAt) hbd (convex_Icc _ _) hu hus
  simp only [Real.norm_eq_abs] at key
  have e : G x (u + s) - Gu x u * (u + s) - (G x u - Gu x u * u) = G x (u + s) - G x u - Gu x u * s := by
    ring
  rw [e, add_sub_cancel_left] at key
  exact key

/-- Clamp to `[α, β]`. -/
noncomputable def clampI (α β t : ℝ) : ℝ := max α (min t β)

lemma continuous_clampI (α β : ℝ) : Continuous (clampI α β) := by
  unfold clampI; fun_prop

lemma clampI_mem {α β : ℝ} (h : α ≤ β) (t : ℝ) : clampI α β t ∈ Icc α β :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma clampI_of_mem {α β t : ℝ} (ht : t ∈ Icc α β) : clampI α β t = t := by
  unfold clampI; rw [min_eq_left ht.2, max_eq_right ht.1]

/-- **Stage 2: differentiable dependence on the initial value.** Let `φ r` be solutions on `[α, β]` of
`u' = G(x, u)` with `φ r α = r`, where `G` is `K`-Lipschitz in `u`, `C¹` in `u` with a uniform modulus of
continuity for `G_u`, and `G_u` jointly continuous. Then `r ↦ φ r x` is differentiable at every `r₀` with
derivative `exp ∫_α^x G_u(t, φ r₀ t) dt`. -/
theorem hasDerivAt_dependence {G Gu : ℝ → ℝ → ℝ} {α β K : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Icc α β, ∀ u v, |G x u - G x v| ≤ K * |u - v|)
    (hGu : ∀ x ∈ Icc α β, ∀ u, HasDerivAt (G x) (Gu x u) u)
    (hGuK : ∀ x ∈ Icc α β, ∀ u, |Gu x u| ≤ K)
    (hmod : ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc α β, ∀ u s, |s| ≤ σ → |Gu x (u + s) - Gu x u| ≤ η)
    (hGuc : ContinuousOn (fun p : ℝ × ℝ => Gu p.1 p.2) (Icc α β ×ˢ univ))
    {φ : ℝ → ℝ → ℝ} (hφ0 : ∀ r, φ r α = r)
    (hφ : ∀ r, ∀ x ∈ Icc α β, HasDerivWithinAt (φ r) (G x (φ r x)) (Icc α β) x)
    (r₀ : ℝ) {x : ℝ} (hx : x ∈ Icc α β) :
    HasDerivAt (fun r => φ r x)
      (Real.exp (∫ t in α..x, Gu (clampI α β t) (φ r₀ (clampI α β t)))) r₀ := by
  set cl := clampI α β with hcl
  have hclm : ∀ t, cl t ∈ Icc α β := clampI_mem hαβ
  have hcc : Continuous cl := continuous_clampI α β
  have hφc : ∀ r, ContinuousOn (φ r) (Icc α β) := fun r y hy => (hφ r y hy).continuousWithinAt
  -- the coefficient `a(t) = G_u(t, φ r₀ t)` and the first variation `J`
  set a : ℝ → ℝ := fun t => Gu (cl t) (φ r₀ (cl t)) with ha
  have hac : Continuous a := by
    have h1 : Continuous fun t => φ r₀ (cl t) := (hφc r₀).comp_continuous hcc hclm
    have h2 : Continuous fun t => (cl t, φ r₀ (cl t)) := hcc.prodMk h1
    exact hGuc.comp_continuous h2 (fun t => ⟨hclm t, mem_univ _⟩)
  set J : ℝ → ℝ := fun y => Real.exp (∫ t in α..y, a t) with hJ
  have hJd : ∀ y, HasDerivAt J (a y * J y) y := fun y => by
    have := ((hac.integral_hasStrictDerivAt α y).hasDerivAt).exp
    simpa [hJ, mul_comm] using this
  have hJα : J α = 1 := by simp [hJ]
  set M : ℝ := Real.exp (K * (β - α)) with hM
  have hMpos : 0 < M := Real.exp_pos _
  have hM1 : 1 ≤ M := Real.one_le_exp (by nlinarith [hαβ])
  have hJbd : ∀ y ∈ Icc α β, 0 < J y ∧ J y ≤ M := by
    intro y hy
    refine ⟨Real.exp_pos _, Real.exp_le_exp.2 ?_⟩
    have h1 : ‖∫ t in α..y, a t‖ ≤ K * |y - α| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        rw [Set.uIoc_of_le hy.1] at ht
        have htI : t ∈ Icc α β := ⟨ht.1.le, ht.2.trans hy.2⟩
        simp only [ha, clampI_of_mem htI, hcl, Real.norm_eq_abs]
        exact hGuK t htI _)
    rw [abs_of_nonneg (sub_nonneg.2 hy.1), Real.norm_eq_abs] at h1
    have := (le_abs_self _).trans h1
    nlinarith [hy.2]
  -- the estimate
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set η : ℝ := c / (M * M * (β - α + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨σ, hσ, hσ'⟩ := taylor_uniform hGu hmod η hηpos
  rw [Metric.eventually_nhds_iff]
  refine ⟨σ / M, by positivity, fun h hh => ?_⟩
  have hh' : |h| < σ / M := by simpa [Real.dist_eq] using hh
  have hMh : M * |h| ≤ σ := by
    have := (lt_div_iff₀ hMpos).1 hh'
    nlinarith
  -- Grönwall for the approximate trajectory `g = φ r₀ + J h` on `[α, x]`
  have hxI := hx
  have hv : ∀ t ∈ Ico α x, LipschitzOnWith ⟨K, hK⟩ (G t) univ := fun t ht =>
    LipschitzOnWith.of_dist_le_mul (fun u _ v _ => by
      rw [Real.dist_eq, Real.dist_eq]; exact hlip t ⟨ht.1, ht.2.le.trans hx.2⟩ u v)
  have key := dist_le_of_approx_trajectories_ODE_of_mem (K := ⟨K, hK⟩) (s := fun _ => (univ : Set ℝ))
    (v := G) (f := φ (r₀ + h)) (g := fun t => φ r₀ t + J t * h) (a := α) (b := x)
    (f' := fun t => G t (φ (r₀ + h) t))
    (g' := fun t => G t (φ r₀ t) + a t * J t * h) (εf := 0) (εg := η * (M * |h|)) (δ := 0)
    hv
    (fun y hy => ((hφ (r₀ + h) y ⟨hy.1, hy.2.trans hx.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hx.2))
    (fun t ht => (hφ _ t ⟨ht.1, ht.2.le.trans hx.2⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (fun y hy => ⟨hy.1.trans' ht.1 |>.trans' le_rfl, by linarith [hy.2, hx.2]⟩)))
    (fun t ht => by simp)
    (fun _ _ => trivial)
    (fun y hy => by
      have h1 := ((hφ r₀ y ⟨hy.1, hy.2.trans hx.2⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl hx.2)
      have h2 : ContinuousWithinAt (fun t => J t * h) (Icc α x) y :=
        (hJd y).continuousAt.continuousWithinAt.mul continuousWithinAt_const
      exact h1.add h2)
    (fun t ht => by
      have h1 := (hφ r₀ t ⟨ht.1, ht.2.le.trans hx.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (fun y hy => ⟨hy.1.trans' ht.1 |>.trans' le_rfl, by linarith [hy.2, hx.2]⟩))
      have h2 := ((hJd t).hasDerivWithinAt (s := Ici t)).mul_const h
      exact h1.add h2)
    (fun t ht => by
      have htI : t ∈ Icc α β := ⟨ht.1, ht.2.le.trans hx.2⟩
      have hJt := hJbd t htI
      have hat : a t = Gu t (φ r₀ t) := by simp only [ha, hcl, clampI_of_mem htI]
      have hsb : |J t * h| ≤ σ := by
        rw [abs_mul, abs_of_pos hJt.1]
        exact le_trans (mul_le_mul_of_nonneg_right hJt.2 (abs_nonneg _)) hMh
      have := hσ' t htI (φ r₀ t) (J t * h) hsb
      rw [dist_eq_norm, Real.norm_eq_abs, hat]
      have e : G t (φ r₀ t) + Gu t (φ r₀ t) * J t * h - G t (φ r₀ t + J t * h)
          = -(G t (φ r₀ t + J t * h) - G t (φ r₀ t) - Gu t (φ r₀ t) * (J t * h)) := by ring
      rw [show G t (φ r₀ t) + Gu t (φ r₀ t) * J t * h - G t (φ r₀ t + J t * h) = _ from e, abs_neg]
      calc _ ≤ η * |J t * h| := this
        _ ≤ η * (M * |h|) := by
          apply mul_le_mul_of_nonneg_left _ hηpos.le
          rw [abs_mul, abs_of_pos hJt.1]
          exact mul_le_mul_of_nonneg_right hJt.2 (abs_nonneg _))
    (fun _ _ => trivial)
    (by
      rw [Real.dist_eq, hφ0, hφ0, hJα]; simp)
  have hx' := key x ⟨hx.1, le_rfl⟩
  rw [dist_eq_norm, Real.norm_eq_abs] at hx'
  have hgb : gronwallBound 0 K (0 + η * (M * |h|)) (x - α) ≤
      η * (M * |h|) * (x - α) * Real.exp (K * (x - α)) := by
    have := gronwallBound_zero_le (K := K) (ε := 0 + η * (M * |h|)) (x := x - α) hK
      (by positivity) (sub_nonneg.2 hx.1)
    simpa using this
  have hexp : Real.exp (K * (x - α)) ≤ M := Real.exp_le_exp.2 (by nlinarith [hx.2, hK])
  have hxa : x - α ≤ β - α := by linarith [hx.2]
  -- assemble: |φ (r₀+h) x - φ r₀ x - J x * h| ≤ c * |h|
  have hmain : |φ (r₀ + h) x - (φ r₀ x + J x * h)| ≤ c * |h| := by
    refine hx'.trans (le_trans hgb ?_)
    have hnn : 0 ≤ η * (M * |h|) := by positivity
    calc η * (M * |h|) * (x - α) * Real.exp (K * (x - α))
        ≤ η * (M * |h|) * (β - α) * M := by
          apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hxa hnn
      _ = (η * (M * M * (β - α))) * |h| := by ring
      _ ≤ c * |h| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [hη]
          have hpos : 0 < M * M * (β - α + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          nlinarith [mul_pos hMpos hMpos]
  rw [Real.norm_eq_abs]
  have hJx : J x = Real.exp (∫ t in α..x, a t) := rfl
  have e : φ (r₀ + h) x - φ r₀ x - h • Real.exp (∫ t in α..x, a t) =
      φ (r₀ + h) x - (φ r₀ x + J x * h) := by rw [hJx]; simp [smul_eq_mul]; ring
  rw [e]
  simpa [Real.norm_eq_abs] using hmain

private lemma abs_sub_le_of_mem_uIcc {a h s : ℝ} (hs : s ∈ uIcc a (a + h)) : |s - a| ≤ |h| := by
  rcases le_total h 0 with h0 | h0
  · rw [uIcc_of_ge (by linarith)] at hs
    rw [abs_of_nonpos h0, abs_le]; constructor <;> linarith [hs.1, hs.2]
  · rw [uIcc_of_le (by linarith)] at hs
    rw [abs_of_nonneg h0, abs_le]; constructor <;> linarith [hs.1, hs.2]

private lemma seg_bound {ω d : ℝ → ℝ} {a h C : ℝ}
    (hd : ∀ s ∈ uIcc a (a + h), HasDerivAt ω (d s) s) (hb : ∀ s ∈ uIcc a (a + h), |d s| ≤ C) :
    |ω (a + h) - ω a| ≤ C * |h| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ω) (f' := d) (C := C)
    (s := uIcc a (a + h)) (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) (convex_uIcc _ _)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

private lemma norm_prod_le {s t u v : ℝ} (hs : |s| ≤ |u|) (ht : |t| ≤ |v|) :
    ‖((s, t) : ℝ × ℝ)‖ ≤ ‖((u, v) : ℝ × ℝ)‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le_max hs ht

/-- **Continuous partial derivatives give a Fréchet derivative.** If `W` has partial derivatives `A` (in the first
variable) and `B` (in the second) at every point of an open set `U`, both continuous, then `W` is Fréchet
differentiable on `U` with derivative `A • fst + B • snd`. -/
theorem hasFDerivAt_of_partials {W A B : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (hr : ∀ q ∈ U, HasDerivAt (fun s => W (s, q.2)) (A q) q.1)
    (hx : ∀ q ∈ U, HasDerivAt (fun t => W (q.1, t)) (B q) q.2)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    HasFDerivAt W ((A q) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hAq : ContinuousAt A q := hA.continuousAt (hU.mem_nhds hq)
  have hBq : ContinuousAt B q := hB.continuousAt (hU.mem_nhds hq)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ p in 𝓝 q, p ∈ U ∧ |A p - A q| < c / 2 ∧ |B p - B q| < c / 2 := by
    have h1 := hAq.eventually (Metric.ball_mem_nhds (A q) (show 0 < c / 2 by positivity))
    have h2 := hBq.eventually (Metric.ball_mem_nhds (B q) (show 0 < c / 2 by positivity))
    filter_upwards [hU.mem_nhds hq, h1, h2] with p hpU hp1 hp2
    exact ⟨hpU, by simpa [Real.dist_eq] using hp1, by simpa [Real.dist_eq] using hp2⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  have hz : ∀ᶠ h : ℝ × ℝ in 𝓝 0, ‖h‖ < δ := by
    have : Metric.ball (0 : ℝ × ℝ) δ ∈ 𝓝 (0 : ℝ × ℝ) := Metric.ball_mem_nhds _ hδ
    filter_upwards [this] with h hh using by simpa using hh
  filter_upwards [hz] with h hh
  obtain ⟨h1, h2⟩ := h
  have hn1 : |h1| ≤ ‖((h1, h2) : ℝ × ℝ)‖ := by
    simp only [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hn2 : |h2| ≤ ‖((h1, h2) : ℝ × ℝ)‖ := by
    simp only [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hnear : ∀ p : ℝ × ℝ, ‖p - q‖ < δ → p ∈ U ∧ |A p - A q| < c / 2 ∧ |B p - B q| < c / 2 :=
    fun p hp => hδ' (by rw [dist_eq_norm]; exact hp)
  -- first segment `s ↦ W (s, x + h₂) - A q * s` on `[r, r + h₁]`
  have seg1 : |W (q.1 + h1, q.2 + h2) - W (q.1, q.2 + h2) - A q * h1| ≤ c / 2 * |h1| := by
    have hmem : ∀ s ∈ uIcc q.1 (q.1 + h1), ((s, q.2 + h2) : ℝ × ℝ) ∈ U ∧
        |A (s, q.2 + h2) - A q| < c / 2 := by
      intro s hs
      have hnorm : ‖((s, q.2 + h2) : ℝ × ℝ) - q‖ < δ := by
        refine lt_of_le_of_lt ?_ hh
        have : ((s, q.2 + h2) : ℝ × ℝ) - q = (s - q.1, h2) := by ext <;> simp
        rw [this]
        exact norm_prod_le (abs_sub_le_of_mem_uIcc hs) le_rfl
      exact ⟨(hnear _ hnorm).1, (hnear _ hnorm).2.1⟩
    have key := seg_bound (ω := fun s => W (s, q.2 + h2) - A q * s)
      (d := fun s => A (s, q.2 + h2) - A q) (a := q.1) (h := h1) (C := c / 2)
      (fun s hs => by
        have hd := hr (s, q.2 + h2) (hmem s hs).1
        exact (hd.sub ((hasDerivAt_id s).const_mul (A q))).congr_deriv (by ring))
      (fun s hs => (hmem s hs).2.le)
    have e : W (q.1 + h1, q.2 + h2) - A q * (q.1 + h1) - (W (q.1, q.2 + h2) - A q * q.1)
        = W (q.1 + h1, q.2 + h2) - W (q.1, q.2 + h2) - A q * h1 := by ring
    simpa [e] using key
  -- second segment `t ↦ W (r, t) - B q * t` on `[x, x + h₂]`
  have seg2 : |W (q.1, q.2 + h2) - W (q.1, q.2) - B q * h2| ≤ c / 2 * |h2| := by
    have hmem : ∀ t ∈ uIcc q.2 (q.2 + h2), ((q.1, t) : ℝ × ℝ) ∈ U ∧
        |B (q.1, t) - B q| < c / 2 := by
      intro t ht
      have hnorm : ‖((q.1, t) : ℝ × ℝ) - q‖ < δ := by
        refine lt_of_le_of_lt ?_ hh
        have : ((q.1, t) : ℝ × ℝ) - q = (0, t - q.2) := by ext <;> simp
        rw [this]
        exact norm_prod_le (by simp) (abs_sub_le_of_mem_uIcc ht)
      exact ⟨(hnear _ hnorm).1, (hnear _ hnorm).2.2⟩
    have key := seg_bound (ω := fun t => W (q.1, t) - B q * t)
      (d := fun t => B (q.1, t) - B q) (a := q.2) (h := h2) (C := c / 2)
      (fun t ht => by
        have hd := hx (q.1, t) (hmem t ht).1
        exact (hd.sub ((hasDerivAt_id t).const_mul (B q))).congr_deriv (by ring))
      (fun t ht => (hmem t ht).2.le)
    have e : W (q.1, q.2 + h2) - B q * (q.2 + h2) - (W (q.1, q.2) - B q * q.2)
        = W (q.1, q.2 + h2) - W (q.1, q.2) - B q * h2 := by ring
    simpa [e] using key
  -- combine
  have hfin : ‖W (q + (h1, h2)) - W q - ((A q • ContinuousLinearMap.fst ℝ ℝ ℝ
      + B q • ContinuousLinearMap.snd ℝ ℝ ℝ) (h1, h2))‖ ≤ c * ‖((h1, h2) : ℝ × ℝ)‖ := by
    have e : W (q + (h1, h2)) - W q - ((A q • ContinuousLinearMap.fst ℝ ℝ ℝ
        + B q • ContinuousLinearMap.snd ℝ ℝ ℝ) (h1, h2)) =
        (W (q.1 + h1, q.2 + h2) - W (q.1, q.2 + h2) - A q * h1)
        + (W (q.1, q.2 + h2) - W (q.1, q.2) - B q * h2) := by
      have hq' : q + (h1, h2) = (q.1 + h1, q.2 + h2) := by ext <;> simp
      rw [hq']
      simp
      ring
    rw [e, Real.norm_eq_abs]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ c / 2 * |h1| + c / 2 * |h2| := add_le_add seg1 seg2
      _ ≤ c / 2 * ‖((h1, h2) : ℝ × ℝ)‖ + c / 2 * ‖((h1, h2) : ℝ × ℝ)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hn1 (by positivity))
            (mul_le_mul_of_nonneg_left hn2 (by positivity))
      _ = c * ‖((h1, h2) : ℝ × ℝ)‖ := by ring
  simpa using hfin

/-- Continuous partial derivatives give a `C¹` function. -/
theorem contDiffOn_one_of_partials {W A B : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (hr : ∀ q ∈ U, HasDerivAt (fun s => W (s, q.2)) (A q) q.1)
    (hx : ∀ q ∈ U, HasDerivAt (fun t => W (q.1, t)) (B q) q.2) : ContDiffOn ℝ 1 W U := by
  intro q hq
  have hcont : ContinuousOn (fun p => (A p) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (B p) • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hA.smul continuousOn_const).add (hB.smul continuousOn_const)
  exact (contDiffAt_one_iff.2 ⟨fun p => (A p) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (B p) • ContinuousLinearMap.snd ℝ ℝ ℝ, U, hU.mem_nhds hq, hcont,
      fun p hp => hasFDerivAt_of_partials hU hA hB hr hx hp⟩).contDiffWithinAt

private lemma abs_clampI_sub_le {α β : ℝ} (h : α ≤ β) (t t' : ℝ) :
    |clampI α β t - clampI α β t'| ≤ |t - t'| := by
  have e : ∀ t, clampI α β t = max α (min β t) := fun t => by unfold clampI; rw [min_comm]
  have := (LipschitzWith.projIcc h).dist_le_mul t t'
  simpa [e, Set.projIcc, Real.dist_eq, Subtype.dist_eq] using this

/-- **Stage 3: `C¹` dependence for a globally Lipschitz field.** For `G` bounded by `L`, `K`-Lipschitz in `u`, with
`G_u` bounded by `K`, uniformly continuous in `u` and jointly continuous, there is a family `Y(r, x)` of solutions
with `Y(r, α) = r` that is jointly `C¹` on `ℝ × (α, β)`, with `∂ₓY = G(x, Y)` and
`∂ᵣY = exp ∫_α^x G_u(t, Y(r, t)) dt`. -/
theorem flow_C1 {G Gu : ℝ → ℝ → ℝ} {α β K L : ℝ} (hαβ : α < β) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc α β, ∀ u v, |G x u - G x v| ≤ K * |u - v|)
    (hbd : ∀ x ∈ Icc α β, ∀ u, |G x u| ≤ L)
    (hGc : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc α β ×ˢ univ))
    (hGu : ∀ x ∈ Icc α β, ∀ u, HasDerivAt (G x) (Gu x u) u)
    (hGuK : ∀ x ∈ Icc α β, ∀ u, |Gu x u| ≤ K)
    (hmod : ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc α β, ∀ u s, |s| ≤ σ → |Gu x (u + s) - Gu x u| ≤ η)
    (hGuc : ContinuousOn (fun p : ℝ × ℝ => Gu p.1 p.2) (Icc α β ×ˢ univ)) :
    ∃ Y : ℝ × ℝ → ℝ, (∀ r, Y (r, α) = r) ∧
      (∀ r, ∀ x ∈ Icc α β, HasDerivWithinAt (fun t => Y (r, t)) (G x (Y (r, x))) (Icc α β) x) ∧
      ContDiffOn ℝ 1 Y (univ ×ˢ Ioo α β) ∧
      (∀ q ∈ (univ ×ˢ Ioo α β : Set (ℝ × ℝ)), fderiv ℝ Y q (0, 1) = G q.2 (Y q)) ∧
      (∀ q ∈ (univ ×ˢ Ioo α β : Set (ℝ × ℝ)), fderiv ℝ Y q (1, 0) =
        Real.exp (∫ t in α..q.2, Gu (clampI α β t) (Y (q.1, clampI α β t)))) := by
  have hcontx : ∀ u, ContinuousOn (fun x => G x u) (Icc α β) := fun u =>
    hGc.comp (by fun_prop : Continuous fun x : ℝ => (x, u)).continuousOn
      (fun x hx => ⟨hx, mem_univ _⟩)
  have hex := fun r => exists_solution hαβ.le hK hL hlip hbd hcontx r
  choose φ hφ using hex
  have hφ0 : ∀ r, φ r α = r := fun r => (hφ r).1
  have hφd : ∀ r, ∀ x ∈ Icc α β, HasDerivWithinAt (φ r) (G x (φ r x)) (Icc α β) x := fun r => (hφ r).2
  set M : ℝ := Real.exp (K * (β - α)) with hM
  have hMpos : 0 < M := Real.exp_pos _
  have lipr : ∀ r r', ∀ x ∈ Icc α β, |φ r x - φ r' x| ≤ M * |r - r'| := by
    intro r r' x hx
    have := lipschitz_dependence hK hlip (hφd r) (hφd r') x hx
    rw [hφ0, hφ0] at this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hx.2, hK])) (abs_nonneg _)
  have lipx : ∀ r, ∀ x ∈ Icc α β, ∀ x' ∈ Icc α β, |φ r x - φ r x'| ≤ L * |x - x'| := by
    intro r x hx x' hx'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ r)
      (f' := fun y => G y (φ r y)) (C := L) (s := Icc α β) (hφd r)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hbd y hy _) (convex_Icc α β) hx' hx
    simpa [Real.norm_eq_abs] using this
  set cl := clampI α β with hcl
  have hclm : ∀ t, cl t ∈ Icc α β := clampI_mem hαβ.le
  have hcc : Continuous cl := continuous_clampI α β
  -- joint continuity of `(r, t) ↦ φ r (cl t)`
  have hYcl : Continuous fun p : ℝ × ℝ => φ p.1 (cl p.2) := by
    have hLip : LipschitzWith ⟨M + L, by positivity⟩ (fun p : ℝ × ℝ => φ p.1 (cl p.2)) := by
      apply LipschitzWith.of_dist_le_mul
      intro p p'
      simp only [Real.dist_eq, Prod.dist_eq]
      have h1 := lipr p.1 p'.1 (cl p.2) (hclm _)
      have h2 := lipx p'.1 _ (hclm p.2) _ (hclm p'.2)
      have h3 := abs_clampI_sub_le hαβ.le p.2 p'.2
      have hm1 : |p.1 - p'.1| ≤ max |p.1 - p'.1| |p.2 - p'.2| := le_max_left _ _
      have hm2 : |p.2 - p'.2| ≤ max |p.1 - p'.1| |p.2 - p'.2| := le_max_right _ _
      calc |φ p.1 (cl p.2) - φ p'.1 (cl p'.2)|
          = |(φ p.1 (cl p.2) - φ p'.1 (cl p.2)) + (φ p'.1 (cl p.2) - φ p'.1 (cl p'.2))| := by ring_nf
        _ ≤ |φ p.1 (cl p.2) - φ p'.1 (cl p.2)| + |φ p'.1 (cl p.2) - φ p'.1 (cl p'.2)| := abs_add_le _ _
        _ ≤ M * |p.1 - p'.1| + L * |cl p.2 - cl p'.2| := add_le_add h1 h2
        _ ≤ M * |p.1 - p'.1| + L * |p.2 - p'.2| := by gcongr
        _ ≤ (M + L) * max |p.1 - p'.1| |p.2 - p'.2| := by nlinarith
    exact hLip.continuous
  -- the partial derivatives
  set A : ℝ × ℝ → ℝ := fun p => Real.exp (∫ t in α..p.2, Gu (cl t) (φ p.1 (cl t))) with hA
  set B : ℝ × ℝ → ℝ := fun p => G p.2 (φ p.1 p.2) with hB
  have hψc : Continuous fun p : ℝ × ℝ => Gu (cl p.2) (φ p.1 (cl p.2)) :=
    hGuc.comp_continuous (hcc.comp continuous_snd |>.prodMk hYcl) (fun p => ⟨hclm _, mem_univ _⟩)
  have hAc : Continuous A := by
    have := intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (r : ℝ) (t : ℝ) => Gu (cl t) (φ r (cl t))) (a₀ := α) (μ := MeasureTheory.volume) hψc
    exact this.rexp
  have hYc : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (univ ×ˢ Icc α β) := by
    apply hYcl.continuousOn.congr
    intro p hp
    simp only [hcl, clampI_of_mem hp.2]
  have hBc : ContinuousOn B (univ ×ˢ Ioo α β) := by
    have hm : ContinuousOn (fun p : ℝ × ℝ => (p.2, φ p.1 p.2)) (univ ×ˢ Ioo α β) :=
      continuous_snd.continuousOn.prodMk (hYc.mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    exact hGc.comp hm (fun p hp => ⟨Ioo_subset_Icc_self hp.2, mem_univ _⟩)
  have hU : IsOpen (univ ×ˢ Ioo α β : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hr : ∀ q ∈ (univ ×ˢ Ioo α β : Set (ℝ × ℝ)), HasDerivAt (fun s => φ s q.2) (A q) q.1 := by
    intro q hq
    exact hasDerivAt_dependence hαβ.le hK hlip hGu hGuK hmod hGuc hφ0 hφd q.1 (Ioo_subset_Icc_self hq.2)
  have hx : ∀ q ∈ (univ ×ˢ Ioo α β : Set (ℝ × ℝ)), HasDerivAt (fun t => φ q.1 t) (B q) q.2 := by
    intro q hq
    exact (hφd q.1 q.2 (Ioo_subset_Icc_self hq.2)).hasDerivAt (Icc_mem_nhds hq.2.1 hq.2.2)
  refine ⟨fun p => φ p.1 p.2, fun r => hφ0 r, fun r x hx => hφd r x hx,
    contDiffOn_one_of_partials (W := fun p : ℝ × ℝ => φ p.1 p.2) hU hAc.continuousOn hBc hr hx, ?_, ?_⟩
  · intro q hq
    have hf := hasFDerivAt_of_partials (W := fun p : ℝ × ℝ => φ p.1 p.2) hU hAc.continuousOn hBc hr hx hq
    rw [hf.fderiv]; simp [hB]
  · intro q hq
    have hf := hasFDerivAt_of_partials (W := fun p : ℝ × ℝ => φ p.1 p.2) hU hAc.continuousOn hBc hr hx hq
    rw [hf.fderiv]; simp [hA]

end Lie5
