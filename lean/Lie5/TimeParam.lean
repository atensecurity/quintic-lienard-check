import Lie5.Continuation
import Lie5.Basic

/-!
# From the continued graph solution back to a Liénard trajectory

`Continuation.lean` produces a positive-gap solution `k(x)` of the graph equation on `[χ, b]`. Here it is turned
into an actual solution of the Liénard system in time:

1. `time_param_exists`: solve `dx/dτ = k(x)` (backward time) from `x(0) = χ`; since `k ≥ β > 0` the solution
   reaches `x = b` at some `T ≤ (b − χ)/β`. (Picard–Lindelöf for the clamped, bounded, Lipschitz field.)
2. `lienard_trajectory_exists`: with `y = k(x) + F(x)`, `(x, y)` solves the backward system
   `x_τ = y − F(x)`, `y_τ = ε (λ − x)`; reversing time gives a solution of `ẋ = F(x) − y`, `ẏ = ε (x − λ)`
   on `[0, T]` with gap `y − F(x) ≥ c ε`, running from `x = b` down to `x = χ`.
3. `lienard_trajectory_exists_field`: the same for the project's quintic `field`.

Fully proved (no `sorry`).
-/

open Set Filter Topology NNReal

namespace Lie5

/-- Solve `dx/dτ = k(x)` for a function `k ≥ β > 0` that is Lipschitz (via a derivative bound) on `[χ, b]`:
the solution runs from `χ` to `b` in time `T ≤ (b − χ)/β`, staying in `[χ, b]`. -/
theorem time_param_exists {k kd : ℝ → ℝ} {β C χ b : ℝ} (hβ : 0 < β) (hχb : χ ≤ b)
    (hge : ∀ x ∈ Icc χ b, β ≤ k x)
    (hder : ∀ x ∈ Icc χ b, HasDerivWithinAt k (kd x) (Icc χ b) x)
    (hbd : ∀ x ∈ Icc χ b, |kd x| ≤ C) :
    ∃ (T : ℝ) (x : ℝ → ℝ), 0 ≤ T ∧ T ≤ (b - χ) / β ∧ x 0 = χ ∧ x T = b ∧
      ∀ τ ∈ Icc 0 T, x τ ∈ Icc χ b ∧ HasDerivWithinAt x (k (x τ)) (Icc 0 T) τ := by
  have hχI : χ ∈ Icc χ b := ⟨le_rfl, hχb⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbd χ hχI)
  -- Lipschitz bound for `k` on `[χ, b]`
  have hklip : ∀ x ∈ Icc χ b, ∀ x' ∈ Icc χ b, |k x - k x'| ≤ C * |x - x'| := by
    intro x hx x' hx'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := k) (f' := kd) hder
      (fun y hy => by rw [Real.norm_eq_abs]; exact hbd y hy) (convex_Icc χ b) hx' hx
    simpa [Real.norm_eq_abs] using this
  -- clamp to `[χ, b]`
  set cl : ℝ → ℝ := fun x => (Set.projIcc χ b hχb x : ℝ) with hcl
  have hclmem : ∀ x, cl x ∈ Icc χ b := fun x => (Set.projIcc χ b hχb x).2
  have hclid : ∀ x ∈ Icc χ b, cl x = x := fun x hx => by simp [hcl, Set.projIcc_of_mem _ hx]
  have hcllip : ∀ x x', |cl x - cl x'| ≤ |x - x'| := by
    intro x x'
    have := (LipschitzWith.projIcc hχb).dist_le_mul x x'
    simpa [hcl, Real.dist_eq, Subtype.dist_eq] using this
  set kt : ℝ → ℝ := fun x => k (cl x) with hkt
  have hktge : ∀ x, β ≤ kt x := fun x => hge _ (hclmem x)
  have hktlip : ∀ x x', |kt x - kt x'| ≤ C * |x - x'| := by
    intro x x'
    calc |kt x - kt x'| ≤ C * |cl x - cl x'| := hklip _ (hclmem x) _ (hclmem x')
      _ ≤ C * |x - x'| := mul_le_mul_of_nonneg_left (hcllip x x') hC0
  have hLb : ∀ x, |kt x| ≤ |k χ| + C * (b - χ) := by
    intro x
    have h1 := hklip _ (hclmem x) χ hχI
    have h2 : |cl x - χ| ≤ b - χ := by
      rw [abs_of_nonneg (sub_nonneg.2 (hclmem x).1)]; linarith [(hclmem x).2]
    calc |kt x| = |k χ + (k (cl x) - k χ)| := by simp [hkt]
      _ ≤ |k χ| + |k (cl x) - k χ| := abs_add_le _ _
      _ ≤ |k χ| + C * (b - χ) := by
          have := mul_le_mul_of_nonneg_left h2 hC0
          linarith
  -- Picard–Lindelöf on `[0, T₀]`
  set T₀ : ℝ := (b - χ) / β with hT₀
  have hT₀nn : 0 ≤ T₀ := div_nonneg (sub_nonneg.2 hχb) hβ.le
  have hL0 : 0 ≤ |k χ| + C * (b - χ) := by positivity
  let L : ℝ≥0 := ⟨|k χ| + C * (b - χ), hL0⟩
  let K : ℝ≥0 := ⟨C, hC0⟩
  let B : ℝ≥0 := ⟨T₀, hT₀nn⟩
  let t₀ : Icc (0 : ℝ) T₀ := ⟨0, le_rfl, hT₀nn⟩
  have hPL : IsPicardLindelof (fun (_ : ℝ) (x : ℝ) => kt x) t₀ χ (L * B) 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ x' _
      rw [Real.dist_eq, Real.dist_eq]
      exact hktlip x x'
    · intro x _; exact continuousOn_const
    · intro t ht x _
      rw [Real.norm_eq_abs]; exact hLb x
    · have hmax : max (T₀ - (t₀ : ℝ)) ((t₀ : ℝ) - 0) = T₀ := by
        show max (T₀ - 0) (0 - 0) = T₀
        rw [sub_zero, sub_self]; exact max_eq_left hT₀nn
      rw [hmax, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      exact le_refl _
  obtain ⟨x, hx0, hxd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx0' : x 0 = χ := hx0
  have hxcont : ContinuousOn x (Icc 0 T₀) := fun τ hτ => (hxd τ hτ).continuousWithinAt
  -- `x` is monotone, and `x τ - β τ` is monotone, so `x τ ≥ χ + β τ`
  have hmono : MonotoneOn x (Icc 0 T₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T₀) hxcont
      (f' := fun τ => kt (x τ)) ?_ (fun τ _ => le_trans hβ.le (hktge _))
    intro τ hτ
    exact (hxd τ (interior_subset hτ)).mono interior_subset
  have hlin : MonotoneOn (fun τ => x τ - β * τ) (Icc 0 T₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T₀)
      (hxcont.sub (continuousOn_const.mul continuousOn_id))
      (f' := fun τ => kt (x τ) - β) ?_ (fun τ _ => sub_nonneg.2 (hktge _))
    intro τ hτ
    have h1 := (hxd τ (interior_subset hτ)).mono interior_subset
    have h2 : HasDerivWithinAt (fun τ : ℝ => β * τ) β (interior (Icc 0 T₀)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul β).hasDerivWithinAt
    exact h1.sub h2
  have hxT₀ : b ≤ x T₀ := by
    have := hlin ⟨le_rfl, hT₀nn⟩ ⟨hT₀nn, le_rfl⟩ hT₀nn
    simp only [hx0', mul_zero, sub_zero] at this
    have e : β * T₀ = b - χ := by rw [hT₀]; field_simp
    linarith
  -- first hitting time of `b`
  have hivt := intermediate_value_Icc hT₀nn hxcont
  obtain ⟨T, hT, hxT⟩ := hivt ⟨by rw [hx0']; exact hχb, hxT₀⟩
  refine ⟨T, x, hT.1, hT.2, hx0', hxT, ?_⟩
  intro τ hτ
  have hτ0 : τ ∈ Icc 0 T₀ := ⟨hτ.1, hτ.2.trans hT.2⟩
  have hxτ : x τ ∈ Icc χ b := by
    refine ⟨?_, ?_⟩
    · have := hmono ⟨le_rfl, hT₀nn⟩ hτ0 hτ.1
      rw [hx0'] at this; exact this
    · have := hmono hτ0 ⟨hT.1, hT.2⟩ hτ.2
      rw [hxT] at this; exact this
  refine ⟨hxτ, ?_⟩
  have := ((hxd τ hτ0).mono (Icc_subset_Icc_right hT.2))
  rw [show kt (x τ) = k (x τ) by simp [hkt, hclid _ hxτ]] at this
  exact this

/-- The graph-equation slope is bounded: `|−F' + ε (λ − x)/k| ≤ M + R/c` once `k ≥ c ε`. -/
theorem graph_slope_bound {Fx lam x M R d ε kx : ℝ} (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hF : |Fx| ≤ M) (hdx : d ≤ lam - x) (hxR : lam - x ≤ R)
    (hk : d / (2 * (M + 1)) * ε ≤ kx) :
    |-Fx + ε * (lam - x) / kx| ≤ M + R / (d / (2 * (M + 1))) := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  set c := d / (2 * (M + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hpos : 0 < lam - x := by linarith
  have hkpos : 0 < kx := lt_of_lt_of_le (by positivity) hk
  have h1 : |ε * (lam - x) / kx| ≤ R / c := by
    rw [abs_of_nonneg (by positivity)]
    calc ε * (lam - x) / kx ≤ ε * (lam - x) / (c * ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk
      _ = (lam - x) / c := by field_simp
      _ ≤ R / c := div_le_div_of_nonneg_right hxR hc.le
  calc |-Fx + ε * (lam - x) / kx| ≤ |-Fx| + |ε * (lam - x) / kx| := abs_add_le _ _
    _ ≤ M + R / c := by rw [abs_neg]; exact add_le_add hF h1

/-- **A genuine Liénard trajectory.** Under the hypotheses of `gap_graph_exists`, there is a solution
`(X, Y)` of `Ẋ = F(X) − Y`, `Ẏ = ε (X − λ)` on `[0, T]`, `T ≤ (b − χ)/(c ε)`, running from `X = b` at `t = 0`
down to `X = χ` at `t = T`, with `Y(T) = k₀ + F(χ)` and gap `Y − F(X) ≥ c ε` throughout. -/
theorem lienard_trajectory_exists {F F' : ℝ → ℝ} {M R d lam ε χ b k₀ : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hM : 0 ≤ M) (hχb : χ ≤ b) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF'c : ContinuousOn F' (Icc χ b))
    (hF' : ∀ x ∈ Icc χ b, |F' x| ≤ M) (hdrift : ∀ x ∈ Icc χ b, d ≤ lam - x)
    (hR : ∀ x ∈ Icc χ b, lam - x ≤ R) (h0 : d / (2 * (M + 1)) * ε ≤ k₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ), 0 ≤ T ∧ T ≤ (b - χ) / (d / (2 * (M + 1)) * ε) ∧
      X 0 = b ∧ X T = χ ∧ Y T = k₀ + F χ ∧
      ∀ t ∈ Icc 0 T, X t ∈ Icc χ b ∧ d / (2 * (M + 1)) * ε ≤ Y t - F (X t) ∧
        HasDerivWithinAt X (F (X t) - Y t) (Icc 0 T) t ∧
        HasDerivWithinAt Y (ε * (X t - lam)) (Icc 0 T) t := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  set c := d / (2 * (M + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hβ : 0 < c * ε := by positivity
  obtain ⟨k, hk0, hge, hder, -⟩ := gap_graph_exists hε hd hM hχb hF'c hF' hdrift hR h0
  have hbd : ∀ x ∈ Icc χ b, |-F' x + ε * (lam - x) / k x| ≤ M + R / c := fun x hx =>
    graph_slope_bound hε hd hM (hF' x hx) (hdrift x hx) (hR x hx) (hge x hx)
  obtain ⟨T, x, hT0, hTle, hx0, hxT, hx⟩ := time_param_exists hβ hχb hge hder hbd
  have hmaps : Set.MapsTo x (Icc 0 T) (Icc χ b) := fun τ hτ => (hx τ hτ).1
  -- `y = k(x) + F(x)` solves the backward system
  have hyd : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun τ => k (x τ) + F (x τ))
      (ε * (lam - x τ)) (Icc 0 T) τ := by
    intro τ hτ
    obtain ⟨hxτ, hxd⟩ := hx τ hτ
    have h1 := (hder (x τ) hxτ).scomp τ hxd hmaps
    have h2 := (hF (x τ)).comp_hasDerivWithinAt τ hxd
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have hkpos : 0 < k (x τ) := lt_of_lt_of_le hβ (hge _ hxτ)
    simp only [smul_eq_mul]
    field_simp
    ring
  -- reverse time
  have hrev : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc 0 T) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have hrmaps : Set.MapsTo (fun t : ℝ => T - t) (Icc 0 T) (Icc 0 T) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨T, fun t => x (T - t), fun t => k (x (T - t)) + F (x (T - t)), hT0, hTle, ?_, ?_, ?_, ?_⟩
  · simpa using hxT
  · simpa using hx0
  · simp [hx0, hk0]
  · intro t ht
    have ht' : T - t ∈ Icc 0 T := hrmaps ht
    obtain ⟨hxτ, hxd⟩ := hx (T - t) ht'
    refine ⟨hxτ, by simpa using hge _ hxτ, ?_, ?_⟩
    · have := hxd.scomp t (hrev t ht) hrmaps
      refine this.congr_deriv ?_
      simp only [smul_eq_mul]; ring
    · have := (hyd (T - t) ht').scomp t (hrev t ht) hrmaps
      refine this.congr_deriv ?_
      simp only [smul_eq_mul]; ring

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
  have hfc : ContinuousOn (f a b') (Icc χ b) := by
    unfold f; fun_prop
  obtain ⟨T, X, Y, hT0, hTle, hX0, hXT, hYT, h⟩ :=
    lienard_trajectory_exists (F := F a b') (F' := f a b') hε hd hM hχb (hasDerivAt_F a b')
      hfc hF' hdrift hR h0
  refine ⟨T, fun t => (X t, Y t), hT0, hTle, hX0, hXT, hYT, ?_⟩
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := h t ht
  exact ⟨h1, h2, h3.prodMk h4⟩

end Lie5
