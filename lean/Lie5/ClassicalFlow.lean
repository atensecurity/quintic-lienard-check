import Lie5.SecondVariation
import Lie5.Cutoff
import Lie5.Continuation

/-!
# The classical height field, globalized

`Gt x u = ε (λ − x) ρ_m(u − F x)` agrees with the classical field `ε (λ − x)/(u − F x)` wherever the gap `u − F x ≥ m`,
and satisfies every global hypothesis of `FlowDependence.lean` (bounded, Lipschitz in `u` with Lipschitz derivative).
This file proves those hypotheses; `left_upper_variation` (in the next section) uses them to obtain `T'` and `T''`
for the classical height map with no regularity assumption on the flow.

Fully proved (no `sorry`).
-/

open Set Filter Topology

namespace Lie5

/-- The globalized height field. -/
noncomputable def Gt (ε lam m : ℝ) (F : ℝ → ℝ) (x u : ℝ) : ℝ := ε * (lam - x) * rho m (u - F x)

/-- Its `u`-derivative. -/
noncomputable def Gut (ε lam m : ℝ) (F : ℝ → ℝ) (x u : ℝ) : ℝ := ε * (lam - x) * rho' m (u - F x)

section hyps

variable {ε lam m R χ b : ℝ} {F : ℝ → ℝ}

lemma Gt_lip (hε : 0 < ε) (hm : 0 < m) (_hR : 0 ≤ R) (hx : ∀ x ∈ Icc χ b, 0 ≤ lam - x ∧ lam - x ≤ R) :
    ∀ x ∈ Icc χ b, ∀ u v, |Gt ε lam m F x u - Gt ε lam m F x v| ≤ (ε * R / m ^ 2) * |u - v| := by
  intro x hxI u v
  obtain ⟨h0, h1⟩ := hx x hxI
  unfold Gt
  have := rho_lipschitz hm (u - F x) (v - F x)
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hε.le h0)]
  calc ε * (lam - x) * |rho m (u - F x) - rho m (v - F x)|
      ≤ ε * (lam - x) * ((1 / m ^ 2) * |u - v|) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε.le h0)
        simpa using this
    _ ≤ ε * R * ((1 / m ^ 2) * |u - v|) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hε.le) (by positivity)
    _ = (ε * R / m ^ 2) * |u - v| := by ring

lemma Gt_bd (hε : 0 < ε) (hm : 0 < m) (hR : 0 ≤ R) (hx : ∀ x ∈ Icc χ b, 0 ≤ lam - x ∧ lam - x ≤ R) :
    ∀ x ∈ Icc χ b, ∀ u, |Gt ε lam m F x u| ≤ ε * R * (5 / (4 * m)) := by
  intro x hxI u
  obtain ⟨h0, h1⟩ := hx x hxI
  unfold Gt
  rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le h0)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hε.le) (rho_le hm _) (abs_nonneg _) (by positivity)

lemma Gt_hasDeriv (m : ℝ) (hm : 0 < m) (ε lam : ℝ) (F : ℝ → ℝ) (x u : ℝ) :
    HasDerivAt (Gt ε lam m F x) (Gut ε lam m F x u) u := by
  have h := ((hasDerivAt_rho hm (u - F x)).comp u ((hasDerivAt_id u).sub_const (F x))).const_mul
    (ε * (lam - x))
  refine h.congr_deriv ?_
  simp [Gut]

lemma Gut_bd (hε : 0 < ε) (hm : 0 < m) (hR : 0 ≤ R) (hx : ∀ x ∈ Icc χ b, 0 ≤ lam - x ∧ lam - x ≤ R) :
    ∀ x ∈ Icc χ b, ∀ u, |Gut ε lam m F x u| ≤ ε * R / m ^ 2 := by
  intro x hxI u
  obtain ⟨h0, h1⟩ := hx x hxI
  unfold Gut
  rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le h0)]
  calc ε * (lam - x) * |rho' m (u - F x)| ≤ ε * R * (1 / m ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hε.le) (abs_rho'_le hm _) (abs_nonneg _) (by positivity)
    _ = ε * R / m ^ 2 := by ring

lemma Gut_mod (hε : 0 < ε) (hm : 0 < m) (hR : 0 < R)
    (hx : ∀ x ∈ Icc χ b, 0 ≤ lam - x ∧ lam - x ≤ R) :
    ∀ η > 0, ∃ σ > 0, ∀ x ∈ Icc χ b, ∀ u s, |s| ≤ σ →
      |Gut ε lam m F x (u + s) - Gut ε lam m F x u| ≤ η := by
  intro η hη
  have hC : 0 < ε * R * (2 / m ^ 3) := by positivity
  refine ⟨η / (ε * R * (2 / m ^ 3)), by positivity, fun x hxI u s hs => ?_⟩
  obtain ⟨h0, h1⟩ := hx x hxI
  unfold Gut
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hε.le h0)]
  have := rho'_lipschitz hm (u + s - F x) (u - F x)
  rw [show u + s - F x - (u - F x) = s by ring] at this
  calc ε * (lam - x) * |rho' m (u + s - F x) - rho' m (u - F x)|
      ≤ ε * (lam - x) * ((2 / m ^ 3) * |s|) := mul_le_mul_of_nonneg_left this (mul_nonneg hε.le h0)
    _ ≤ ε * R * ((2 / m ^ 3) * |s|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hε.le) (by positivity)
    _ = ε * R * (2 / m ^ 3) * |s| := by ring
    _ ≤ ε * R * (2 / m ^ 3) * (η / (ε * R * (2 / m ^ 3))) :=
        mul_le_mul_of_nonneg_left hs hC.le
    _ = η := by field_simp

lemma Gt_cont (hF : Continuous F) (ε lam m : ℝ) (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ => Gt ε lam m F p.1 p.2) := by
  have hrho : Continuous (rho m) := continuous_iff_continuousAt.2 fun w => (hasDerivAt_rho hm w).continuousAt
  unfold Gt
  exact (continuous_const.mul (continuous_const.sub continuous_fst)).mul
    (hrho.comp (continuous_snd.sub (hF.comp continuous_fst)))

lemma Gut_cont (hF : Continuous F) (ε lam m : ℝ) (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ => Gut ε lam m F p.1 p.2) := by
  have hrho' : Continuous (rho' m) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have : LipschitzWith ⟨2 / m ^ 3, by positivity⟩ (rho' m) :=
      LipschitzWith.of_dist_le_mul fun w w' => by
        rw [Real.dist_eq, Real.dist_eq]; exact rho'_lipschitz hm w w'
    exact this.continuous.continuousAt
  unfold Gut
  exact (continuous_const.mul (continuous_const.sub continuous_fst)).mul
    (hrho'.comp (continuous_snd.sub (hF.comp continuous_fst)))

end hyps

/-- **The variational step for the classical height map, with no regularity assumption.** Under the hypotheses of
`gap_graph_exists` (with `F` differentiable), there is a family `φ r` of solutions with `φ r χ = r` such that, for `r`
near `s = k₀ + F χ`, `φ r` solves the *classical* equation `u' = ε(λ − x)/(u − F x)` on `[χ, b]` with gap
`> m = c ε / 2`, and the height map `T(r) = φ r b` has `T' = exp ∫ G_u ∈ (0, 1]` and
`T'' = T' · ∫ G_uu J` with `T''/T' ≥ 0`. -/
theorem left_upper_variation {F F' : ℝ → ℝ} {M R d lam ε χ b k₀ : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hM : 0 ≤ M) (hχb : χ ≤ b) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF'c : ContinuousOn F' (Icc χ b)) (hF' : ∀ x ∈ Icc χ b, |F' x| ≤ M)
    (hdrift : ∀ x ∈ Icc χ b, d ≤ lam - x) (hR : ∀ x ∈ Icc χ b, lam - x ≤ R)
    (h0 : d / (2 * (M + 1)) * ε ≤ k₀) :
    ∃ (φ : ℝ → ℝ → ℝ) (T' T'' : ℝ), (∀ r, φ r χ = r) ∧
      (∃ δ > 0, ∀ r, |r - (k₀ + F χ)| < δ → ∀ x ∈ Icc χ b,
        d / (2 * (M + 1)) * ε / 2 < φ r x - F x ∧
        HasDerivWithinAt (φ r) (ε * (lam - x) / (φ r x - F x)) (Icc χ b) x) ∧
      HasDerivAt (fun r => φ r b) T' (k₀ + F χ) ∧
      HasDerivAt (fun r => firstVar (Gut ε lam (d / (2 * (M + 1)) * ε / 2) F) φ χ b r b) T''
        (k₀ + F χ) ∧ 0 < T' ∧ T' ≤ 1 ∧ 0 ≤ T'' / T' := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  set c := d / (2 * (M + 1)) with hcdef
  have hc : 0 < c := by positivity
  set m := c * ε / 2 with hmdef
  have hm : 0 < m := by positivity
  have hRpos : 0 < R := by
    have := hdrift χ ⟨le_rfl, hχb⟩; have := hR χ ⟨le_rfl, hχb⟩; linarith
  have hx0 : ∀ x ∈ Icc χ b, 0 ≤ lam - x ∧ lam - x ≤ R := fun x hx =>
    ⟨by linarith [hdrift x hx], hR x hx⟩
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  obtain ⟨k, hk0, hge, hder, -⟩ := gap_graph_exists hε hd hM hχb hF'c hF' hdrift hR h0
  have hkpos : ∀ x ∈ Icc χ b, 2 * m ≤ k x := fun x hx => by
    have := hge x hx; rw [hmdef]; linarith
  -- global data
  set K : ℝ := ε * R / m ^ 2 with hKdef
  set L : ℝ := ε * R * (5 / (4 * m)) with hLdef
  have hK0 : 0 ≤ K := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hlip := Gt_lip (F := F) (lam := lam) (χ := χ) (b := b) hε hm hRpos.le hx0
  have hbd := Gt_bd (F := F) (lam := lam) (χ := χ) (b := b) hε hm hRpos.le hx0
  have hcontx : ∀ u, ContinuousOn (fun x => Gt ε lam m F x u) (Icc χ b) := fun u =>
    ((Gt_cont hFc ε lam m hm).comp (by fun_prop : Continuous fun x : ℝ => (x, u))).continuousOn
  have hex := fun r => exists_solution hχb hK0 hL0 hlip hbd hcontx r
  choose φ hφ using hex
  have hφ0 : ∀ r, φ r χ = r := fun r => (hφ r).1
  have hφd : ∀ r, ∀ x ∈ Icc χ b, HasDerivWithinAt (φ r) (Gt ε lam m F x (φ r x)) (Icc χ b) x :=
    fun r => (hφ r).2
  set s : ℝ := k₀ + F χ with hsdef
  -- the continued solution `y₀ = k + F` solves the globalized ODE
  set y₀ : ℝ → ℝ := fun x => k x + F x with hy₀
  have hy₀d : ∀ x ∈ Icc χ b, HasDerivWithinAt y₀ (Gt ε lam m F x (y₀ x)) (Icc χ b) x := by
    intro x hx
    have h1 := (hder x hx).add (hF x).hasDerivWithinAt
    refine h1.congr_deriv ?_
    have hkx : 0 < k x := by have := hkpos x hx; linarith
    have hr : rho m (y₀ x - F x) = 1 / k x := by
      have : y₀ x - F x = k x := by simp [hy₀]
      rw [this]; exact rho_of_ge hm (by have := hkpos x hx; linarith)
    simp only [Gt, hr]
    field_simp; ring
  have hy₀χ : y₀ χ = s := by simp [hy₀, hk0, hsdef]
  have hφs : ∀ x ∈ Icc χ b, φ s x = y₀ x := by
    intro x hx
    have := lipschitz_dependence hK0 hlip (hφd s) hy₀d x hx
    rw [hφ0, hy₀χ, sub_self, abs_zero, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  -- nearby solutions stay in the region where `ρ = 1/w`
  set M' : ℝ := Real.exp (K * (b - χ)) with hM'
  have hM'pos : 0 < M' := Real.exp_pos _
  have hdist : ∀ r, ∀ x ∈ Icc χ b, |φ r x - φ s x| ≤ M' * |r - s| := by
    intro r x hx
    have := lipschitz_dependence hK0 hlip (hφd r) (hφd s) x hx
    rw [hφ0, hφ0] at this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hx.2, hK0])) (abs_nonneg _)
  set δ : ℝ := m / (2 * M') with hδdef
  have hδ : 0 < δ := by positivity
  have hgap : ∀ r, |r - s| < δ → ∀ x ∈ Icc χ b, m < φ r x - F x := by
    intro r hr x hx
    have h1 := hdist r x hx
    have h2 : M' * |r - s| < m / 2 := by
      calc M' * |r - s| < M' * δ := mul_lt_mul_of_pos_left hr hM'pos
        _ = m / 2 := by rw [hδdef]; field_simp
    have h3 := hφs x hx
    have h4 : |φ r x - y₀ x| < m / 2 := by rw [← h3]; exact lt_of_le_of_lt h1 h2
    have h5 : y₀ x - F x = k x := by simp [hy₀]
    have := hkpos x hx
    have := (abs_lt.1 h4).1
    linarith
  -- the classical derivative for `r` near `s`
  have hgenuine : ∀ r, |r - s| < δ → ∀ x ∈ Icc χ b,
      HasDerivWithinAt (φ r) (ε * (lam - x) / (φ r x - F x)) (Icc χ b) x := by
    intro r hr x hx
    have hw := hgap r hr x hx
    have := hφd r x hx
    refine this.congr_deriv ?_
    simp only [Gt, rho_of_ge hm hw.le]
    field_simp
  -- first and second variation
  have hGu : ∀ x ∈ Icc χ b, ∀ u, HasDerivAt (Gt ε lam m F x) (Gut ε lam m F x u) u :=
    fun x _ u => Gt_hasDeriv m hm ε lam F x u
  have hGuK := Gut_bd (F := F) (lam := lam) (χ := χ) (b := b) hε hm hRpos.le hx0
  have hmod := Gut_mod (F := F) (lam := lam) (χ := χ) (b := b) hε hm hRpos hx0
  have hGuc : ContinuousOn (fun p : ℝ × ℝ => Gut ε lam m F p.1 p.2) (Icc χ b ×ˢ univ) :=
    (Gut_cont hFc ε lam m hm).continuousOn
  have hbmem : b ∈ Icc χ b := ⟨hχb, le_rfl⟩
  have hd1 := hasDerivAt_dependence hχb hK0 hlip hGu hGuK hmod hGuc hφ0 hφd s hbmem
  set Guu : ℝ → ℝ → ℝ := fun x u => ε * (lam - x) * (2 / (u - F x) ^ 3) with hGuu
  set N : ℝ := ε * R * (2 / m ^ 3) with hN
  have hGuuD : ∀ r, |r - s| < δ → ∀ t ∈ Icc χ b,
      HasDerivAt (Gut ε lam m F t) (Guu t (φ r t)) (φ r t) := by
    intro r hr t ht
    have hw := hgap r hr t ht
    have h1 := (hasDerivAt_rho'_of_gt hm hw).comp (φ r t) ((hasDerivAt_id (φ r t)).sub_const (F t))
    have h2 := h1.const_mul (ε * (lam - t))
    refine h2.congr_deriv ?_
    simp [hGuu]
  have hGuuN : ∀ r, |r - s| < δ → ∀ t ∈ Icc χ b, |Guu t (φ r t)| ≤ N := by
    intro r hr t ht
    have hw := hgap r hr t ht
    obtain ⟨h0', h1'⟩ := hx0 t ht
    have hwpos : 0 < φ r t - F t := by linarith
    simp only [hGuu, hN]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le h0'), abs_of_nonneg (by positivity)]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1' hε.le) _ (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hm.le hw.le 3)
  have hGuuC : ∀ r, |r - s| < δ → ContinuousOn (fun t => Guu t (φ r t)) (Icc χ b) := by
    intro r hr
    have hφc : ContinuousOn (φ r) (Icc χ b) := fun x hx => (hφd r x hx).continuousWithinAt
    have hden : ContinuousOn (fun t => φ r t - F t) (Icc χ b) := hφc.sub hFc.continuousOn
    apply ContinuousOn.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    exact continuousOn_const.div (hden.pow 3) (fun t ht => pow_ne_zero 3 (lt_trans hm (hgap r hr t ht)).ne')
  have hd2 := hasDerivAt_firstVar (G := Gt ε lam m F) (Gu := Gut ε lam m F) (Guu := Guu)
    hχb hK0 hlip hGu hGuK hmod hGuc hφ0 hφd s hδ hGuuD hGuuN hGuuC hbmem
  refine ⟨φ, firstVar (Gut ε lam m F) φ χ b s b,
    firstVar (Gut ε lam m F) φ χ b s b * ∫ t in χ..b, Guu (clampI χ b t) (φ s (clampI χ b t))
        * firstVar (Gut ε lam m F) φ χ b s t, hφ0, ⟨δ, hδ, fun r hr x hx =>
          ⟨by have := hgap r hr x hx; rw [hmdef] at this ⊢; exact this, hgenuine r hr x hx⟩⟩, hd1, hd2,
    Real.exp_pos _, ?_, ?_⟩
  · -- `T' ≤ 1`: the integrand `G_u` is `≤ 0` along the trajectory
    unfold firstVar
    refine Real.exp_le_one_iff.2 ?_
    have hneg : 0 ≤ ∫ t in χ..b, -Gut ε lam m F (clampI χ b t) (φ s (clampI χ b t)) := by
      apply intervalIntegral.integral_nonneg hχb
      intro t ht
      have htI : t ∈ Icc χ b := ht
      simp only [clampI_of_mem htI]
      obtain ⟨h0', _⟩ := hx0 t htI
      have hw : m < φ s t - F t := by rw [hφs t htI]; have := hkpos t htI; simp [hy₀]; linarith
      have hr' : rho' m (φ s t - F t) = -1 / (φ s t - F t) ^ 2 := rho'_of_gt hm hw
      simp only [Gut, hr']
      have hwpos : 0 < φ s t - F t := by linarith
      have : 0 ≤ ε * (lam - t) * (1 / (φ s t - F t) ^ 2) := by positivity
      have e : ε * (lam - t) * (-1 / (φ s t - F t) ^ 2) = -(ε * (lam - t) * (1 / (φ s t - F t) ^ 2)) := by ring
      rw [e]; linarith
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  · -- `T''/T' ≥ 0`
    have hTpos : 0 < firstVar (Gut ε lam m F) φ χ b s b := Real.exp_pos _
    rw [mul_div_cancel_left₀ _ hTpos.ne']
    apply intervalIntegral.integral_nonneg hχb
    intro t ht
    have htI : t ∈ Icc χ b := ht
    simp only [clampI_of_mem htI]
    obtain ⟨h0', _⟩ := hx0 t htI
    have hw : m < φ s t - F t := by rw [hφs t htI]; have := hkpos t htI; simp [hy₀]; linarith
    have hwpos : 0 < φ s t - F t := by linarith
    have : 0 ≤ Guu t (φ s t) := by simp only [hGuu]; positivity
    exact mul_nonneg this (Real.exp_pos _).le

end Lie5
