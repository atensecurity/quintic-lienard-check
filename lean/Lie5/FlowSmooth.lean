import Lie5.TimeParam
import Lie5.Variational

/-!
# Route C: the classical height map, and the one standard theorem still assumed

* `G_contDiffOn`, `contDiff_F` — the classical height field `G(x, y) = ε (λ − x) / (y − F(x))` is `C^n` on the
  positive-gap region, and the quintic `F_{a,b}` is smooth. So every hypothesis of the standard theorem on smooth
  dependence of ODE solutions on initial data is satisfied here.
* `FlowSmooth n` — that standard theorem, stated as a `Prop` (**not** an axiom): for a `C^n` field on an open set and
  a solution on `[χ, b]` inside it, there is a `C^n` family of solutions `Y(r, x)` with `Y(r, χ) = r` on an open
  neighbourhood of the segment. Mathlib does not contain it; `Route B` would prove it.
* `classical_height_map_variation` — for the *classical* field, from a `C³` family: `T' ∈ (0, 1]` and `T''/T' ≥ 0`.
* `left_upper_variation_of_flow` — capstone: under `FlowSmooth 3` alone, the continued solution of
  `Continuation.lean` yields `T' ∈ (0, 1]` and `T''/T' ≥ 0`.

Fully proved (no `sorry`); the only assumption is the explicit hypothesis `FlowSmooth 3`.
-/

open Set Filter Topology

namespace Lie5

/-- The quintic `F_{a,b}` is a polynomial, hence smooth. -/
theorem contDiff_F (a b : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (F a b) := by
  unfold F; fun_prop

/-- The classical height field is `C^n` on the positive-gap region (indeed wherever `y ≠ F(x)`). -/
theorem G_contDiffOn {F : ℝ → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ n F) (ε lam : ℝ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => ε * (lam - p.1) / (p.2 - F p.1)) {p | p.2 - F p.1 ≠ 0} := by
  apply ContDiffOn.div
  · exact (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffOn
  · exact (contDiff_snd.sub (hF.comp contDiff_fst)).contDiffOn
  · intro p hp; exact hp

/-- The positive-gap region is open. -/
theorem isOpen_posGap {F : ℝ → ℝ} (hF : Continuous F) : IsOpen {p : ℝ × ℝ | 0 < p.2 - F p.1} :=
  isOpen_lt continuous_const (continuous_snd.sub (hF.comp continuous_fst))

/-- **The standard theorem on `C^n` dependence on initial data, stated as a hypothesis.** For a `C^n` field `G`
on an open `V ⊆ ℝ²` and a solution `y` of `y' = G(x, y)` on `[χ, b]` with graph in `V`, there is a `C^n` family
of solutions `Y(r, x)` with `Y(r, χ) = r` on an open neighbourhood of `{y(χ)} × [χ, b]`. -/
def FlowSmooth (n : WithTop ℕ∞) : Prop :=
  ∀ (V : Set (ℝ × ℝ)) (G : ℝ → ℝ → ℝ) (χ b : ℝ) (y : ℝ → ℝ),
    IsOpen V → ContDiffOn ℝ n (fun p : ℝ × ℝ => G p.1 p.2) V →
    (∀ x ∈ Icc χ b, (x, y x) ∈ V) →
    (∀ x ∈ Icc χ b, HasDerivWithinAt y (G x (y x)) (Icc χ b) x) →
    ∃ (U : Set (ℝ × ℝ)) (Y : ℝ × ℝ → ℝ), IsOpen U ∧ (∀ x ∈ Icc χ b, (y χ, x) ∈ U) ∧
      ContDiffOn ℝ n Y U ∧ (∀ q ∈ U, (q.2, Y q) ∈ V) ∧
      (∀ q ∈ U, fderiv ℝ Y q (0, 1) = G q.2 (Y q)) ∧ (∀ r, (r, χ) ∈ U → Y (r, χ) = r)

/-- **The variational step for the classical height field.** Let `Y` be a `C³` family of solutions of
`∂ₓ Y = ε (λ − x)/(Y − F(x))` with positive gap, and `χ ≤ b ≤ λ`. Then the height map `T(r) = Y(r, b)` has
`T' = J ∈ (0, 1]` and `T'' = J₂` with `T''/T' ≥ 0`. -/
theorem classical_height_map_variation {F : ℝ → ℝ} (hFc : Continuous F) {ε lam χ b s : ℝ}
    (hε : 0 < ε) {Y : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hY : ContDiffOn ℝ 3 Y U)
    (hgap : ∀ q ∈ U, 0 < Y q - F q.2)
    (hode : ∀ q ∈ U, fderiv ℝ Y q (0, 1) = ε * (lam - q.2) / (Y q - F q.2))
    (hχb : χ ≤ b) (hbl : b ≤ lam) (hseg : ∀ x ∈ Icc χ b, (s, x) ∈ U)
    (hini : ∀ r, (r, χ) ∈ U → Y (r, χ) = r) :
    ∃ T' T'' : ℝ, HasDerivAt (fun r => Y (r, b)) T' s ∧
      HasDerivAt (fun r => Jfun Y (r, b)) T'' s ∧ 0 < T' ∧ T' ≤ 1 ∧ 0 ≤ T'' / T' := by
  have hne : ∀ q ∈ U, Y q - F q.2 ≠ 0 := fun q hq => (hgap q hq).ne'
  have hcontY : ContinuousOn (fun x => Y (s, x)) (Icc χ b) :=
    hY.continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (s, x)).continuousOn
      (fun x hx => hseg x hx)
  have hden : ∀ x ∈ Icc χ b, Y (s, x) - F x ≠ 0 := fun x hx => hne _ (hseg x hx)
  have hden' : ContinuousOn (fun x => Y (s, x) - F x) (Icc χ b) := hcontY.sub hFc.continuousOn
  have key := height_map_variation (Y := Y) (U := U) hU hY
    (G := fun x y => ε * (lam - x) / (y - F x))
    (Gy := fun x y => -(ε * (lam - x)) / (y - F x) ^ 2)
    (Gyy := fun x y => 2 * ε * (lam - x) / (y - F x) ^ 3)
    (fun q hq => (hode q hq))
    (fun q hq => G_y_hasDerivAt ε (lam - q.2) (F q.2) (Y q) (hne q hq))
    (fun q hq => G_yy_hasDerivAt ε (lam - q.2) (F q.2) (Y q) (hne q hq))
    hχb hseg hini
    (by
      apply ContinuousOn.div (by fun_prop) (hden'.pow 2)
      intro x hx; exact pow_ne_zero 2 (hden x hx))
    (by
      apply ContinuousOn.div (by fun_prop) (hden'.pow 3)
      intro x hx; exact pow_ne_zero 3 (hden x hx))
  obtain ⟨h1, h2, -, -, h5, h6⟩ := key
  have hsg : ∀ x ∈ Icc χ b, -(ε * (lam - x)) / (Y (s, x) - F x) ^ 2 ≤ 0 ∧
      0 ≤ 2 * ε * (lam - x) / (Y (s, x) - F x) ^ 3 := fun x hx =>
    G_signs_classical hε (hgap _ (hseg x hx)) (le_trans hx.2 hbl)
  have hb : b ∈ Icc χ b := ⟨hχb, le_rfl⟩
  have h5' := h5 (fun x hx => (hsg x hx).1)
  have h6' := h6 (fun x hx => (hsg x hx).1) (fun x hx => (hsg x hx).2)
  exact ⟨_, _, h1, h2, h5'.1, h5'.2, h6'⟩

/-- **Capstone.** Assume only `FlowSmooth 3`. For the continued solution of the graph equation
(`gap_graph_exists`), with `F` a `C³` function, the classical height map near the initial height
`s₀ = k₀ + F(χ)` has `T' ∈ (0, 1]` and `T''/T' ≥ 0`. -/
theorem left_upper_variation_of_flow (hflow : FlowSmooth 3) {F : ℝ → ℝ} (hF3 : ContDiff ℝ 3 F)
    {M R d lam ε χ b k₀ : ℝ} (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M) (hχb : χ ≤ b) (hbl : b ≤ lam)
    (hF' : ∀ x ∈ Icc χ b, |deriv F x| ≤ M) (hdrift : ∀ x ∈ Icc χ b, d ≤ lam - x)
    (hR : ∀ x ∈ Icc χ b, lam - x ≤ R) (h0 : d / (2 * (M + 1)) * ε ≤ k₀) :
    ∃ T' T'' : ℝ, ∃ Y : ℝ × ℝ → ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      HasDerivAt (fun r => Y (r, b)) T' (k₀ + F χ) ∧
      HasDerivAt (fun r => Jfun Y (r, b)) T'' (k₀ + F χ) ∧ 0 < T' ∧ T' ≤ 1 ∧ 0 ≤ T'' / T' := by
  have hFd : ∀ s, HasDerivAt F (deriv F s) s := fun s =>
    ((hF3.differentiable (by norm_num)) s).hasDerivAt
  have hFc : Continuous F := hF3.continuous
  have hF'c : ContinuousOn (deriv F) (Icc χ b) :=
    (hF3.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨k, hk0, hge, hder, -⟩ := gap_graph_exists hε hd hM hχb hF'c hF' hdrift hR h0
  have hMpos : 0 < d / (2 * (M + 1)) * ε := by positivity
  -- the height solution `y = k + F` of `y' = ε (λ − x)/(y − F(x))`
  set y : ℝ → ℝ := fun x => k x + F x with hy
  have hV : IsOpen {p : ℝ × ℝ | 0 < p.2 - F p.1} := isOpen_posGap hFc
  have hGsm : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => ε * (lam - p.1) / (p.2 - F p.1))
      {p : ℝ × ℝ | 0 < p.2 - F p.1} :=
    (G_contDiffOn hF3 ε lam).mono (fun p hp => (show 0 < p.2 - F p.1 from hp).ne')
  have hgraph : ∀ x ∈ Icc χ b, (x, y x) ∈ {p : ℝ × ℝ | 0 < p.2 - F p.1} := by
    intro x hx
    show 0 < y x - F x
    simp only [hy]
    have := hge x hx
    linarith
  have hyd : ∀ x ∈ Icc χ b, HasDerivWithinAt y (ε * (lam - x) / (y x - F x)) (Icc χ b) x := by
    intro x hx
    have h1 := (hder x hx).add (hFd x).hasDerivWithinAt
    refine h1.congr_deriv ?_
    have hkpos : 0 < k x := lt_of_lt_of_le hMpos (hge x hx)
    simp only [hy, add_sub_cancel_right]
    ring
  obtain ⟨U, Y, hU, hseg0, hYsm, hmemV, hode, hini⟩ :=
    hflow {p : ℝ × ℝ | 0 < p.2 - F p.1} (fun x y => ε * (lam - x) / (y - F x)) χ b y hV hGsm hgraph hyd
  have hyχ : y χ = k₀ + F χ := by simp [hy, hk0]
  have hseg : ∀ x ∈ Icc χ b, (k₀ + F χ, x) ∈ U := fun x hx => by rw [← hyχ]; exact hseg0 x hx
  obtain ⟨T', T'', h1, h2, h3, h4, h5⟩ := classical_height_map_variation hFc (s := k₀ + F χ) hε hU hYsm
    (fun q hq => hmemV q hq) (fun q hq => hode q hq) hχb hbl hseg hini
  exact ⟨T', T'', Y, U, hU, h1, h2, h3, h4, h5⟩

end Lie5
