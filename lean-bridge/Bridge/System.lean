import OAI.Analysis.LienardCycles.Model

/-!
# Our slow–fast quintic system, and its classical form

Definitions copied from `lean/Lie5/Defs.lean` of the main package (same names, namespace `Lie5`), and the change of
variables `X = x − λ`, `W = −y/√ε`, `τ = √ε t` that turns `ẋ = F_{a,b}(x) − y`, `ẏ = ε (x − λ)` into the classical
Liénard system `X' = W − G(X)`, `W' = −X` of `OAI.QuinticLienard` (OpenAI, Apache-2.0), with
`G(X) = −F_{a,b}(X + λ)/√ε` written out by its Taylor coefficients at `λ`.
-/

open Set Polynomial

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

/-- Taylor coefficients at `λ` of `G(X) = −F_{a,b}(X + λ)/s`. -/
noncomputable def gcoef (a b lam s : ℝ) : Fin 6 → ℝ :=
  ![-(1 / s) * F a b lam,
    -(1 / s) * f a b lam,
    (1 / s) * (4 * lam ^ 3 - 3 * (1 + a + b) * lam ^ 2 + 2 * (a * b + a + b) * lam - a * b) / 2,
    -(1 / s) * F3 a b lam / 6,
    (1 / s) * (lam - (1 + a + b) / 4),
    (1 / s) / 5]

/-- The classical primitive as a polynomial. -/
noncomputable def Gpoly (a b lam s : ℝ) : Polynomial ℝ :=
  C (gcoef a b lam s 0) + C (gcoef a b lam s 1) * X + C (gcoef a b lam s 2) * X ^ 2
    + C (gcoef a b lam s 3) * X ^ 3 + C (gcoef a b lam s 4) * X ^ 4 + C (gcoef a b lam s 5) * X ^ 5

lemma Gpoly_eval_gcoef (a b lam s x : ℝ) :
    (Gpoly a b lam s).eval x = gcoef a b lam s 0 + gcoef a b lam s 1 * x + gcoef a b lam s 2 * x ^ 2
      + gcoef a b lam s 3 * x ^ 3 + gcoef a b lam s 4 * x ^ 4 + gcoef a b lam s 5 * x ^ 5 := by
  simp [Gpoly]

lemma Gpoly_eval (a b lam s x : ℝ) : (Gpoly a b lam s).eval x = -(1 / s) * F a b (x + lam) := by
  rw [Gpoly_eval_gcoef]
  simp [gcoef, F, f, F3]
  ring

lemma Gpoly_degree (a b lam s : ℝ) : (Gpoly a b lam s).degree ≤ 5 := by
  have h : (Gpoly a b lam s).natDegree ≤ 5 := by unfold Gpoly; compute_degree
  exact degree_le_of_natDegree_le h

/-- The change of coordinates `(x, y) ↦ (x − λ, −y/s)`. -/
noncomputable def toCl (lam s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - lam, -p.2 / s)

lemma toCl_injective {lam s : ℝ} (hs : s ≠ 0) : Function.Injective (toCl lam s) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [toCl] at h1 h2
  refine Prod.ext (by linarith) ?_
  field_simp at h2
  linarith

private lemma comp_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma comp_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A periodic orbit of our system maps to a periodic orbit of the classical system. -/
theorem toClassical {a b lam ε : ℝ} (hε : 0 < ε) {O : Set (ℝ × ℝ)} (hO : IsPeriodicOrbit a b lam ε O) :
    OAI.QuinticLienard.IsPeriodicOrbit (Gpoly a b lam (Real.sqrt ε)) (toCl lam (Real.sqrt ε) '' O) := by
  obtain ⟨γ, hγ, rfl⟩ := hO
  obtain ⟨T, hT, hper⟩ := hγ.period
  obtain ⟨t1, t2, hne⟩ := hγ.nonconst
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hss : s * s = ε := Real.mul_self_sqrt hε.le
  have hinj := toCl_injective (lam := lam) hs.ne'
  have hz : ∀ t, (fun τ => toCl lam s (γ (τ / s))) (s * t) = toCl lam s (γ t) := fun t => by
    simp [mul_div_cancel_left₀ _ hs.ne']
  refine ⟨fun τ => toCl lam s (γ (τ / s)), s * T, ?_, mul_pos hs hT, ?_, ⟨s * t1, s * t2, ?_⟩, ?_⟩
  · intro τ
    have hsc : HasDerivAt (fun τ : ℝ => τ / s) (1 / s) τ := (hasDerivAt_id τ).div_const s
    have h1 := (comp_fst (hγ.ode (τ / s))).comp τ hsc
    have h2 := (comp_snd (hγ.ode (τ / s))).comp τ hsc
    have hz := (h1.sub_const lam).prodMk ((h2.neg).div_const s)
    refine hz.congr_deriv ?_
    simp only [OAI.QuinticLienard.vectorField, toCl, Gpoly_eval, field, sub_add_cancel]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp only; rw [← hss]; field_simp
  · intro τ
    show toCl lam s (γ ((τ + s * T) / s)) = toCl lam s (γ (τ / s))
    have : (τ + s * T) / s = τ / s + T := by field_simp
    rw [this, hper]
  · rw [hz, hz]; exact fun h => hne (hinj h)
  · ext q; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨s * t, hz t⟩
    · rintro ⟨τ, rfl⟩; exact ⟨γ (τ / s), ⟨τ / s, rfl⟩, rfl⟩

end Lie5
