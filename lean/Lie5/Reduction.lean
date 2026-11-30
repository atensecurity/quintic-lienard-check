import Lie5.Defs

/-!
# Reduction to the classical quintic Liénard bound

**Credit.** The bound of two limit cycles for every classical Liénard system of degree at most five
(`ẋ = y − F(x)`, `ẏ = −x`) is claimed, with a Lean proof, in OpenAI's public mathematics release (family 143,
"Two limit cycles for quintic Liénard systems", dated 24 September 2026; theorem `OAI.QuinticLienard.main`). We do **not**
import that code. Its statement is restated below, in our namespace, as the hypothesis `LMP.QuinticBound`; the
definitions under `LMP` are copied from the statement pinned by `rfl` in `.github/workflows/verify_oai_quintic.yml`.

**What is proved here (no `sorry`).** Our system `ẋ = F_{a,b}(x) − y`, `ẏ = ε (x − λ)`, `ε > 0`, becomes classical under
`X = x − λ`, `W = −y/√ε`, `τ = √ε t`, with `G(X) = −F_{a,b}(X + λ)/√ε` of degree at most five. Periodic orbits correspond
bijectively, and so do isolated ones. Hence `LMP.QuinticBound` implies: any set of *isolated* periodic orbits of our
system has at most two elements (`isolatedOrbits_encard_le_two`).

**What is not proved.** Our headline statements count *all* periodic orbits in a window, not only isolated ones. To
deduce them one also needs that those orbits are isolated (true unless there is a period annulus, which
`AdmissibleCoeffs` is designed to exclude). That is the explicit hypothesis of `windowOrbits_encard_le_two_of_isolated`.
-/

open Set Polynomial

namespace Lie5

namespace LMP

/-- The classical Liénard field `(y − F(x), −x)`. -/
noncomputable def vectorField (F : Polynomial ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2 - F.eval z.1, -z.1)

def IsSolution (F : Polynomial ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt z (vectorField F (z t)) t

def IsPeriodicOrbit (F : Polynomial ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (z : ℝ → ℝ × ℝ) (T : ℝ),
    IsSolution F z ∧ 0 < T ∧ Function.Periodic z T ∧ (∃ s t : ℝ, z s ≠ z t) ∧ C = Set.range z

def IsLimitCycle (F : Polynomial ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit F C ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧ ∀ C' : Set (ℝ × ℝ), IsPeriodicOrbit F C' → C' ⊆ U → C' = C

/-- The upper-bound half of the quintic theorem, as a hypothesis. -/
def QuinticBound : Prop :=
  ∀ F : Polynomial ℝ, F.degree ≤ 5 → {C : Set (ℝ × ℝ) | IsLimitCycle F C}.encard ≤ 2

end LMP

/-- A periodic orbit of our system that is isolated among periodic orbits. -/
def IsIsolatedOrbit (a b lam ε : ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ O ⊆ U ∧ ∀ O' : Set (ℝ × ℝ), IsPeriodicOrbit a b lam ε O' → O' ⊆ U → O' = O

/-- `F_{a,b}` as a polynomial. -/
noncomputable def Fpoly (a b : ℝ) : Polynomial ℝ :=
  -(C (1 / 5) * X ^ 5 - C ((1 + a + b) / 4) * X ^ 4 + C ((a * b + a + b) / 3) * X ^ 3 - C (a * b / 2) * X ^ 2)

lemma Fpoly_eval (a b x : ℝ) : (Fpoly a b).eval x = F a b x := by
  simp only [Fpoly, F, eval_neg, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- The classical primitive `G(X) = −F_{a,b}(X + λ)/s`, with `s = √ε`. -/
noncomputable def Gpoly (a b lam s : ℝ) : Polynomial ℝ := C (-(1 / s)) * (Fpoly a b).comp (X + C lam)

lemma Gpoly_eval (a b lam s x : ℝ) : (Gpoly a b lam s).eval x = -(1 / s) * F a b (x + lam) := by
  simp [Gpoly, eval_comp, Fpoly_eval]

lemma Gpoly_degree (a b lam s : ℝ) : (Gpoly a b lam s).degree ≤ 5 := by
  have h1 : (Fpoly a b).natDegree ≤ 5 := by unfold Fpoly; compute_degree
  have h2 : ((Fpoly a b).comp (X + C lam)).natDegree ≤ 5 := by
    refine (natDegree_comp_le).trans ?_
    have : (X + C lam : Polynomial ℝ).natDegree ≤ 1 := by compute_degree
    calc (Fpoly a b).natDegree * (X + C lam : Polynomial ℝ).natDegree ≤ 5 * 1 := Nat.mul_le_mul h1 this
      _ = 5 := by norm_num
  have h3 : (Gpoly a b lam s).natDegree ≤ 5 := (natDegree_C_mul_le _ _).trans h2
  exact degree_le_of_natDegree_le h3

section transfer

variable {a b lam ε : ℝ}

/-- The change of coordinates `(x, y) ↦ (x − λ, −y/s)`. -/
noncomputable def toCl (lam s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - lam, -p.2 / s)

/-- Its inverse `(X, W) ↦ (X + λ, −s W)`. -/
noncomputable def ofCl (lam s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + lam, -(s * q.2))

lemma ofCl_toCl {lam s : ℝ} (hs : s ≠ 0) (p : ℝ × ℝ) : ofCl lam s (toCl lam s p) = p := by
  ext <;> simp [ofCl, toCl]; field_simp

lemma toCl_ofCl {lam s : ℝ} (hs : s ≠ 0) (q : ℝ × ℝ) : toCl lam s (ofCl lam s q) = q := by
  ext <;> simp [ofCl, toCl]; field_simp

lemma continuous_ofCl (lam s : ℝ) : Continuous (ofCl lam s) := by unfold ofCl; fun_prop

private lemma comp_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma comp_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A periodic orbit of our system maps to a periodic orbit of the classical system. -/
theorem toClassical (hε : 0 < ε) {O : Set (ℝ × ℝ)} (hO : IsPeriodicOrbit a b lam ε O) :
    LMP.IsPeriodicOrbit (Gpoly a b lam (Real.sqrt ε)) (toCl lam (Real.sqrt ε) '' O) := by
  obtain ⟨γ, hγ, rfl⟩ := hO
  obtain ⟨T, hT, hper⟩ := hγ.period
  obtain ⟨t1, t2, hne⟩ := hγ.nonconst
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hss : s * s = ε := Real.mul_self_sqrt hε.le
  have hinj : Function.Injective (toCl lam s) := fun p q h => by
    have := congrArg (ofCl lam s) h
    rwa [ofCl_toCl hs.ne', ofCl_toCl hs.ne'] at this
  have hz : ∀ t, (fun τ => toCl lam s (γ (τ / s))) (s * t) = toCl lam s (γ t) := fun t => by
    simp [mul_div_cancel_left₀ _ hs.ne']
  refine ⟨fun τ => toCl lam s (γ (τ / s)), s * T, ?_, mul_pos hs hT, ?_, ⟨s * t1, s * t2, ?_⟩, ?_⟩
  · intro τ
    have hsc : HasDerivAt (fun τ : ℝ => τ / s) (1 / s) τ := (hasDerivAt_id τ).div_const s
    have h1 := (comp_fst (hγ.ode (τ / s))).comp τ hsc
    have h2 := (comp_snd (hγ.ode (τ / s))).comp τ hsc
    have hz := (h1.sub_const lam).prodMk ((h2.neg).div_const s)
    refine hz.congr_deriv ?_
    simp only [LMP.vectorField, toCl, Gpoly_eval, field, sub_add_cancel]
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

/-- A periodic orbit of the classical system maps back to a periodic orbit of ours. -/
theorem ofClassical (hε : 0 < ε) {C' : Set (ℝ × ℝ)}
    (hC : LMP.IsPeriodicOrbit (Gpoly a b lam (Real.sqrt ε)) C') :
    IsPeriodicOrbit a b lam ε (ofCl lam (Real.sqrt ε) '' C') := by
  obtain ⟨z, T, hz, hT, hper, ⟨t1, t2, hne⟩, rfl⟩ := hC
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hss : s * s = ε := Real.mul_self_sqrt hε.le
  have hinj : Function.Injective (ofCl lam s) := fun p q h => by
    have := congrArg (toCl lam s) h
    rwa [toCl_ofCl hs.ne', toCl_ofCl hs.ne'] at this
  refine ⟨fun t => ofCl lam s (z (s * t)), ⟨⟨T / s, div_pos hT hs, ?_⟩, ⟨t1 / s, t2 / s, ?_⟩, ?_⟩, ?_⟩
  · intro t
    show ofCl lam s (z (s * (t + T / s))) = ofCl lam s (z (s * t))
    have : s * (t + T / s) = s * t + T := by field_simp
    rw [this, hper]
  · have e : ∀ t, s * (t / s) = t := fun t => by field_simp
    show ofCl lam s (z (s * (t1 / s))) ≠ ofCl lam s (z (s * (t2 / s)))
    rw [e, e]; exact fun h => hne (hinj h)
  · intro t
    have hsc : HasDerivAt (fun t : ℝ => s * t) s t := by simpa using (hasDerivAt_id t).const_mul s
    have h1 := (comp_fst (hz (s * t))).comp t hsc
    have h2 := (comp_snd (hz (s * t))).comp t hsc
    have hg := (h1.add_const lam).prodMk ((h2.const_mul s).neg)
    refine hg.congr_deriv ?_
    simp only [LMP.vectorField, ofCl, Gpoly_eval, field]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp only; rw [← hss]; ring
  · ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨z (s * t), ⟨s * t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩; exact ⟨τ / s, by simp [mul_div_cancel₀ _ hs.ne']⟩

/-- **Reduction.** If the classical quintic bound holds, then any set of isolated periodic orbits of our system
has at most two elements. -/
theorem isolatedOrbits_encard_le_two (hQ : LMP.QuinticBound) (hε : 0 < ε) (S : Set (Set (ℝ × ℝ)))
    (hS : ∀ O ∈ S, IsPeriodicOrbit a b lam ε O ∧ IsIsolatedOrbit a b lam ε O) : S.encard ≤ 2 := by
  set s := Real.sqrt ε with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hinj : Function.Injective (toCl lam s) := fun p q h => by
    have := congrArg (ofCl lam s) h
    rwa [ofCl_toCl hs.ne', ofCl_toCl hs.ne'] at this
  have himg : Function.Injective (Set.image (toCl lam s)) := Set.image_injective.2 hinj
  have hsub : Set.image (toCl lam s) '' S ⊆ {C | LMP.IsLimitCycle (Gpoly a b lam s) C} := by
    rintro _ ⟨O, hO, rfl⟩
    obtain ⟨hper, U, hU, hOU, hiso⟩ := hS O hO
    refine ⟨toClassical hε hper, ofCl lam s ⁻¹' U, hU.preimage (continuous_ofCl lam s), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      show ofCl lam s (toCl lam s p) ∈ U
      rw [ofCl_toCl hs.ne']; exact hOU hp
    · intro C' hC' hC'U
      have h1 := ofClassical hε hC'
      have h2 : ofCl lam s '' C' ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact hC'U hq
      have h3 := hiso _ h1 h2
      have hid : (fun x => toCl lam s (ofCl lam s x)) = id := funext (toCl_ofCl hs.ne')
      show C' = toCl lam s '' O
      rw [← h3, Set.image_image, hid, Set.image_id]
  calc S.encard = (Set.image (toCl lam s) '' S).encard := (himg.encard_image S).symm
    _ ≤ {C | LMP.IsLimitCycle (Gpoly a b lam s) C}.encard := Set.encard_le_encard hsub
    _ ≤ 2 := hQ _ (Gpoly_degree a b lam s)

/-- **Window form.** If the classical quintic bound holds and every periodic orbit in the apex window is isolated,
then the window contains at most two periodic orbits, for every `ε > 0`, every coefficient triple and every window
size. With the isolation hypothesis discharged on a neighborhood of the reference point this gives
`local_two_cycle_bound`, and then `hausdorff_two_cycle_bound` via `hausdorff_of_window`. -/
theorem windowOrbits_encard_le_two_of_isolated (hQ : LMP.QuinticBound) (hε : 0 < ε) (d Δ : ℝ)
    (hiso : ∀ O ∈ windowOrbits a b lam ε d Δ, IsIsolatedOrbit a b lam ε O) :
    (windowOrbits a b lam ε d Δ).encard ≤ 2 :=
  isolatedOrbits_encard_le_two hQ hε _ (fun O hO => ⟨hO.1, hiso O hO⟩)

end transfer

end Lie5
