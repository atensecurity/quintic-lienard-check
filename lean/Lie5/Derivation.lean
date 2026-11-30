import Lie5.Barrier
import Lie5.Basic

/-!
# Deriving the barrier lemma from the Liénard system

`Barrier.lean` takes the graph equation `dk/dx = −F'(x) + ε (λ − x)/k` as a hypothesis. Here it is derived
from the system itself, `ẋ = F(x) − y`, `ẏ = ε (x − λ)`, with gap `k = y − F(x)`.

* `lienard_gap_deriv`   — along any solution, `k̇ = ε (x − λ) + F'(x) k`.
* `lienard_gap_barrier` — the barrier `k ≥ c ε`, `c = d / (2 (M + 1))`, proved **directly in backward time**,
  with no graph parametrization. At the level `k = c ε` the backward derivative is `≥ ε d / 2 > 0`.
* `lienard_gap_barrier_field` — the same for a solution `γ` of the project's `field` (see `Basic.lean`).
* `graph_gap_deriv`     — the manuscript's graph form: wherever `k > 0` the gap, as a function of `x`
  (via a local inverse of `t ↦ x(t)`), has derivative `−F'(x) + ε (λ − x)/k`. This is exactly the
  hypothesis `hode` of `gap_barrier`, now derived rather than assumed.

Fully proved (no `sorry`).
-/

open Set Filter Topology

namespace Lie5

/-- Along a solution of the Liénard system the gap `k = y − F(x)` satisfies `k̇ = ε (x − λ) + F'(x) k`. -/
theorem lienard_gap_deriv {F F' x y : ℝ → ℝ} {ε lam t : ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s)
    (hx : HasDerivAt x (F (x t) - y t) t) (hy : HasDerivAt y (ε * (x t - lam)) t) :
    HasDerivAt (fun t => y t - F (x t))
      (ε * (x t - lam) + F' (x t) * (y t - F (x t))) t := by
  have h := hy.sub ((hF (x t)).comp t hx)
  refine h.congr_deriv ?_
  ring

/-- **The barrier, derived from the Liénard system (backward time).** Let `(x, y)` solve
`ẋ = F(x) − y`, `ẏ = ε (x − λ)` on `[t₁, t₀]`, with `|F'(x)| ≤ M` and `λ − x ≥ d > 0` along it.
If the gap `k = y − F(x)` is at least `c ε` at the final time `t₀` (`c = d/(2(M+1))`), then it is at least
`c ε` on the whole of `[t₁, t₀]`; i.e. following the orbit *backward* from `t₀` the gap cannot reach the
barrier. At the level `k = c ε` the backward derivative is `ε (λ − x) − F'(x) c ε ≥ ε d / 2 > 0`. -/
theorem lienard_gap_barrier {F F' x y : ℝ → ℝ} {ε lam M d t₁ t₀ : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hF : ∀ s, HasDerivAt F (F' s) s)
    (hx : ∀ t ∈ Icc t₁ t₀, HasDerivAt x (F (x t) - y t) t)
    (hy : ∀ t ∈ Icc t₁ t₀, HasDerivAt y (ε * (x t - lam)) t)
    (hF' : ∀ t ∈ Icc t₁ t₀, |F' (x t)| ≤ M) (hdrift : ∀ t ∈ Icc t₁ t₀, d ≤ lam - x t)
    (h0 : d / (2 * (M + 1)) * ε ≤ y t₀ - F (x t₀)) :
    ∀ t ∈ Icc t₁ t₀, d / (2 * (M + 1)) * ε ≤ y t - F (x t) := by
  set c := d / (2 * (M + 1)) with hc
  have hM1 : 0 < 2 * (M + 1) := by positivity
  have hcpos : 0 < c := by positivity
  have hcM : M * c ≤ d / 2 := by
    rw [hc]; rw [mul_div_assoc']; rw [div_le_div_iff₀ hM1 (by norm_num)]; nlinarith
  -- time reversal `κ τ = k (t₀ - τ)`
  set k : ℝ → ℝ := fun t => y t - F (x t) with hk
  set κ : ℝ → ℝ := fun τ => k (t₀ - τ) with hκ
  have hmem : ∀ τ ∈ Icc (0 : ℝ) (t₀ - t₁), t₀ - τ ∈ Icc t₁ t₀ :=
    fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hder : ∀ τ ∈ Ico (0 : ℝ) (t₀ - t₁), HasDerivAt κ
      (-(ε * (x (t₀ - τ) - lam) + F' (x (t₀ - τ)) * k (t₀ - τ))) τ := by
    intro τ hτ
    have hI := hmem τ ⟨hτ.1, hτ.2.le⟩
    have h1 := lienard_gap_deriv (F := F) (F' := F') (ε := ε) (lam := lam) hF (hx _ hI) (hy _ hI)
    have h2 : HasDerivAt (fun τ : ℝ => t₀ - τ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t₀
    have h3 := h1.comp τ h2
    refine h3.congr_deriv ?_
    simp only [hk]
    ring
  have hcont : ContinuousOn κ (Icc 0 (t₀ - t₁)) := by
    intro τ hτ
    have hI := hmem τ hτ
    have := (lienard_gap_deriv (F := F) (F' := F') (ε := ε) (lam := lam) hF (hx _ hI) (hy _ hI))
    have h2 : HasDerivAt (fun τ : ℝ => t₀ - τ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t₀
    exact (this.comp τ h2).continuousAt.continuousWithinAt
  have key := barrier_core (k := κ) (k' := fun τ => -(ε * (x (t₀ - τ) - lam)
      + F' (x (t₀ - τ)) * k (t₀ - τ))) (a := 0) (b := t₀ - t₁) (β := c * ε) hcont
    (fun τ hτ => (hder τ hτ).hasDerivWithinAt) ?_ (by simpa [hκ, hk] using h0)
  · intro t ht
    have := key (t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [hκ, hk] using this
  · intro τ hτ hτk
    have hI := hmem τ ⟨hτ.1, hτ.2.le⟩
    have hF'b := abs_le.1 (hF' _ hI)
    have hdr := hdrift _ hI
    have hkτ : k (t₀ - τ) = c * ε := hτk
    show 0 < -(ε * (x (t₀ - τ) - lam) + F' (x (t₀ - τ)) * k (t₀ - τ))
    rw [hkτ]
    -- ε (λ - x) - F' c ε ≥ ε (d - M c) ≥ ε d / 2 > 0
    have h1 : -(F' (x (t₀ - τ)) * (c * ε)) ≥ -(M * c) * ε := by
      nlinarith [mul_nonneg (sub_nonneg.2 hF'b.2) (mul_pos hcpos hε).le]
    nlinarith [mul_pos hε hd, mul_nonneg hε.le (sub_nonneg.2 hdr), hcM, hε, h1]

/-- The same barrier for a solution `γ` of the project's quintic Liénard field (`Basic.lean`). -/
theorem lienard_gap_barrier_field {a b lam ε M d t₁ t₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hγ : ∀ t ∈ Icc t₁ t₀, HasDerivAt γ (field a b lam ε (γ t)) t)
    (hF' : ∀ t ∈ Icc t₁ t₀, |f a b (γ t).1| ≤ M) (hdrift : ∀ t ∈ Icc t₁ t₀, d ≤ lam - (γ t).1)
    (h0 : d / (2 * (M + 1)) * ε ≤ (γ t₀).2 - F a b (γ t₀).1) :
    ∀ t ∈ Icc t₁ t₀, d / (2 * (M + 1)) * ε ≤ (γ t).2 - F a b (γ t).1 := by
  refine lienard_gap_barrier (F := F a b) (F' := f a b) (x := fun t => (γ t).1)
    (y := fun t => (γ t).2) hε hd hM (hasDerivAt_F a b) ?_ ?_ hF' hdrift h0
  · intro t ht
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    exact this
  · intro t ht
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    exact this

/-- **The graph equation, derived.** Let `(x, y)` solve the Liénard system near time `t` with gap
`k = y − F(x) > 0`. Then `x` is locally invertible (`ẋ = −k ≠ 0`), and the gap as a function of `x`,
`K(ξ) = y(g ξ) − F ξ` with `g` the local inverse, has derivative `−F'(x) + ε (λ − x) / k` at `ξ = x(t)`:
the hypothesis `hode` of `gap_barrier`. -/
theorem graph_gap_deriv {F F' x y : ℝ → ℝ} {ε lam t : ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (hFc : Continuous F)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x (F (x s) - y s) s)
    (hy : ∀ᶠ s in 𝓝 t, HasDerivAt y (ε * (x s - lam)) s)
    (hxc : ContinuousAt x t) (hyc : ContinuousAt y t) (hk : 0 < y t - F (x t)) :
    ∃ g : ℝ → ℝ, (∀ᶠ ξ in 𝓝 (x t), x (g ξ) = ξ) ∧ g (x t) = t ∧
      HasDerivAt (fun ξ => y (g ξ) - F ξ)
        (-F' (x t) + ε * (lam - x t) / (y t - F (x t))) (x t) := by
  have hne : F (x t) - y t ≠ 0 := by linarith
  have hstrict : HasStrictDerivAt x (F (x t) - y t) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hx
      ((hFc.continuousAt.comp hxc).sub hyc)
  set g : ℝ → ℝ := hstrict.localInverse x _ t hne with hg
  have hginv : HasStrictDerivAt g (F (x t) - y t)⁻¹ (x t) := hstrict.to_localInverse hne
  have hright : ∀ᶠ ξ in 𝓝 (x t), x (g ξ) = ξ := hstrict.eventually_right_inverse hne
  have hgt : g (x t) = t := (hstrict.eventually_left_inverse hne).self_of_nhds
  have hyd : HasDerivAt y (ε * (x t - lam)) (g (x t)) := by rw [hgt]; exact hy.self_of_nhds
  have hYd : HasDerivAt (fun ξ => y (g ξ)) (ε * (x t - lam) * (F (x t) - y t)⁻¹) (x t) :=
    hyd.comp (x t) hginv.hasDerivAt
  have hK := hYd.sub (hF (x t))
  refine ⟨g, hright, hgt, ?_⟩
  convert hK using 1
  have hk' : y t - F (x t) ≠ 0 := by linarith
  field_simp
  ring

end Lie5
