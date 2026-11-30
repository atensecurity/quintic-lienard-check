module

public import Mathlib


/-!
# The slow-drift barrier lemma

Formalizes the "complete upper continuation" step of the left appendix
(`docs/manuscript/local_two_cycle_left_appendix_2026-09-07.tex`; see `docs/slow-drift-ledger.md`).

Along the backward flow, with `x` as the independent variable and gap `k = y − F(x)`,

  `dk/dx = −F'(x) + ε (λ − x) / k`.

* `barrier_core`    — abstract principle: a continuous function that is increasing wherever it touches a
                       level `β` cannot drop below `β`.
* `gap_barrier`     — the manuscript's barrier `k ≥ c_a ε`, `c_a = d_a / (2 (M_a + 1))`: at `k = c_a ε`
                       the derivative is at least `M_a + 2 > 0`. No positivity hypothesis on `k`
                       is needed: at the touching level `c ε > 0` it is automatic.
* `exit_gap`        — once past the fold, `y` increasing and `F` decreasing give `k ≥ F(a) − F(a+δ_a)`.
* `G_y_*`, `G_yy_*` — the sign facts behind the convexity step `T'' ≥ 0`. They show the sign of
                       `G_yy` is exactly the sign of the slow component: a slow component that changes
                       sign along the passage destroys the convexity (`G_yy_neg_of_slow_neg`).

Everything is fully proved (no `sorry`).
-/

@[expose] public section

open Set

namespace Lie5

/-- **Barrier principle.** If `k` is continuous on `[a, b]`, differentiable from the right, starts at or
above the level `β`, and has a strictly positive derivative at every point where it touches `β`, then
`k ≥ β` on `[a, b]`. -/
theorem barrier_core {k k' : ℝ → ℝ} {a b β : ℝ} (hk : ContinuousOn k (Icc a b))
    (hder : ∀ x ∈ Ico a b, HasDerivWithinAt k (k' x) (Ici x) x)
    (hpos : ∀ x ∈ Ico a b, k x = β → 0 < k' x)
    (h0 : β ≤ k a) : ∀ x ∈ Icc a b, β ≤ k x := by
  intro x hx
  have key := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun x => -k x) (f' := fun x => -k' x) (a := a) (b := b)
    hk.neg (fun y hy => (hder y hy).neg) (B := fun _ => -β) (B' := fun _ => 0)
    (by simpa using h0) continuousOn_const
    (fun y _ => (hasDerivAt_const y (-β)).hasDerivWithinAt)
    (fun y hy hyb => by
      have hk' : k y = β := by simpa using hyb
      simpa using hpos y hy hk') hx
  simpa using key

/-- **The manuscript's barrier.** Let `k` solve `k' = −F'(x) + ε (λ − x) / k` on `[a, b]`, where
`|F'| ≤ M` and `λ − x ≥ d > 0` there. Then `k ≥ c ε` with `c = d / (2 (M + 1))` as soon as it starts above:
at the level `k = c ε` the right side is at least `−M + d/c = M + 2 > 0`. -/
theorem gap_barrier {F' k : ℝ → ℝ} {M d lam ε a b : ℝ} (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hF' : ∀ x ∈ Icc a b, |F' x| ≤ M) (hdrift : ∀ x ∈ Icc a b, d ≤ lam - x)
    (hk : ContinuousOn k (Icc a b))
    (hode : ∀ x ∈ Ico a b, HasDerivAt k (-F' x + ε * (lam - x) / k x) x)
    (h0 : d / (2 * (M + 1)) * ε ≤ k a) :
    ∀ x ∈ Icc a b, d / (2 * (M + 1)) * ε ≤ k x := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  have hc : 0 < d / (2 * (M + 1)) := by positivity
  refine barrier_core (k' := fun x => -F' x + ε * (lam - x) / k x) hk
    (fun x hx => (hode x hx).hasDerivWithinAt) ?_ h0
  intro x hx hkx
  have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  have hFx : -M ≤ -F' x := by have := (abs_le.1 (hF' x hxI)).2; linarith
  have hdx := hdrift x hxI
  set c := d / (2 * (M + 1)) with hcdef
  have e1 : ε * (lam - x) / k x = (lam - x) / c := by
    rw [hkx]; field_simp
  have e2 : d / c = 2 * (M + 1) := by rw [hcdef]; field_simp
  have e3 : d / c ≤ (lam - x) / c := div_le_div_of_nonneg_right hdx hc.le
  show 0 < -F' x + ε * (lam - x) / k x
  rw [e1]
  linarith

/-- **Exit gap.** Past the fold, if `y` is nondecreasing and `F` nonincreasing on `[a, λ]` and `y a > F a`,
then the gap satisfies `y x − F x ≥ F a − F (a + δ)` for all `x ∈ [a + δ, λ]`. -/
theorem exit_gap {F y : ℝ → ℝ} {a δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : a + δ ≤ lam)
    (hF : AntitoneOn F (Icc a lam)) (hy : MonotoneOn y (Icc a lam)) (hya : F a < y a) :
    ∀ x ∈ Icc (a + δ) lam, F a - F (a + δ) ≤ y x - F x := by
  intro x hx
  have hxa : x ∈ Icc a lam := ⟨by linarith [hx.1], hx.2⟩
  have hmem : a ∈ Icc a lam := ⟨le_rfl, by linarith⟩
  have h1 : y a ≤ y x := hy hmem hxa (by linarith [hx.1])
  have hmem2 : a + δ ∈ Icc a lam := ⟨by linarith, hlam⟩
  have h2 : F x ≤ F (a + δ) := hF hmem2 hxa hx.1
  linarith

/-! ### Sign facts for the height field `G(x, y) = ε q(x) / (y − F(x))`

Here `q` is the slow component (classical: `q(x) = λ − x`) and `k = y − F(x) > 0`. -/

/-- `∂_y G = −ε q / k²`. -/
theorem G_y_hasDerivAt (ε q c0 y : ℝ) (hk : y - c0 ≠ 0) :
    HasDerivAt (fun y => ε * q / (y - c0)) (-(ε * q) / (y - c0) ^ 2) y := by
  have h := ((hasDerivAt_id y).sub_const c0).inv hk
  have h2 := h.const_mul (ε * q)
  convert h2 using 1
  · funext z; simp [div_eq_mul_inv]
  · simp; ring

/-- `∂_yy G = 2 ε q / k³`. -/
theorem G_yy_hasDerivAt (ε q c0 y : ℝ) (hk : y - c0 ≠ 0) :
    HasDerivAt (fun y => -(ε * q) / (y - c0) ^ 2) (2 * ε * q / (y - c0) ^ 3) y := by
  have h := ((hasDerivAt_id y).sub_const c0)
  have h2 := (h.pow 2).inv (pow_ne_zero 2 hk)
  have h3 := h2.const_mul (-(ε * q))
  convert h3 using 1
  · funext z; simp [div_eq_mul_inv]
  · simp; field_simp

/-- With `ε > 0` and positive gap, `G_yy ≥ 0` exactly when the slow component `q ≥ 0`. -/
theorem G_yy_nonneg_iff {ε q k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    0 ≤ 2 * ε * q / k ^ 3 ↔ 0 ≤ q := by
  have hk3 : 0 < k ^ 3 := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, h'⟩)
    · nlinarith
    · exact absurd h' (not_le.2 hk3)
  · intro h; exact Or.inl ⟨by positivity, hk3.le⟩

/-- **Classical case:** `q = λ − x ≥ 0` on the passage gives `G_y ≤ 0` and `G_yy ≥ 0`
(upper contraction and favorable convexity). -/
theorem G_signs_classical {ε lam x k : ℝ} (hε : 0 < ε) (hk : 0 < k) (hx : x ≤ lam) :
    -(ε * (lam - x)) / k ^ 2 ≤ 0 ∧ 0 ≤ 2 * ε * (lam - x) / k ^ 3 := by
  have hq : 0 ≤ lam - x := by linarith
  refine ⟨?_, (G_yy_nonneg_iff hε hk).2 hq⟩
  have : 0 ≤ ε * (lam - x) / k ^ 2 := by positivity
  have e : -(ε * (lam - x)) / k ^ 2 = -(ε * (lam - x) / k ^ 2) := by ring
  rw [e]; linarith

/-- **Sign-changing slow component:** if `q < 0` somewhere on the passage (as in a Bogdanov–Takens-type
unfolding), then `G_yy < 0` there, so the convexity argument for `T'' ≥ 0` is unavailable. -/
theorem G_yy_neg_of_slow_neg {ε q k : ℝ} (hε : 0 < ε) (hk : 0 < k) (hq : q < 0) :
    2 * ε * q / k ^ 3 < 0 := by
  have hk3 : 0 < k ^ 3 := by positivity
  exact div_neg_of_neg_of_pos (by nlinarith) hk3

/-- **Non-vacuity.** The hypotheses of `gap_barrier` are satisfiable: with `F' = 0`, `λ = ε = 1`,
`M = 0`, `d = 1/2` on `[0, 1/2]`, the function `k = √(1 + 2x − x²)` solves `k' = ε (λ − x) / k`
and starts above `c ε = 1/4`, so the lemma applies and gives a genuine (here non-trivial) conclusion. -/
theorem gap_barrier_example :
    ∀ x ∈ Icc (0 : ℝ) (1 / 2), (1 / 2) / (2 * (0 + 1)) * 1 ≤ Real.sqrt (1 + 2 * x - x ^ 2) := by
  have hpos : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 < 1 + 2 * x - x ^ 2 := by
    intro x hx; nlinarith [hx.1, hx.2]
  refine gap_barrier (F' := fun _ => 0) (k := fun x => Real.sqrt (1 + 2 * x - x ^ 2))
    (M := 0) (d := 1 / 2) (lam := 1) (ε := 1) (a := 0) (b := 1 / 2)
    one_pos (by norm_num) le_rfl (by intro x _; simp) (by intro x hx; linarith [hx.2]) ?_ ?_ ?_
  · apply ContinuousOn.sqrt; fun_prop
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.le⟩
    have hu := hpos x hx'
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x - x ^ 2) (2 - 2 * x) x := by
      have := ((hasDerivAt_id x).const_mul 2).const_add 1 |>.sub (hasDerivAt_pow 2 x)
      refine this.congr_deriv ?_
      norm_num
    have h2 := h1.sqrt hu.ne'
    convert h2 using 1
    field_simp
    ring
  · norm_num

end Lie5
