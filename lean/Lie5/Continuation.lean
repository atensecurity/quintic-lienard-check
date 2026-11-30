import Lie5.Barrier

/-!
# Continuation: a positive-gap solution of the graph equation exists on the whole passage

Left appendix, "Complete upper continuation": the barrier `k ≥ c_a ε` and the bound `|y_x| ≤ R_a / c_a` "exclude
finite graph escape" so the positive-gap solution continues over all of `[χ, b]`. Mathlib has no
maximal-solution / blow-up theorem, so the continuation argument is made rigorous by **truncation**:

1. replace `1/k` by `1/max(k, c ε / 2)`; the truncated field is bounded and globally Lipschitz in `k`,
   so Picard–Lindelöf (Mathlib) gives a solution on all of `[χ, b]`;
2. the barrier principle (`barrier_core`) shows that solution stays `≥ c ε`, so the truncation is never
   active: it solves the *original* equation `k' = −F'(x) + ε (λ − x) / k` with positive gap throughout.

Result: `gap_graph_exists`. Also gives the a priori bound `|k(x) − k(χ)| ≤ (M + R/c)(x − χ)`
(no escape to infinity). Fully proved (no `sorry`).
-/

open Set Filter Topology NNReal

namespace Lie5

/-- At the barrier level `k = c ε` the graph-equation slope is positive: `≥ M + 2`. -/
theorem barrier_slope_pos {Fx lam x M d ε : ℝ} (hε : 0 < ε) (hd : 0 < d) (hM : 0 ≤ M)
    (hF : |Fx| ≤ M) (hdx : d ≤ lam - x) :
    0 < -Fx + ε * (lam - x) / (d / (2 * (M + 1)) * ε) := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  have hc : 0 < d / (2 * (M + 1)) := by positivity
  set c := d / (2 * (M + 1)) with hcdef
  have e1 : ε * (lam - x) / (c * ε) = (lam - x) / c := by field_simp
  have e2 : d / c = 2 * (M + 1) := by rw [hcdef]; field_simp
  have e3 : d / c ≤ (lam - x) / c := div_le_div_of_nonneg_right hdx hc.le
  have hFx : -M ≤ -Fx := by have := (abs_le.1 hF).2; linarith
  rw [e1]; linarith

/-- **Continuation of the graph solution.** Let `ε > 0`, and on `[χ, b]` let `F'` be continuous with
`|F'| ≤ M`, and `d ≤ λ − x ≤ R`. If the initial gap `k₀ ≥ c ε` with `c = d / (2 (M + 1))`, there is a
solution `k` of `k' = −F'(x) + ε (λ − x) / k` on all of `[χ, b]` with `k(χ) = k₀`, `k ≥ c ε` throughout (so
the gap stays positive, with no finite escape), and `|k(x) − k₀| ≤ (M + R/c)(x − χ)`. -/
theorem gap_graph_exists {F' : ℝ → ℝ} {M R d lam ε χ b k₀ : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hM : 0 ≤ M) (hχb : χ ≤ b) (hF'c : ContinuousOn F' (Icc χ b))
    (hF' : ∀ x ∈ Icc χ b, |F' x| ≤ M) (hdrift : ∀ x ∈ Icc χ b, d ≤ lam - x)
    (hR : ∀ x ∈ Icc χ b, lam - x ≤ R) (h0 : d / (2 * (M + 1)) * ε ≤ k₀) :
    ∃ k : ℝ → ℝ, k χ = k₀ ∧ (∀ x ∈ Icc χ b, d / (2 * (M + 1)) * ε ≤ k x) ∧
      (∀ x ∈ Icc χ b, HasDerivWithinAt k (-F' x + ε * (lam - x) / k x) (Icc χ b) x) ∧
      (∀ x ∈ Icc χ b, |k x - k₀| ≤ (M + R / (d / (2 * (M + 1)))) * (x - χ)) := by
  have hM1 : 0 < 2 * (M + 1) := by positivity
  set c := d / (2 * (M + 1)) with hcdef
  have hc : 0 < c := by positivity
  set m := c * ε / 2 with hm
  have hmpos : 0 < m := by positivity
  have hRpos : 0 < R := by
    have := hdrift χ ⟨le_rfl, hχb⟩; have := hR χ ⟨le_rfl, hχb⟩; linarith
  -- the truncated vector field
  set v : ℝ → ℝ → ℝ := fun x k => -F' x + ε * (lam - x) / max k m with hv
  have hmaxpos : ∀ k : ℝ, 0 < max k m := fun k => lt_of_lt_of_le hmpos (le_max_right _ _)
  have hvbound : ∀ x ∈ Icc χ b, ∀ k : ℝ, |v x k| ≤ M + ε * R / m := by
    intro x hx k
    have h1 : |ε * (lam - x) / max k m| ≤ ε * R / m := by
      have hxd := hdrift x hx
      have hxR := hR x hx
      have hpos : 0 < lam - x := by linarith
      rw [abs_of_nonneg (by positivity)]
      calc ε * (lam - x) / max k m ≤ ε * (lam - x) / m := by
            apply div_le_div_of_nonneg_left (by positivity) hmpos (le_max_right _ _)
        _ ≤ ε * R / m := by
            apply div_le_div_of_nonneg_right _ hmpos.le
            exact mul_le_mul_of_nonneg_left hxR hε.le
    calc |v x k| ≤ |-F' x| + |ε * (lam - x) / max k m| := abs_add_le _ _
      _ ≤ M + ε * R / m := by rw [abs_neg]; exact add_le_add (hF' x hx) h1
  have hvlip : ∀ x ∈ Icc χ b, ∀ k k' : ℝ, |v x k - v x k'| ≤ (ε * R / m ^ 2) * |k - k'| := by
    intro x hx k k'
    have hxd := hdrift x hx
    have hxR := hR x hx
    have hpos : 0 < lam - x := by linarith
    have hu := hmaxpos k
    have hu' := hmaxpos k'
    have hmu : m ≤ max k m := le_max_right _ _
    have hmu' : m ≤ max k' m := le_max_right _ _
    have hdiff : |max k m - max k' m| ≤ |k - k'| := abs_max_sub_max_le_abs k k' m
    have e : v x k - v x k' = ε * (lam - x) * (max k' m - max k m) / (max k m * max k' m) := by
      simp only [hv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hε hpos), abs_of_pos (mul_pos hu hu'),
      div_le_iff₀ (mul_pos hu hu')]
    have hsw : |max k' m - max k m| ≤ |k - k'| := by rw [abs_sub_comm]; exact hdiff
    have hprod : m ^ 2 ≤ max k m * max k' m := by nlinarith
    have hA : 0 ≤ ε * R / m ^ 2 := by positivity
    calc ε * (lam - x) * |max k' m - max k m|
        ≤ ε * R * |k - k'| := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hxR hε.le) hsw (abs_nonneg _)
          positivity
      _ = (ε * R / m ^ 2) * m ^ 2 * |k - k'| := by field_simp
      _ ≤ (ε * R / m ^ 2) * (max k m * max k' m) * |k - k'| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hprod hA
      _ = (ε * R / m ^ 2) * |k - k'| * (max k m * max k' m) := by ring
  -- Picard–Lindelöf data
  have hL0 : 0 ≤ M + ε * R / m := by positivity
  have hK0 : 0 ≤ ε * R / m ^ 2 := by positivity
  let L : ℝ≥0 := ⟨M + ε * R / m, hL0⟩
  let K : ℝ≥0 := ⟨ε * R / m ^ 2, hK0⟩
  let B : ℝ≥0 := ⟨b - χ, by linarith⟩
  let t₀ : Icc χ b := ⟨χ, le_rfl, hχb⟩
  have hPL : IsPicardLindelof v t₀ k₀ (L * B) 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro k _ k' _
      rw [Real.dist_eq, Real.dist_eq]
      exact hvlip t ht k k'
    · intro k _
      have : ContinuousOn (fun x => ε * (lam - x) / max k m) (Icc χ b) := by
        apply ContinuousOn.div_const
        exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      exact hF'c.neg.add this
    · intro t ht k _
      rw [Real.norm_eq_abs]; exact hvbound t ht k
    · have hmax : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - χ) = b - χ := by
        show max (b - χ) (χ - χ) = b - χ
        rw [sub_self]; exact max_eq_left (by linarith)
      rw [hmax, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      exact le_refl _
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hαχ : α χ = k₀ := hα0
  -- continuity and right-derivatives for the barrier principle
  have hcont : ContinuousOn α (Icc χ b) := fun x hx => (hαd x hx).continuousWithinAt
  have hbar := barrier_core (k := α) (k' := fun x => v x (α x)) (a := χ) (b := b) (β := c * ε) hcont
    (fun x hx => by
      have hxI : x ∈ Icc χ b := ⟨hx.1, hx.2.le⟩
      refine (hαd x hxI).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
    (fun x hx hxk => by
      have hxI : x ∈ Icc χ b := ⟨hx.1, hx.2.le⟩
      have hm_le : m ≤ α x := by rw [hxk, hm]; nlinarith [mul_pos hc hε]
      have hmx : max (α x) m = α x := max_eq_left hm_le
      show 0 < -F' x + ε * (lam - x) / max (α x) m
      rw [hmx, hxk]
      exact barrier_slope_pos hε hd hM (hF' x hxI) (hdrift x hxI))
    (by rw [hαχ]; exact h0)
  have hge : ∀ x ∈ Icc χ b, c * ε ≤ α x := hbar
  have hmge : ∀ x ∈ Icc χ b, max (α x) m = α x := fun x hx =>
    max_eq_left (by have := hge x hx; nlinarith [mul_pos hc hε])
  have hder : ∀ x ∈ Icc χ b,
      HasDerivWithinAt α (-F' x + ε * (lam - x) / α x) (Icc χ b) x := by
    intro x hx
    have := hαd x hx
    simp only [hv, hmge x hx] at this
    exact this
  refine ⟨α, hαχ, hge, hder, ?_⟩
  -- a priori bound: |α'| ≤ M + R / c
  have hbd : ∀ x ∈ Icc χ b, ‖(-F' x + ε * (lam - x) / α x)‖ ≤ M + R / c := by
    intro x hx
    have hxd := hdrift x hx
    have hxR := hR x hx
    have hpos : 0 < lam - x := by linarith
    have hαx : c * ε ≤ α x := hge x hx
    have h1 : |ε * (lam - x) / α x| ≤ R / c := by
      rw [abs_of_nonneg (by have : 0 < α x := lt_of_lt_of_le (by positivity) hαx; positivity)]
      have hαpos : 0 < α x := lt_of_lt_of_le (by positivity) hαx
      calc ε * (lam - x) / α x ≤ ε * (lam - x) / (c * ε) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hαx
        _ = (lam - x) / c := by field_simp
        _ ≤ R / c := div_le_div_of_nonneg_right hxR hc.le
    rw [Real.norm_eq_abs]
    calc |-F' x + ε * (lam - x) / α x| ≤ |-F' x| + |ε * (lam - x) / α x| := abs_add_le _ _
      _ ≤ M + R / c := by rw [abs_neg]; exact add_le_add (hF' x hx) h1
  intro x hx
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := α)
    (f' := fun x => -F' x + ε * (lam - x) / α x) hder hbd (convex_Icc χ b)
    (⟨le_rfl, hχb⟩ : χ ∈ Icc χ b) hx
  rw [hαχ, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - χ)] at this
  exact this

end Lie5
