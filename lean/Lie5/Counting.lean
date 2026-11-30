module

public import Mathlib


/-!
# The two-cycle counting step (manuscript §5)

The logical core of "at most two periodic orbits", isolated from all analysis of the Liénard flow. On the
matching interval put `D(u) = h_R(u) − h_L(ψ(u))` and `r(u) = log(α/p) − log(β/n)∘ψ`. The manuscript shows

* `D' = (β p / n)(e^r − 1)`, so the zeros of `D'` are exactly the zeros of `r`;
* `r' < 0` at every zero of `r` (domination estimates; the analytic input);

and concludes:

1. `downcrossing`   — a differentiable function whose derivative is negative at every zero has **at most one zero**;
2. `zero_count_of_deriv_subsingleton` — Rolle: if `D'` has at most one zero then `D` has **at most two**;
3. `D_deriv_identity` — the algebra `α − β p / n = (β p / n)(e^r − 1)`;
4. `at_most_two_zeros` — the combination.

Only the *counting logic* is formalized. The correspondence between zeros of `D` and periodic orbits, and the
estimates giving `r' < 0` at zeros of `r`, are not. Fully proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Lie5

/-- A negative derivative at a zero makes the function positive just to the left of it. -/
theorem eventually_pos_left {f : ℝ → ℝ} {c d : ℝ} (h : HasDerivAt f d c) (hd : d < 0)
    (hc : f c = 0) : ∀ᶠ t in 𝓝[<] c, 0 < f t := by
  have h1 : ∀ᶠ t in 𝓝[≠] c, slope f c t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hd)
  have h2 : ∀ᶠ t in 𝓝[<] c, slope f c t < 0 := h1.filter_mono (nhdsLT_le_nhdsNE c)
  filter_upwards [h2, self_mem_nhdsWithin] with t ht htlt
  rw [slope_def_field, hc, sub_zero] at ht
  have hlt : t - c < 0 := sub_neg.2 htlt
  rcases div_neg_iff.1 ht with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · linarith

/-- A negative derivative at a zero makes the function negative just to the right of it. -/
theorem eventually_neg_right {f : ℝ → ℝ} {c d : ℝ} (h : HasDerivAt f d c) (hd : d < 0)
    (hc : f c = 0) : ∀ᶠ t in 𝓝[>] c, f t < 0 := by
  have h1 : ∀ᶠ t in 𝓝[≠] c, slope f c t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hd)
  have h2 : ∀ᶠ t in 𝓝[>] c, slope f c t < 0 := h1.filter_mono (nhdsGT_le_nhdsNE c)
  filter_upwards [h2, self_mem_nhdsWithin] with t ht htgt
  rw [slope_def_field, hc, sub_zero] at ht
  have hpos : 0 < t - c := sub_pos.2 htgt
  rcases div_neg_iff.1 ht with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · exact h1

private theorem downcrossing_lt {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ I, f x = 0 → f' x < 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (fa : f a = 0) (fb : f b = 0) : False := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hcont : ContinuousOn f (Icc a b) :=
    fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
  -- a point `x` just right of `a` where `f < 0`
  have e1 := eventually_neg_right (hf a ha) (hneg a ha fa) fa
  obtain ⟨x, hxneg, hxIoo⟩ := (e1.and (Ioo_mem_nhdsGT hab)).exists
  -- a point `y` between `x` and `b` where `f > 0`
  have e2 := eventually_pos_left (hf b hb) (hneg b hb fb) fb
  obtain ⟨y, hypos, hyIoo⟩ := (e2.and (Ioo_mem_nhdsLT hxIoo.2)).exists
  have hxy : x < y := hyIoo.1
  have hsubxy : Icc x y ⊆ Icc a b := Icc_subset_Icc hxIoo.1.le hyIoo.2.le
  have hc2 : ContinuousOn f (Icc x y) := hcont.mono hsubxy
  -- the first zero `c` in `[x, y]`
  set Z : Set ℝ := Icc x y ∩ f ⁻¹' {0} with hZ
  have hZc : IsClosed Z := hc2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy.le hc2 ⟨hxneg.le, hypos.le⟩
    exact ⟨z, hz, hz0⟩
  have hZcpt : IsCompact Z := isCompact_Icc.of_isClosed_subset hZc inter_subset_left
  have hcZ : sInf Z ∈ Z := hZcpt.sInf_mem hZne
  have hcle : ∀ z ∈ Z, sInf Z ≤ z := fun z hz => csInf_le hZcpt.bddBelow hz
  set c := sInf Z with hc
  have hfc : f c = 0 := hcZ.2
  have hxc : x < c := lt_of_le_of_ne hcZ.1.1 (fun h => by rw [← h] at hfc; linarith)
  -- `f < 0` on `[x, c)`
  have hnegc : ∀ t ∈ Ico x c, f t < 0 := by
    intro t ht
    by_contra hnn
    have hnn' : 0 ≤ f t := not_lt.1 hnn
    have htle : t ≤ y := by linarith [ht.2, hcZ.1.2]
    have hct : ContinuousOn f (Icc x t) := hc2.mono (Icc_subset_Icc le_rfl htle)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc ht.1 hct ⟨hxneg.le, hnn'⟩
    have hzZ : z ∈ Z := ⟨⟨hz.1, hz.2.trans htle⟩, hz0⟩
    have := hcle z hzZ
    linarith [hz.2, ht.2]
  -- but a negative derivative at `c` forces `f > 0` just to its left
  have hcI : c ∈ I := hsub (hsubxy hcZ.1)
  have e3 := eventually_pos_left (hf c hcI) (hneg c hcI hfc) hfc
  obtain ⟨t, htpos, htIoo⟩ := (e3.and (Ioo_mem_nhdsLT hxc)).exists
  have := hnegc t ⟨htIoo.1.le, htIoo.2⟩
  linarith

/-- **Downcrossing lemma.** A differentiable function whose derivative is negative at every zero has at most
one zero on an interval. -/
theorem downcrossing {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ I, f x = 0 → f' x < 0) :
    {x ∈ I | f x = 0}.Subsingleton := by
  intro a ha b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact downcrossing_lt hI hf hneg ha.1 hb.1 h ha.2 hb.2
  · exact downcrossing_lt hI hf hneg hb.1 ha.1 h hb.2 ha.2

/-- **Rolle count.** If `D'` has at most one zero on an interval then `D` has at most two. -/
theorem zero_count_of_deriv_subsingleton {I : Set ℝ} (hI : I.OrdConnected) {D D' : ℝ → ℝ}
    (hD : ∀ x ∈ I, HasDerivAt D (D' x) x) (h : {x ∈ I | D' x = 0}.Subsingleton) :
    {x ∈ I | D x = 0}.encard ≤ 2 := by
  have no3 : ∀ a b c, a ∈ I → b ∈ I → c ∈ I → D a = 0 → D b = 0 → D c = 0 →
      a < b → b < c → False := by
    intro a b c ha hb hc da db dc hab hbc
    have hsub1 : Icc a b ⊆ I := hI.out ha hb
    have hsub2 : Icc b c ⊆ I := hI.out hb hc
    obtain ⟨p, hp, hp0⟩ := exists_hasDerivAt_eq_zero hab
      (fun x hx => (hD x (hsub1 hx)).continuousAt.continuousWithinAt) (by rw [da, db])
      (fun x hx => hD x (hsub1 (Ioo_subset_Icc_self hx)))
    obtain ⟨q, hq, hq0⟩ := exists_hasDerivAt_eq_zero hbc
      (fun x hx => (hD x (hsub2 hx)).continuousAt.continuousWithinAt) (by rw [db, dc])
      (fun x hx => hD x (hsub2 (Ioo_subset_Icc_self hx)))
    have hpq : p = q := h ⟨hsub1 (Ioo_subset_Icc_self hp), hp0⟩ ⟨hsub2 (Ioo_subset_Icc_self hq), hq0⟩
    linarith [hp.2, hq.1]
  by_contra hlt
  rw [not_le] at hlt
  set Z : Set ℝ := {x ∈ I | D x = 0} with hZ
  have h3 : ∃ a b c, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    by_cases hfin : Z.Finite
    · have h2 : 2 < Z.ncard := by
        have := hfin.cast_ncard_eq
        rw [← this] at hlt
        exact_mod_cast hlt
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).1 h2
      exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    · obtain ⟨t, hts, htcard⟩ := Set.Infinite.exists_subset_card_eq hfin 3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htcard
      exact ⟨a, b, c, hts (by simp), hts (by simp), hts (by simp), hab, hac, hbc⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h3
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3 <;>
    first
    | exact no3 a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 (by linarith) (by linarith)
    | exact no3 a c b ha.1 hc.1 hb.1 ha.2 hc.2 hb.2 (by linarith) (by linarith)
    | exact no3 b a c hb.1 ha.1 hc.1 hb.2 ha.2 hc.2 (by linarith) (by linarith)
    | exact no3 b c a hb.1 hc.1 ha.1 hb.2 hc.2 ha.2 (by linarith) (by linarith)
    | exact no3 c a b hc.1 ha.1 hb.1 hc.2 ha.2 hb.2 (by linarith) (by linarith)
    | exact no3 c b a hc.1 hb.1 ha.1 hc.2 hb.2 ha.2 (by linarith) (by linarith)

/-- The identity behind `D' = (β p / n)(e^r − 1)`: for positive `α, p, β, n` and
`r = log(α/p) − log(β/n)`, `α − β p / n = (β p / n)(e^r − 1)`. -/
theorem D_deriv_identity {α p β n : ℝ} (hα : 0 < α) (hp : 0 < p) (hβ : 0 < β) (hn : 0 < n) :
    α - β * p / n = (β * p / n) * (Real.exp (Real.log (α / p) - Real.log (β / n)) - 1) := by
  rw [Real.exp_sub, Real.exp_log (div_pos hα hp), Real.exp_log (div_pos hβ hn)]
  field_simp

/-- **The two-cycle count.** On an interval, let `D' = P (e^r − 1)` with `P > 0`, and suppose `r' < 0` at every
zero of `r`. Then `D` has at most two zeros. -/
theorem at_most_two_zeros {I : Set ℝ} (hI : I.OrdConnected) {D P r r' : ℝ → ℝ}
    (hD : ∀ x ∈ I, HasDerivAt D (P x * (Real.exp (r x) - 1)) x) (hP : ∀ x ∈ I, 0 < P x)
    (hr : ∀ x ∈ I, HasDerivAt r (r' x) x) (hneg : ∀ x ∈ I, r x = 0 → r' x < 0) :
    {x ∈ I | D x = 0}.encard ≤ 2 := by
  have hsub := downcrossing hI hr hneg
  have hzero : ∀ x ∈ I, P x * (Real.exp (r x) - 1) = 0 → r x = 0 := by
    intro x hx h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (hP x hx).ne'
    · have : Real.exp (r x) = 1 := by linarith
      exact Real.exp_eq_one_iff (r x) |>.1 this
  refine zero_count_of_deriv_subsingleton hI hD ?_
  intro x hx y hy
  exact hsub ⟨hx.1, hzero x hx.1 hx.2⟩ ⟨hy.1, hzero y hy.1 hy.2⟩

end Lie5
