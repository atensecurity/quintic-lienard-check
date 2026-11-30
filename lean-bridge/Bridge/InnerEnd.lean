import OAI.Analysis.LienardCycles.Main

/-!
# The inner end of the matching domain (work in progress)

Lemmas towards `MatchingNotIdenticallyZero`. They use the scalar-arch definitions of
`OAI.Analysis.LienardCycles` (OpenAI, Apache-2.0): an arch is a solution `u(y)` of `u' = φ(u) − y` (here `u = x²/2`),
with `u = h` at the two endpoints `lower φ h t < upper φ h t` and peak value `t`.

* `lower_gain`: a quantitative lower bound for the growth of an arch below the level of `φ`.
* `lower_endpoint_right_limit`: if the lower axis endpoint at peak `t₁` is degenerate (not below `G(0)`), then the
  lower axis endpoints at peaks `t > t₁` tend to `G(0)` as `t ↓ t₁`: there is no jump.
-/

open Set Filter Topology

namespace Lie5Bridge

open OAI OAI.QuinticLienard OAI.QuinticLienard.ScalarArcs OAI.QuinticLienard.AxisFlow
  OAI.QuinticLienard.ScaledProfile

/-- On the lower side of an arch, where `u' = φ(u) − y ≥ η`, the arch climbs at rate at least `η`. -/
lemma lower_gain {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) {h k t m η y0 y1 : ℝ}
    (hh : 0 < h) (hhk : h < k) (hkt : k < t)
    (h0 : lower φ h t ≤ y0) (h01 : y0 ≤ y1) (h1 : y1 ≤ lower φ k t)
    (hm : ∀ x ∈ Icc h k, m ≤ φ x) (hy : y1 ≤ m - η) :
    η * (y1 - y0) ≤ k - h := by
  have hu := chosen_arch (positive_arch_exists hφ hh (hhk.trans hkt))
  obtain ⟨a', b', ha, hb, hab⟩ := hu.subarch_positive hφ hh hhk hkt
  have hl : lower φ k t = a' := (canonical_of_positive_arch hab hφ (hh.trans hhk) hkt).1
  rw [hl] at h1
  set u := archFunction φ h t
  set a := lower φ h t
  set b := upper φ h t
  have hpk : a' < φ t := hab.lower_lt_peak
  have hmem : ∀ y ∈ Icc y0 y1, y ∈ Icc a b ∧ h ≤ u y ∧ u y ≤ k := by
    intro y hy
    have hyab : y ∈ Icc a b :=
      ⟨h0.trans hy.1, (hy.2.trans h1).trans ((hpk.trans hu.peak_lt_upper).le)⟩
    refine ⟨hyab, (hu.range_mem y hyab).1, ?_⟩
    have := hu.inc.monotoneOn (a := y) (b := a') ⟨hyab.1, (hy.2.trans h1).trans hpk.le⟩
      ⟨ha.le, hpk.le⟩ (hy.2.trans h1)
    rwa [hab.lower] at this
  have hder : ∀ y ∈ Icc y0 y1, HasDerivAt u (φ (u y) - y) y := fun y hy => hu.equation y (hmem y hy).1
  have key := (convex_Icc y0 y1).mul_sub_le_image_sub_of_le_deriv (f := u) (C := η)
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hder y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      have hy' := interior_subset hy
      rw [(hder y hy').deriv]
      have := hm (u y) ⟨(hmem y hy').2.1, (hmem y hy').2.2⟩
      linarith [hy'.2])
    y0 (left_mem_Icc.2 h01) y1 (right_mem_Icc.2 h01) h01
  have e0 := (hmem y0 (left_mem_Icc.2 h01)).2.1
  have e1 := (hmem y1 (right_mem_Icc.2 h01)).2.2
  linarith

/-- **No jump at a degenerate lower endpoint.** If the lower axis endpoint at peak `t₁` is not below `G(0)`, then
for every level `L < G(0)` the lower axis endpoints at peaks slightly above `t₁` are above `L`. -/
theorem lower_endpoint_right_limit (a : Fin 6 → ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hdeg : poly a 0 ≤ axisEndpoint a false t₁) {L : ℝ} (hL : L < poly a 0) :
    ∃ t, t₁ < t ∧ L < axisEndpoint a false t := by
  by_contra hcon
  push Not at hcon
  set G₀ := poly a 0 with hG
  set δ := G₀ - L with hδ
  have hδpos : 0 < δ := sub_pos.2 hL
  have hφ := φ_smooth a
  have hφc := φ_continuous a
  have hφ0 : φ a 0 = G₀ := by simp [φ, root, hG]
  -- a base level `k` below which `φ ≥ G₀ − δ/4`
  obtain ⟨k₀, hk₀, hk₀φ⟩ : ∃ k₀ > 0, ∀ x, |x| < k₀ → G₀ - δ / 4 < φ a x := by
    have := hφc.continuousAt (x := 0)
    have hev := this.eventually (eventually_gt_nhds (show G₀ - δ / 4 < φ a 0 by rw [hφ0]; linarith))
    obtain ⟨k₀, hk₀, hb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨k₀, hk₀, fun x hx => hb (by simpa [Real.dist_eq] using hx)⟩
  set k := min (min (k₀ / 2) (t₁ / 2)) (δ ^ 2 / 32) with hk
  have hkpos : 0 < k := by positivity
  have hkk₀ : k < k₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hkt₁ : k < t₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hkδ : k ≤ δ ^ 2 / 32 := min_le_right _ _
  -- at peak `t₁` the endpoint at base `k` is at least `G₀`
  have hlow₁ : G₀ ≤ lower (φ a) k t₁ := by
    have hbd := (axis_bounded hφ hφc.continuousOn ht₁).1
    have : axisLower (φ a) t₁ ≤ lower (φ a) k t₁ := csInf_le hbd ⟨k, ⟨hkpos, hkt₁⟩, rfl⟩
    have h2 : axisEndpoint a false t₁ = axisLower (φ a) t₁ := by simp [axisEndpoint]
    linarith [h2 ▸ hdeg]
  -- continuity in the peak at positive base
  set x := root k with hx
  have hxpos : 0 < x := root_pos hkpos
  have hx2 : x ^ 2 / 2 = k := by rw [hx, root_sq hkpos.le]; ring
  have hcont : ContinuousAt (fun t => lower (φ a) k t) t₁ := by
    have hb := (branch_analytic a false hxpos (by rw [hx2]; exact hkt₁)).continuousAt
    have hc : ContinuousAt (fun t : ℝ => (t, x)) t₁ := by fun_prop
    have := ContinuousAt.comp (f := fun t : ℝ => (t, x)) (g := branch a false) hb hc
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp [branch, endpoint, hx2]
  have hev : ∀ᶠ t in 𝓝 t₁, G₀ - δ / 2 < lower (φ a) k t :=
    hcont.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨t, ht, htgt⟩ : ∃ t, G₀ - δ / 2 < lower (φ a) k t ∧ t₁ < t := by
    have h2 : ∀ᶠ t in 𝓝[>] t₁, G₀ - δ / 2 < lower (φ a) k t := hev.filter_mono nhdsWithin_le_nhds
    exact (h2.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht₁.trans htgt
  have hax : axisLower (φ a) t ≤ L := by
    have := hcon t htgt
    simpa [axisEndpoint] using this
  -- a small base `h` with endpoint below `L + δ/8`
  have hlim := lower_axis_tendsto hφ hφc.continuousOn ht0
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), lower (φ a) h t < L + δ / 8 :=
    hlim.eventually (eventually_lt_nhds (by linarith))
  have hev3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < k := (eventually_lt_nhds hkpos).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, ⟨hh1, hh2⟩, hh0⟩ := ((hev2.and hev3).and self_mem_nhdsWithin).exists
  have hh0' : 0 < h := hh0
  have key := lower_gain (φ := φ a) hφ (m := G₀ - δ / 4) (η := δ / 4) (y0 := L + δ / 8) (y1 := G₀ - δ / 2)
    hh0' hh2 (hkt₁.trans htgt) hh1.le (by linarith) ht.le
    (fun x hx => (hk₀φ x (by rw [abs_of_pos (hh0'.trans_le hx.1)]; exact lt_of_le_of_lt hx.2 hkk₀)).le)
    (by linarith)
  have e : δ / 4 * (G₀ - δ / 2 - (L + δ / 8)) = 3 * δ ^ 2 / 32 := by rw [hδ]; ring
  rw [e] at key
  nlinarith [sq_nonneg δ]

/-- **Barrier principle** (as in `Lie5.barrier_core` of the main package). -/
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

/-- **Steep profiles give degenerate arches.** If `φ(v) > G₀ + 2√(2v)` for `v ∈ [h, t]` (in the plane:
`G(x) − G(0) > 2x`, an attracting node), then the lower endpoint of the arch with base `h` and peak `t` is not below
`G₀`: the parabola `u = (y − G₀)²/2` (the line `y = G₀ + x`) is a barrier. -/
theorem lower_ge_of_steep {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) {h t G₀ : ℝ} (hh : 0 < h) (hht : h < t)
    (hst : ∀ v ∈ Icc h t, G₀ + 2 * Real.sqrt (2 * v) < φ v) : G₀ ≤ lower φ h t := by
  have hu := chosen_arch (positive_arch_exists hφ hh hht)
  set u := archFunction φ h t
  set a := lower φ h t
  set b := upper φ h t
  have hap : a < φ t := hu.lower_lt_peak
  have ht0 : 0 < t := hh.trans hht
  have hpk : G₀ + 2 * Real.sqrt (2 * t) < φ t := hst t ⟨hht.le, le_rfl⟩
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hsqpos : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.2 (by positivity)
  let k : ℝ → ℝ := fun s => (φ t - s - G₀) ^ 2 / 2 - u (φ t - s)
  let k' : ℝ → ℝ := fun s => (φ (u (φ t - s)) - (φ t - s)) - (φ t - s - G₀)
  have hyab : ∀ s ∈ Icc 0 (φ t - a), φ t - s ∈ Icc a b := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1, hu.peak_lt_upper]⟩
  have hder : ∀ s ∈ Icc 0 (φ t - a), HasDerivAt k (k' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => φ t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (φ t)
    have h2 := (hu.equation _ (hyab s hs)).comp s h1
    have h3 := ((h1.sub_const G₀).pow 2).div_const 2
    have := h3.sub h2
    refine this.congr_deriv ?_
    simp only [k', Pi.pow_apply]
    ring
  have hkc : ContinuousOn k (Icc 0 (φ t - a)) := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hbar := barrier_core (k := k) (k' := k') (β := 0) hkc
    (fun s hs => (hder s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs hks => by
      have hs' : s ∈ Icc 0 (φ t - a) := ⟨hs.1, hs.2.le⟩
      obtain ⟨hlo, hhi⟩ := hu.range_mem _ (hyab s hs')
      set v := u (φ t - s)
      have hv := hst v ⟨hlo, hhi⟩
      have hvpos : 0 < v := hh.trans_le hlo
      have hsv : Real.sqrt (2 * v) ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
      have hk0 : (φ t - s - G₀) ^ 2 = 2 * v := by
        have : (φ t - s - G₀) ^ 2 / 2 - v = 0 := hks
        linarith
      have habs : φ t - s - G₀ ≤ Real.sqrt (2 * v) := by
        have := Real.sqrt_nonneg (2 * v)
        nlinarith [sq_nonneg (φ t - s - G₀ - Real.sqrt (2 * v))]
      show 0 < (φ v - (φ t - s)) - (φ t - s - G₀)
      linarith)
    (by
      show (0 : ℝ) ≤ (φ t - 0 - G₀) ^ 2 / 2 - u (φ t - 0)
      simp only [sub_zero]
      rw [hu.peak]
      nlinarith)
  by_contra hlt
  push Not at hlt
  have hs : φ t - G₀ ∈ Icc 0 (φ t - a) := ⟨by linarith, by linarith⟩
  have := hbar _ hs
  have hval : k (φ t - G₀) = -u G₀ := by simp [k]
  rw [hval] at this
  have hu0 := (hu.range_mem G₀ (by simpa using hyab _ hs)).1
  linarith

/-! ### One side of the matching: quintics that are steep at the origin -/

/-- `c` is steep up to height `T₀`: `G(x) − G(0) > 2x` for `0 < x ≤ √(2T₀)` (an attracting node at the origin of
`x' = y − G(x)`, `y' = −x`), written in the height variable `v = x²/2`. -/
def Steep (c : Fin 6 → ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧ ∀ v ∈ Ioc 0 T₀, poly c 0 + 2 * Real.sqrt (2 * v) < φ c v

lemma Steep.lower_ge {c : Fin 6 → ℝ} {T₀ t : ℝ} (hc : Steep c T₀) (ht : 0 < t) (htT : t ≤ T₀) :
    poly c 0 ≤ axisEndpoint c false t := by
  have hlim := lower_axis_tendsto (φ_smooth c) (φ_continuous c).continuousOn ht
  have e : axisEndpoint c false t = axisLower (φ c) t := by simp [axisEndpoint]
  rw [e]
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with h hh hht
  exact lower_ge_of_steep (φ_smooth c) hh hht (fun v hv => hc.2 v ⟨lt_of_lt_of_le hh hv.1, hv.2.trans htT⟩)

lemma Steep.upper_gt {c : Fin 6 → ℝ} {T₀ t : ℝ} (hc : Steep c T₀) (ht : 0 < t) (htT : t ≤ T₀) :
    poly c 0 < axisEndpoint c true t := by
  have e : axisEndpoint c true t = axisUpper (φ c) t := by simp [axisEndpoint]
  rw [e]
  have hh : 0 < t / 2 := by positivity
  have hht : t / 2 < t := by linarith
  have hu := chosen_arch (positive_arch_exists (φ_smooth c) hh hht)
  have h1 : upper (φ c) (t / 2) t ≤ axisUpper (φ c) t :=
    le_csSup (axis_bounded (φ_smooth c) (φ_continuous c).continuousOn ht).2 ⟨t / 2, ⟨hh, hht⟩, rfl⟩
  have h2 := hc.2 t ⟨ht, htT⟩
  have h3 := Real.sqrt_nonneg (2 * t)
  linarith [hu.peak_lt_upper]

/-- Transverse peaks of a steep quintic lie above `T₀`. -/
lemma Steep.lt_of_transverse {c : Fin 6 → ℝ} {T₀ t : ℝ} (hc : Steep c T₀) (ht : t ∈ transversePeaks c) :
    T₀ < t := by
  by_contra hle
  push Not at hle
  exact absurd (hc.lower_ge ht.1 hle) (not_le.2 ht.2.1)

/-- **The upper endpoint stays away from `G(0)`**: `r + M ≥ d > 0` on all admissible widths. -/
lemma Steep.upper_gap {c : Fin 6 → ℝ} {T₀ : ℝ} (hc : Steep c T₀) :
    ∃ d > 0, ∀ r ∈ axisWidths c, d ≤ axisM c r + r := by
  refine ⟨axisEndpoint c true T₀ - poly c 0, sub_pos.2 (hc.upper_gt hc.1 le_rfl), fun r hr => ?_⟩
  have hp := (axisPeak_spec c hr).1
  have hT := (hc.lt_of_transverse hp).le
  have h1 := (axis_peak_order c hc.1 hT).2
  have h2 := (axisPeak_endpoints hr).2
  linarith

/-- **The lower endpoint degenerates at the inner end**: `r − M` is arbitrarily small on small admissible widths. -/
lemma Steep.lower_degenerate {c : Fin 6 → ℝ} {T₀ : ℝ} (hc : Steep c T₀) (hne : (axisWidths c).Nonempty)
    {η : ℝ} (hη : 0 < η) : ∃ ρ ∈ axisWidths c, ∀ r ∈ axisWidths c, r ≤ ρ → r - axisM c r < η := by
  have hTPne : (transversePeaks c).Nonempty := by
    obtain ⟨r, t, ht, -⟩ := hne
    exact ⟨t, ht⟩
  have hbdd : BddBelow (transversePeaks c) := ⟨0, fun t ht => ht.1.le⟩
  set t₀ := sInf (transversePeaks c) with ht₀
  have hT₀ : T₀ ≤ t₀ := le_csInf hTPne fun t ht => (hc.lt_of_transverse ht).le
  have ht₀pos : 0 < t₀ := hc.1.trans_le hT₀
  have hnot : t₀ ∉ transversePeaks c := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (transversePeaks_open c) t₀ hmem
    have : t₀ - ε / 2 ∈ transversePeaks c := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [csInf_le hbdd this]
  have hup : poly c 0 < axisEndpoint c true t₀ :=
    lt_of_lt_of_le (hc.upper_gt hc.1 le_rfl) (axis_peak_order c hc.1 hT₀).2
  have hdeg : poly c 0 ≤ axisEndpoint c false t₀ := by
    by_contra hlt
    push Not at hlt
    exact hnot ⟨ht₀pos, hlt, hup⟩
  obtain ⟨t, htgt, hLt⟩ := lower_endpoint_right_limit c ht₀pos hdeg (L := poly c 0 - η) (by linarith)
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hTPne htgt
  have htTP : t ∈ transversePeaks c := transversePeaks_upper c hs hst.le
  refine ⟨axisWidth c t, ⟨t, htTP, rfl⟩, fun r hr hrρ => ?_⟩
  have hp := axisPeak_spec c hr
  have hle : axisPeak c r ≤ t := by
    by_contra hgt
    push Not at hgt
    have := axisWidth_strictMono c htTP hp.1 hgt
    rw [hp.2] at this
    linarith
  have h1 := (axis_peak_order c hp.1.1 hle).1
  have h2 := (axisPeak_endpoints hr).1
  linarith

/-! ### Reflection `y ↦ −y` -/

lemma axisPeak_neg (c : Fin 6 → ℝ) {r : ℝ} (hr : r ∈ axisWidths c) : axisPeak (-c) r = axisPeak c r := by
  have hp := axisPeak_spec c hr
  apply axisPeak_eq
  · rw [transversePeaks_neg]; exact hp.1
  · rw [axisWidth_neg c hp.1.1]; exact hp.2

lemma axisM_neg (c : Fin 6 → ℝ) {r : ℝ} (hr : r ∈ axisWidths c) : axisM (-c) r = -axisM c r := by
  have hr' : r ∈ axisWidths (-c) := by rwa [axisWidths_neg]
  have h1 := (axisPeak_endpoints hr').2
  have h2 := (axisPeak_endpoints hr).1
  rw [axisPeak_neg c hr, (axisEndpoint_neg c (axisPeak_spec c hr).1.1).2, poly_neg] at h1
  linarith

/-! ### Assembly -/

/-- **The matching function is not identically zero** when the system has an attracting node at the origin
(`G(x) − G(0) > 2x` for small `x > 0` and `< 2x` for small `x < 0`) and the matching domain is not empty: just
inside the inner end of the domain it is strictly positive. -/
theorem matchingDelta_ne_zero_of_steep {a : Fin 6 → ℝ} {Ta Tb : ℝ} (ha : Steep a Ta)
    (hb : Steep (-reflectX a) Tb) (hne : (matchingDomain a (reflectX a)).Nonempty) :
    ∃ r ∈ matchingDomain a (reflectX a), matchingDelta a (reflectX a) r ≠ 0 := by
  set b := reflectX a with hbdef
  obtain ⟨r₁, hr₁a, hr₁b⟩ := hne
  have hWb : axisWidths (-b) = axisWidths b := axisWidths_neg b
  obtain ⟨da, hda, hgapa⟩ := ha.upper_gap
  obtain ⟨db, hdb, hgapb⟩ := hb.upper_gap
  obtain ⟨ρa, hρa, hdega⟩ := ha.lower_degenerate ⟨r₁, hr₁a⟩ (η := db / 2) (by positivity)
  obtain ⟨ρb, hρb, hdegb⟩ := hb.lower_degenerate ⟨r₁, by rw [hWb]; exact hr₁b⟩ (η := da / 2) (by positivity)
  rw [hWb] at hρb
  -- positivity at a point of the domain below `ρa`, or below `ρb`
  have posA : ∀ r ∈ matchingDomain a b, r ≤ ρa → 0 < matchingDelta a b r := by
    intro r hr hle
    have h1 := hdega r hr.1 hle
    have h2 := hgapb r (by rw [hWb]; exact hr.2)
    rw [axisM_neg b hr.2] at h2
    unfold matchingDelta
    linarith
  have posB : ∀ r ∈ matchingDomain a b, r ≤ ρb → 0 < matchingDelta a b r := by
    intro r hr hle
    have h1 := hdegb r (by rw [hWb]; exact hr.2) hle
    have h2 := hgapa r hr.1
    rw [axisM_neg b hr.2] at h1
    unfold matchingDelta
    linarith
  have oa := axisWidths_ordConnected a
  have ob := axisWidths_ordConnected b
  by_cases h1 : r₁ ≤ ρa
  · exact ⟨r₁, ⟨hr₁a, hr₁b⟩, (posA r₁ ⟨hr₁a, hr₁b⟩ h1).ne'⟩
  by_cases h2 : r₁ ≤ ρb
  · exact ⟨r₁, ⟨hr₁a, hr₁b⟩, (posB r₁ ⟨hr₁a, hr₁b⟩ h2).ne'⟩
  push Not at h1 h2
  rcases le_total ρb ρa with h | h
  · have hmem : ρa ∈ matchingDomain a b := ⟨hρa, ob.out hρb hr₁b ⟨h, h1.le⟩⟩
    exact ⟨ρa, hmem, (posA ρa hmem le_rfl).ne'⟩
  · have hmem : ρb ∈ matchingDomain a b := ⟨oa.out hρa hr₁a ⟨h, h2.le⟩, hρb⟩
    exact ⟨ρb, hmem, (posB ρb hmem le_rfl).ne'⟩

end Lie5Bridge
