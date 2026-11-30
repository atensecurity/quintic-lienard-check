import Lie5.Statement

/-!
# The Hausdorff consequence (manuscript §5.3), derived from the window theorem

`hausdorff_of_window` is fully proved: if the window count holds (the conclusion of `local_two_cycle_bound`), then at
most two periodic orbits lie within a small Hausdorff distance of the reference circuit `Γ_*`. Ingredients:
periodic orbits are compact; `x_max`, `x_min` are 1-Lipschitz in Hausdorff distance; `x_max Γ_* = 1`,
`x_min Γ_* = ℓ_*`; `F_*(ℓ_*) = F_*(a_p) = H`; continuity of `F` in the coefficients.

`hausdorff_two_cycle_bound` is then a corollary of `local_two_cycle_bound`; it depends on `sorry` only through that
theorem.
-/

open Set Filter Topology Metric

namespace Lie5

private lemma lStar_neg : lStar < 0 := by
  unfold lStar
  have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma bP_pos : 0 < bP := lt_trans aP_pos aP_lt_bP

/-- A periodic orbit is compact and nonempty. -/
lemma periodicOrbit_isCompact {a b lam ε : ℝ} {O : Set (ℝ × ℝ)} (h : IsPeriodicOrbit a b lam ε O) :
    IsCompact O ∧ O.Nonempty := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨T, hT, hper⟩ := hγ.period
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ.ode t).continuousAt
  have himg : γ '' Icc 0 (0 + T) = range γ := Function.Periodic.image_Icc hper hT 0
  refine ⟨?_, range_nonempty γ⟩
  rw [← himg]; exact isCompact_Icc.image hc

lemma referenceCycle_fst {p : ℝ × ℝ} (hp : p ∈ referenceCycle) : lStar ≤ p.1 ∧ p.1 ≤ 1 := by
  rcases hp with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
  · exact ⟨h.1, by linarith [h.2]⟩
  · exact ⟨by linarith [h.1, lStar_neg, bP_pos], h.2⟩
  · exact ⟨by linarith [h.1, lStar_neg], by linarith [h.2, bP_lt_one]⟩
  · exact h

lemma one_H_mem : ((1, H) : ℝ × ℝ) ∈ referenceCycle := by
  simp only [referenceCycle, mem_union, mem_ofPred_eq]
  right; exact ⟨⟨by linarith [lStar_neg], le_rfl⟩, trivial⟩

lemma lStar_H_mem : ((lStar, H) : ℝ × ℝ) ∈ referenceCycle := by
  simp only [referenceCycle, mem_union, mem_ofPred_eq]
  right; exact ⟨⟨le_rfl, by linarith [lStar_neg]⟩, trivial⟩

lemma referenceCycle_isBounded : Bornology.IsBounded referenceCycle := by
  have hF : Continuous (F aP bP) := by unfold F; fun_prop
  have h1 : IsCompact ((fun x : ℝ => (x, F aP bP x)) '' Icc lStar 0) :=
    isCompact_Icc.image (continuous_id.prodMk hF)
  have h2 : IsCompact ((fun x : ℝ => (x, F aP bP x)) '' Icc bP 1) :=
    isCompact_Icc.image (continuous_id.prodMk hF)
  have h3 : IsCompact ((fun x : ℝ => (x, (0 : ℝ))) '' Icc 0 bP) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have h4 : IsCompact ((fun x : ℝ => (x, H)) '' Icc lStar 1) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_const)
  refine (((h1.union h2).union h3).union h4).isBounded.subset ?_
  rintro p (((⟨h, e⟩ | ⟨h, e⟩) | ⟨h, e⟩) | ⟨h, e⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨p.1, h, Prod.ext rfl e.symm⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨p.1, h, Prod.ext rfl e.symm⟩))
  · exact Or.inl (Or.inr ⟨p.1, h, Prod.ext rfl e.symm⟩)
  · exact Or.inr ⟨p.1, h, Prod.ext rfl e.symm⟩

lemma xMax_referenceCycle : sSup (Prod.fst '' referenceCycle) = 1 := by
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨(1, H), one_H_mem⟩)
    rintro _ ⟨p, hp, rfl⟩; exact (referenceCycle_fst hp).2
  · exact le_csSup ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact (referenceCycle_fst hp).2⟩ ⟨(1, H), one_H_mem, rfl⟩

lemma xMin_referenceCycle : sInf (Prod.fst '' referenceCycle) = lStar := by
  apply le_antisymm
  · exact csInf_le ⟨lStar, by rintro _ ⟨p, hp, rfl⟩; exact (referenceCycle_fst hp).1⟩
      ⟨(lStar, H), lStar_H_mem, rfl⟩
  · apply le_csInf (Set.Nonempty.image _ ⟨(lStar, H), lStar_H_mem⟩)
    rintro _ ⟨p, hp, rfl⟩; exact (referenceCycle_fst hp).1

private lemma fst_sub_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

/-- `x_max` is 1-Lipschitz in Hausdorff distance (one direction). -/
lemma sSup_fst_le {S T : Set (ℝ × ℝ)} {η : ℝ} (hS : S.Nonempty) (hT : T.Nonempty)
    (bS : Bornology.IsBounded S) (bT : Bornology.IsBounded T) (h : hausdorffDist S T < η) :
    sSup (Prod.fst '' S) ≤ sSup (Prod.fst '' T) + η := by
  have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT bS bT
  have bddT : BddAbove (Prod.fst '' T) := (LipschitzWith.prod_fst.isBounded_image bT).bddAbove
  apply csSup_le (hS.image _)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := exists_dist_lt_of_hausdorffDist_lt hp h hne
  have h2 : q.1 ≤ sSup (Prod.fst '' T) := le_csSup bddT ⟨q, hq, rfl⟩
  linarith [(abs_le.1 (fst_sub_le_dist p q)).2]

/-- `x_min` is 1-Lipschitz in Hausdorff distance (one direction). -/
lemma sInf_fst_ge {S T : Set (ℝ × ℝ)} {η : ℝ} (hS : S.Nonempty) (hT : T.Nonempty)
    (bS : Bornology.IsBounded S) (bT : Bornology.IsBounded T) (h : hausdorffDist S T < η) :
    sInf (Prod.fst '' T) - η ≤ sInf (Prod.fst '' S) := by
  have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT bS bT
  have bddT : BddBelow (Prod.fst '' T) := (LipschitzWith.prod_fst.isBounded_image bT).bddBelow
  apply le_csInf (hS.image _)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := exists_dist_lt_of_hausdorffDist_lt hp h hne
  have h2 : sInf (Prod.fst '' T) ≤ q.1 := csInf_le bddT ⟨q, hq, rfl⟩
  linarith [(abs_le.1 (fst_sub_le_dist p q)).1]

/-- **The Hausdorff consequence, proved from the window count.** -/
theorem hausdorff_of_window {lamPlus : ℝ}
    (h : ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ d > 0, ∃ Δ > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        (windowOrbits θ.1 θ.2.1 θ.2.2 ε d Δ).encard ≤ 2) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ η > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        {O : Set (ℝ × ℝ) | IsPeriodicOrbit θ.1 θ.2.1 θ.2.2 ε O ∧
          hausdorffDist O referenceCycle < η}.encard ≤ 2 := by
  obtain ⟨Θ, hΘc, hΘn, hΘa, d, hd, Δ, hΔ, ε₀, hε₀, hcount⟩ := h
  have hcont : Continuous fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2 - F q.1 q.2.1 q.1 := by
    unfold F; fun_prop
  have h0 : F aP bP lStar - F aP bP aP = 0 := by
    have := F_ref_sub_H lStar
    rw [F_ref_aP]; simpa using this
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hcont (aP, bP, lStar) Δ hΔ
  set η := min (d / 2) (min (-lStar / 2) (δ / 2)) with hηdef
  have hη1 : η ≤ d / 2 := min_le_left _ _
  have hη2 : η ≤ -lStar / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hηpos : 0 < η := lt_min (by positivity) (lt_min (by linarith [lStar_neg]) (by positivity))
  refine ⟨Θ ∩ closedBall (aP, bP, lamPlus) (δ / 2), hΘc.inter_right isClosed_closedBall,
    inter_mem hΘn (closedBall_mem_nhds _ (by positivity)), fun θ hθ => hΘa θ hθ.1,
    η, hηpos, ε₀, hε₀, ?_⟩
  intro θ hθ ε hε hεlt
  refine le_trans (encard_le_encard ?_) (hcount θ hθ.1 ε hε hεlt)
  rintro O ⟨hO, hdist⟩
  refine ⟨hO, ?_⟩
  obtain ⟨hOc, hOne⟩ := periodicOrbit_isCompact hO
  have hΓne : referenceCycle.Nonempty := ⟨(1, H), one_H_mem⟩
  have hdist' : hausdorffDist referenceCycle O < η := by rwa [hausdorffDist_comm]
  have b1 := sSup_fst_le hOne hΓne hOc.isBounded referenceCycle_isBounded hdist
  have b2 := sSup_fst_le hΓne hOne referenceCycle_isBounded hOc.isBounded hdist'
  have b3 := sInf_fst_ge hOne hΓne hOc.isBounded referenceCycle_isBounded hdist
  have b4 := sInf_fst_ge hΓne hOne referenceCycle_isBounded hOc.isBounded hdist'
  rw [xMax_referenceCycle] at b1 b2
  rw [xMin_referenceCycle] at b3 b4
  have hl := lStar_neg
  refine ⟨?_, ?_, ?_⟩
  · show |sSup (Prod.fst '' O) - 1| < d
    rw [abs_lt]; constructor <;> linarith
  · show sInf (Prod.fst '' O) < 0
    linarith
  · have hθd : dist θ (aP, bP, lamPlus) ≤ δ / 2 := mem_closedBall.1 hθ.2
    rw [Prod.dist_eq, Prod.dist_eq] at hθd
    have e1 : dist θ.1 aP ≤ δ / 2 := (le_max_left _ _).trans hθd
    have e2 : dist θ.2.1 bP ≤ δ / 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hθd
    have e3 : dist (xMin O) lStar < δ := by
      show dist (sInf (Prod.fst '' O)) lStar < δ
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hq : dist ((θ.1, θ.2.1, xMin O) : ℝ × ℝ × ℝ) (aP, bP, lStar) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt e1 (by linarith)) (max_lt (lt_of_le_of_lt e2 (by linarith)) e3)
    have := hδ' (θ.1, θ.2.1, xMin O) hq
    simp only [Real.dist_eq, h0, sub_zero] at this
    exact this

/-- **Hausdorff form (manuscript §5.3).** At most two periodic orbits lie in a sufficiently small fixed Hausdorff
neighborhood of the singular circuit `Γ_*`. **Not an independent claim:** this is `hausdorff_of_window` applied to
`local_two_cycle_bound`, and is unproven exactly to the extent that theorem is. -/
theorem hausdorff_two_cycle_bound (lamPlus : ℝ) (hlam : IsBalanceParameter lamPlus) :
    ∃ Θ : Set (ℝ × ℝ × ℝ), IsCompact Θ ∧ Θ ∈ 𝓝 (aP, bP, lamPlus) ∧
      (∀ θ ∈ Θ, AdmissibleCoeffs θ) ∧
      ∃ η > 0, ∃ ε₀ > 0, ∀ θ ∈ Θ, ∀ ε, 0 < ε → ε < ε₀ →
        {O : Set (ℝ × ℝ) | IsPeriodicOrbit θ.1 θ.2.1 θ.2.2 ε O ∧
          hausdorffDist O referenceCycle < η}.encard ≤ 2 :=
  hausdorff_of_window (local_two_cycle_bound lamPlus hlam)

end Lie5
