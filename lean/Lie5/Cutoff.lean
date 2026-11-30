module

public import Mathlib


/-!
# A `C¹` globalization of `w ↦ 1/w`

`ρ m w = 1/w` for `w ≥ m`, and for `w < m` a `C¹` continuation that is flat below `m/2`:

  `ρ m w = 5/(4m)`                       for `w ≤ m/2`,
  `ρ m w = 5/(4m) − (w − m/2)²/m³`        for `m/2 ≤ w ≤ m`,
  `ρ m w = 1/w`                          for `w ≥ m`.

It is `C¹`, bounded by `5/(4m)`, and has derivative `ρ'` with `|ρ'| ≤ 1/m²` and `ρ'` Lipschitz (constant `2/m³`).
Used to replace the singular classical field `ε(λ − x)/(y − F(x))` by a field that is globally bounded and Lipschitz
in `y`, yet equal to it wherever the gap is at least `m`.

Fully proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Lie5

/-- The cutoff continuation of `1/w`. -/
noncomputable def rho (m w : ℝ) : ℝ :=
  if w ≤ m / 2 then 5 / (4 * m)
  else if w ≤ m then 5 / (4 * m) - (w - m / 2) ^ 2 / m ^ 3
  else 1 / w

/-- Its derivative. -/
noncomputable def rho' (m w : ℝ) : ℝ :=
  if w ≤ m / 2 then 0
  else if w ≤ m then -2 * (w - m / 2) / m ^ 3
  else -1 / w ^ 2

lemma rho_of_ge {m w : ℝ} (hm : 0 < m) (h : m ≤ w) : rho m w = 1 / w := by
  unfold rho
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [ite_eq_right (by linarith), ite_eq_left le_rfl]; field_simp; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 hlt)]

lemma rho'_of_gt {m w : ℝ} (hm : 0 < m) (h : m < w) : rho' m w = -1 / w ^ 2 := by
  unfold rho'
  rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

lemma rho_le {m : ℝ} (hm : 0 < m) (w : ℝ) : |rho m w| ≤ 5 / (4 * m) := by
  unfold rho
  split_ifs with h1 h2
  · rw [abs_of_pos (by positivity)]
  · have hw1 : 0 < w - m / 2 := by linarith [not_le.1 h1]
    have hw2 : w - m / 2 ≤ m / 2 := by linarith
    have hsq : (w - m / 2) ^ 2 ≤ (m / 2) ^ 2 := pow_le_pow_left₀ hw1.le hw2 2
    have h4 : (w - m / 2) ^ 2 / m ^ 3 ≤ 1 / (4 * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hm hm, mul_pos (mul_pos hm hm) hm]
    have h3 : 0 ≤ (w - m / 2) ^ 2 / m ^ 3 := by positivity
    have h5 : 1 / (4 * m) ≤ 5 / (4 * m) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hw : 0 < w := by linarith [not_le.1 h2]
    have hw' : m < w := not_le.1 h2
    rw [abs_of_pos (by positivity), div_le_div_iff₀ hw (by positivity)]
    nlinarith

/-- Gluing two functions with the same value and derivative at the junction. -/
lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) (hg : HasDerivAt g d a)
    (hfg : f a = g a) : HasDerivAt (fun w => if w ≤ a then f w else g w) d a := by
  have h1 : HasDerivWithinAt (fun w => if w ≤ a then f w else g w) d (Iic a) a :=
    hf.hasDerivWithinAt.congr (fun w hw => by simp [show w ≤ a from hw]) (by simp)
  have h2 : HasDerivWithinAt (fun w => if w ≤ a then f w else g w) d (Ici a) a := by
    refine hg.hasDerivWithinAt.congr (fun w hw => ?_) (by simp [hfg])
    rcases eq_or_lt_of_le (show a ≤ w from hw) with rfl | hlt
    · simp [hfg]
    · simp [not_le.2 hlt]
  have := h1.union h2
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
  exact this

lemma hasDerivAt_rho {m : ℝ} (hm : 0 < m) (w : ℝ) : HasDerivAt (rho m) (rho' m w) w := by
  have hP : ∀ w : ℝ, HasDerivAt (fun w => 5 / (4 * m) - (w - m / 2) ^ 2 / m ^ 3)
      (-2 * (w - m / 2) / m ^ 3) w := fun w => by
    have h := ((((hasDerivAt_id w).sub_const (m / 2)).pow 2).div_const (m ^ 3)).const_sub (5 / (4 * m))
    refine h.congr_deriv ?_
    simp; ring
  have hQ : ∀ w : ℝ, 0 < w → HasDerivAt (fun w => 1 / w) (-1 / w ^ 2) w := fun w hw => by
    have h := (hasDerivAt_id w).inv hw.ne'
    simp only [id] at h
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)
    field_simp
  have hc : ∀ w : ℝ, HasDerivAt (fun _ : ℝ => 5 / (4 * m)) 0 w := fun w => hasDerivAt_const w _
  have hjunc : HasDerivAt (fun w => if w ≤ m then 5 / (4 * m) - (w - m / 2) ^ 2 / m ^ 3 else 1 / w)
      (-1 / m ^ 2) m := by
    have hd : (-2 * (m - m / 2) / m ^ 3 : ℝ) = -1 / m ^ 2 := by field_simp; ring
    exact hasDerivAt_ite_le ((hP m).congr_deriv hd) (hQ m hm) (by field_simp; norm_num)
  -- the inner glued function
  have hinner : ∀ w : ℝ, HasDerivAt
      (fun w => if w ≤ m then 5 / (4 * m) - (w - m / 2) ^ 2 / m ^ 3 else 1 / w)
      (if w ≤ m then -2 * (w - m / 2) / m ^ 3 else -1 / w ^ 2) w := by
    intro w
    rcases lt_trichotomy w m with hlt | heq | hgt
    · rw [ite_eq_left hlt.le]
      refine (hP w).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [(show x < m from hx).le]
    · subst heq
      rw [ite_eq_left le_rfl]
      refine hjunc.congr_deriv ?_
      field_simp; ring
    · rw [ite_eq_right (not_le.2 hgt)]
      refine (hQ w (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [not_le.2 (show m < x from hx)]
  unfold rho rho'
  rcases lt_trichotomy w (m / 2) with hlt | heq | hgt
  · rw [ite_eq_left hlt.le]
    refine (hc w).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp [(show x < m / 2 from hx).le]
  · subst heq
    rw [ite_eq_left le_rfl]
    have hg : HasDerivAt (fun w => if w ≤ m then 5 / (4 * m) - (w - m / 2) ^ 2 / m ^ 3 else 1 / w) 0 (m / 2) := by
      have := hinner (m / 2)
      rw [ite_eq_left (by linarith)] at this
      refine this.congr_deriv ?_
      ring
    exact hasDerivAt_ite_le (f := fun _ : ℝ => 5 / (4 * m)) (hc _) hg (by simp [show m / 2 ≤ m by linarith])
  · rw [ite_eq_right (not_le.2 hgt)]
    refine (hinner w).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    simp [not_le.2 (show m / 2 < x from hx)]

lemma rho'_of_ge {m w : ℝ} (hm : 0 < m) (h : m ≤ w) : rho' m w = -1 / w ^ 2 := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · unfold rho'
    rw [ite_eq_right (by linarith), ite_eq_left le_rfl]; field_simp; ring
  · exact rho'_of_gt hm hlt

lemma abs_rho'_le {m : ℝ} (hm : 0 < m) (w : ℝ) : |rho' m w| ≤ 1 / m ^ 2 := by
  by_cases h1 : w ≤ m / 2
  · unfold rho'; rw [ite_eq_left h1]; simp; positivity
  by_cases h2 : w ≤ m
  · unfold rho'; rw [ite_eq_right h1, ite_eq_left h2]
    have hw1 : 0 < w - m / 2 := by linarith [not_le.1 h1]
    rw [show -2 * (w - m / 2) / m ^ 3 = -(2 * (w - m / 2) / m ^ 3) by ring, abs_neg,
      abs_of_pos (div_pos (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hm hm, mul_pos (mul_pos hm hm) hm]
  · have hw : m < w := not_le.1 h2
    have hwpos : 0 < w := by linarith
    rw [rho'_of_gt hm hw, show -1 / w ^ 2 = -(1 / w ^ 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Gluing Lipschitz bounds on two half-lines. -/
private lemma lip_glue {f : ℝ → ℝ} {C m : ℝ} (_hC : 0 ≤ C)
    (h1 : ∀ w w', w ≤ m → w' ≤ m → |f w - f w'| ≤ C * |w - w'|)
    (h2 : ∀ w w', m ≤ w → m ≤ w' → |f w - f w'| ≤ C * |w - w'|) :
    ∀ w w', |f w - f w'| ≤ C * |w - w'| := by
  intro w w'
  by_cases a : w ≤ m <;> by_cases b : w' ≤ m
  · exact h1 w w' a b
  · have hb : m ≤ w' := (not_le.1 b).le
    have := h1 w m a le_rfl
    have := h2 m w' le_rfl hb
    calc |f w - f w'| = |(f w - f m) + (f m - f w')| := by ring_nf
      _ ≤ |f w - f m| + |f m - f w'| := abs_add_le _ _
      _ ≤ C * |w - m| + C * |m - w'| := by linarith
      _ = C * |w - w'| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have ha : m ≤ w := (not_le.1 a).le
    have := h2 w m ha le_rfl
    have := h1 m w' le_rfl b
    calc |f w - f w'| = |(f w - f m) + (f m - f w')| := by ring_nf
      _ ≤ |f w - f m| + |f m - f w'| := abs_add_le _ _
      _ ≤ C * |w - m| + C * |m - w'| := by linarith
      _ = C * |w - w'| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · exact h2 w w' (not_le.1 a).le (not_le.1 b).le

/-- `ρ'` is Lipschitz with constant `2/m³`. -/
lemma rho'_lipschitz {m : ℝ} (hm : 0 < m) (w w' : ℝ) :
    |rho' m w - rho' m w'| ≤ (2 / m ^ 3) * |w - w'| := by
  refine lip_glue (m := m) (by positivity) ?_ ?_ w w'
  · intro w w' hw hw'
    have e : ∀ t, t ≤ m → rho' m t = -2 * (max (m / 2) t - m / 2) / m ^ 3 := by
      intro t ht
      unfold rho'
      by_cases h1 : t ≤ m / 2
      · rw [ite_eq_left h1, max_eq_left h1]; simp
      · rw [ite_eq_right h1, ite_eq_left ht, max_eq_right (not_le.1 h1).le]
    rw [e w hw, e w' hw']
    have := abs_max_sub_max_le_abs w w' (m / 2)
    rw [max_comm w (m / 2), max_comm w' (m / 2)] at this
    have h3 : |max (m / 2) w - m / 2 - (max (m / 2) w' - m / 2)| ≤ |w - w'| := by
      have : max (m / 2) w - m / 2 - (max (m / 2) w' - m / 2) = max (m / 2) w - max (m / 2) w' := by ring
      rw [this]; exact (by simpa [max_comm] using abs_max_sub_max_le_abs w w' (m / 2))
    calc |-2 * (max (m / 2) w - m / 2) / m ^ 3 - -2 * (max (m / 2) w' - m / 2) / m ^ 3|
        = (2 / m ^ 3) * |max (m / 2) w - m / 2 - (max (m / 2) w' - m / 2)| := by
          rw [show -2 * (max (m / 2) w - m / 2) / m ^ 3 - -2 * (max (m / 2) w' - m / 2) / m ^ 3
              = -(2 / m ^ 3) * (max (m / 2) w - m / 2 - (max (m / 2) w' - m / 2)) by ring,
            abs_mul, abs_neg, abs_of_pos (by positivity)]
      _ ≤ (2 / m ^ 3) * |w - w'| := mul_le_mul_of_nonneg_left h3 (by positivity)
  · intro w w' hw hw'
    rw [rho'_of_ge hm hw, rho'_of_ge hm hw']
    have hd : ∀ t, m ≤ t → HasDerivAt (fun t : ℝ => -1 / t ^ 2) (2 / t ^ 3) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith
      have h := ((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht0)
      refine ((h.neg).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
      simp; field_simp
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => -1 / t ^ 2)
      (f' := fun t => 2 / t ^ 3) (C := 2 / m ^ 3) (s := Ici m)
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hm ht
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hm.le ht 3))
      (convex_Ici m) hw' hw
    simpa [Real.norm_eq_abs] using key

/-- `ρ` is Lipschitz with constant `1/m²`. -/
lemma rho_lipschitz {m : ℝ} (hm : 0 < m) (w w' : ℝ) : |rho m w - rho m w'| ≤ (1 / m ^ 2) * |w - w'| := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := rho m) (f' := rho' m)
    (C := 1 / m ^ 2) (s := (univ : Set ℝ)) (fun t _ => (hasDerivAt_rho hm t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact abs_rho'_le hm t) convex_univ (mem_univ w') (mem_univ w)
  simpa [Real.norm_eq_abs] using key

/-- Above `m`, `ρ'` is differentiable with derivative `2/w³`. -/
lemma hasDerivAt_rho'_of_gt {m w : ℝ} (hm : 0 < m) (hw : m < w) :
    HasDerivAt (rho' m) (2 / w ^ 3) w := by
  have hw0 : w ≠ 0 := by linarith
  have h := ((hasDerivAt_id w).pow 2).inv (pow_ne_zero 2 hw0)
  have h2 : HasDerivAt (fun x : ℝ => -1 / x ^ 2) (2 / w ^ 3) w := by
    refine ((h.neg).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    simp; field_simp
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with x hx
  exact rho'_of_gt hm hx

end Lie5
