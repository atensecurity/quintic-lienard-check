import Lie5.Basic

/-!
# Existence of the balance parameter `λ_+`

Slow-divergence balance integral of the reference mixed corner:

  G(c) = ∫_{ℓ_*}^0 f_*² /(x − c) dx + ∫_{b_p}^1 f_*² /(x − c) dx.

We show `G` has a zero in `(1/2, 33/50) ⊂ (1/2, b_p)` by the intermediate value theorem:
`G(1/2) < 0 < G(33/50)`. Both signs follow from elementary polynomial comparisons
(chord / tangent bounds for `1/(x−c)`) and exact integration of polynomials — no logarithms.
-/

open intervalIntegral Set

namespace Lie5

/-- Exact antiderivative of `f_{a,b}(x)² (α + β x)`. -/
noncomputable def W (a b α β x : ℝ) : ℝ :=
  (a^2*α*b^2/3) * x ^ 3 + (-a*b*(2*a*α*b + 2*a*α - a*b*β + 2*α*b)/4) * x ^ 4
  + ((a^2*α*b^2 + 4*a^2*α*b + a^2*α - 2*a^2*b^2*β - 2*a^2*b*β + 4*a*α*b^2 + 4*a*α*b
      - 2*a*b^2*β + α*b^2)/5) * x ^ 5
  + ((-2*a^2*α*b - 2*a^2*α + a^2*b^2*β + 4*a^2*b*β + a^2*β - 2*a*α*b^2 - 8*a*α*b - 2*a*α
      + 4*a*b^2*β + 4*a*b*β - 2*α*b^2 - 2*α*b + b^2*β)/6) * x ^ 6
  + (-(-a^2*α + 2*a^2*b*β + 2*a^2*β - 4*a*α*b - 4*a*α + 2*a*b^2*β + 8*a*b*β + 2*a*β
      - α*b^2 - 4*α*b - α + 2*b^2*β + 2*b*β)/7) * x ^ 7
  + ((a^2*β - 2*a*α + 4*a*b*β + 4*a*β - 2*α*b - 2*α + b^2*β + 4*b*β + β)/8) * x ^ 8
  + (-(2*a*β - α + 2*b*β + 2*β)/9) * x ^ 9 + (β/10) * x ^ 10

private lemma hd (c : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ k) (c * (k * x ^ (k - 1))) x :=
  (hasDerivAt_pow k x).const_mul c

lemma hasDerivAt_W (a b α β x : ℝ) :
    HasDerivAt (W a b α β) (f a b x ^ 2 * (α + β * x)) x := by
  have h := ((((((((hd (a^2*α*b^2/3) 3 x).add
    (hd (-a*b*(2*a*α*b + 2*a*α - a*b*β + 2*α*b)/4) 4 x)).add
    (hd ((a^2*α*b^2 + 4*a^2*α*b + a^2*α - 2*a^2*b^2*β - 2*a^2*b*β + 4*a*α*b^2 + 4*a*α*b
      - 2*a*b^2*β + α*b^2)/5) 5 x)).add
    (hd ((-2*a^2*α*b - 2*a^2*α + a^2*b^2*β + 4*a^2*b*β + a^2*β - 2*a*α*b^2 - 8*a*α*b - 2*a*α
      + 4*a*b^2*β + 4*a*b*β - 2*α*b^2 - 2*α*b + b^2*β)/6) 6 x)).add
    (hd (-(-a^2*α + 2*a^2*b*β + 2*a^2*β - 4*a*α*b - 4*a*α + 2*a*b^2*β + 8*a*b*β + 2*a*β
      - α*b^2 - 4*α*b - α + 2*b^2*β + 2*b*β)/7) 7 x)).add
    (hd ((a^2*β - 2*a*α + 4*a*b*β + 4*a*β - 2*α*b - 2*α + b^2*β + 4*b*β + β)/8) 8 x)).add
    (hd (-(2*a*β - α + 2*b*β + 2*β)/9) 9 x)).add (hd (β/10) 10 x))
  refine h.congr_deriv ?_
  unfold f
  simp only [Nat.cast_ofNat]
  norm_num
  ring

lemma integral_f2_lin (a b α β lo hi : ℝ) :
    ∫ x in lo..hi, f a b x ^ 2 * (α + β * x) = W a b α β hi - W a b α β lo := by
  apply integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_W a b α β x)
  apply Continuous.intervalIntegrable
  unfold f; fun_prop


/-! ### Numerical facts about the reference constants -/

private lemma r5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma lStar_lt_zero : lStar < 0 := by
  unfold lStar
  have : (2:ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith
private lemma lStar_gt : -1 / 8 < lStar := by
  unfold lStar
  have : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith
private lemma bP_gt : 69 / 100 < bP := by
  unfold bP
  have : Real.sqrt 5 < 56 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith
private lemma bP_lt_one' : bP < 1 := bP_lt_one

/-! ### Exact values of the two bounding integrals -/

private lemma neg_value :
    (W aP bP (238/19) (-200/19) 1 - W aP bP (238/19) (-200/19) bP)
    + (W aP bP (-160/81) (-256/81) 0 - W aP bP (-160/81) (-256/81) lStar) < 0 := by
  set r := Real.sqrt 5 with hrdef
  have hr : r ^ 2 = 5 := r5
  have key : (W aP bP (238/19) (-200/19) 1 - W aP bP (238/19) (-200/19) bP)
      + (W aP bP (-160/81) (-256/81) 0 - W aP bP (-160/81) (-256/81) lStar)
      = (75070945/33094656 : ℝ) + (-33573305/33094656) * r := by
    unfold W aP bP lStar
    linear_combination (1791977*r^8/12103188480 - 2088563*r^7/1568931840 + 62542639*r^6/14120386560 - 64079437*r^5/8472231936 + 32869339*r^4/2647572480 - 31324487*r^3/941359104 + 716084479*r^2/8472231936 - 1639885255*r/8472231936 + 7575285565/16944463872) * hr
  rw [key]
  have h : ((75070945/33094656 : ℝ) / (-(-33573305/33094656))) < r := by
    rw [hrdef, Real.lt_sqrt (by norm_num)]; norm_num
  have h2 := (div_lt_iff₀ (by norm_num)).1 h
  linarith

private lemma pos_value :
    0 < (W aP bP (10400/361) (-10000/361) 1 - W aP bP (10400/361) (-10000/361) bP)
    + (W aP bP (-50/33) (-10000/5181) 0 - W aP bP (-50/33) (-10000/5181) lStar) := by
  set r := Real.sqrt 5 with hrdef
  have hr : r ^ 2 = 5 := r5
  have key : (W aP bP (10400/361) (-10000/361) 1 - W aP bP (10400/361) (-10000/361) bP)
      + (W aP bP (-50/33) (-10000/5181) 0 - W aP bP (-50/33) (-10000/5181) lStar)
      = (5621030375/2742259968 : ℝ) + (-6912909875/7541214912) * r := by
    unfold W aP bP lStar
    linear_combination (133495625*r^8/1470896013312 - 693835585*r^7/812863586304 + 5114770495*r^6/1716045348864 - 86768868275*r^5/15444408139776 + 217498145*r^4/20109906432 - 464921688865*r^3/15444408139776 + 11970136075*r^2/156004122624 - 2726123540825*r/15444408139776 + 4173072456625/10296272093184) * hr
  rw [key]
  have h : r < ((5621030375/2742259968 : ℝ) / (-(-6912909875/7541214912))) := by
    rw [hrdef, Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 := (lt_div_iff₀ (by norm_num)).1 h
  linarith

/-! ### The balance integral and its signs -/

/-- The balance integral as a function of `c`. -/
noncomputable def G (c : ℝ) : ℝ :=
  (∫ x in lStar..0, f aP bP x ^ 2 / (x - c)) + ∫ x in bP..1, f aP bP x ^ 2 / (x - c)

private lemma f_sq_cont : Continuous fun x => f aP bP x ^ 2 := by unfold f; fun_prop

private lemma intA (c : ℝ) (hc : 0 < c) :
    IntervalIntegrable (fun x => f aP bP x ^ 2 / (x - c)) MeasureTheory.volume lStar 0 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div f_sq_cont.continuousOn (by fun_prop)
  intro x hx
  rw [uIcc_of_le lStar_lt_zero.le] at hx
  have := hx.2; linarith

private lemma intB (c : ℝ) (hc : c < bP) :
    IntervalIntegrable (fun x => f aP bP x ^ 2 / (x - c)) MeasureTheory.volume bP 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div f_sq_cont.continuousOn (by fun_prop)
  intro x hx
  rw [uIcc_of_le bP_lt_one.le] at hx
  have := hx.1; linarith

private lemma intLin (α β lo hi : ℝ) :
    IntervalIntegrable (fun x => f aP bP x ^ 2 * (α + β * x)) MeasureTheory.volume lo hi := by
  apply Continuous.intervalIntegrable; unfold f; fun_prop

lemma G_half_neg : G (1 / 2) < 0 := by
  have hB : (∫ x in bP..1, f aP bP x ^ 2 / (x - 1/2)) ≤
      ∫ x in bP..1, f aP bP x ^ 2 * (238/19 + (-200/19) * x) := by
    apply integral_mono_on bP_lt_one.le (intB _ (by linarith [bP_gt])) (intLin _ _ _ _)
    intro x hx
    have hx1 := hx.1; have hx2 := hx.2
    have hpos : 0 < x - 1/2 := by linarith [bP_gt]
    rw [div_le_iff₀ hpos]
    have key : 1 ≤ (238/19 + (-200/19) * x) * (x - 1/2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx2) (show 0 ≤ x - 69/100 by linarith [bP_gt])]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg (f aP bP x))
    nlinarith
  have hA : (∫ x in lStar..0, f aP bP x ^ 2 / (x - 1/2)) ≤
      ∫ x in lStar..0, f aP bP x ^ 2 * (-160/81 + (-256/81) * x) := by
    apply integral_mono_on lStar_lt_zero.le (intA _ (by norm_num)) (intLin _ _ _ _)
    intro x hx
    have hx2 := hx.2
    have hneg : x - 1/2 < 0 := by linarith
    rw [div_le_iff_of_neg hneg]
    have key : (-160/81 + (-256/81) * x) * (x - 1/2) ≤ 1 := by
      nlinarith [sq_nonneg (x + 1/16)]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg (f aP bP x))
    nlinarith
  unfold G
  rw [integral_f2_lin] at hA hB
  linarith [neg_value]

lemma G_c1_pos : 0 < G (33 / 50) := by
  have hB : (∫ x in bP..1, f aP bP x ^ 2 * (10400/361 + (-10000/361) * x)) ≤
      ∫ x in bP..1, f aP bP x ^ 2 / (x - 33/50) := by
    apply integral_mono_on bP_lt_one.le (intLin _ _ _ _) (intB _ (by linarith [bP_gt]))
    intro x hx
    have hx1 := hx.1
    have hpos : 0 < x - 33/50 := by linarith [bP_gt]
    rw [le_div_iff₀ hpos]
    have key : (10400/361 + (-10000/361) * x) * (x - 33/50) ≤ 1 := by
      nlinarith [sq_nonneg (x - 17/20)]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg (f aP bP x))
    nlinarith
  have hA : (∫ x in lStar..0, f aP bP x ^ 2 * (-50/33 + (-10000/5181) * x)) ≤
      ∫ x in lStar..0, f aP bP x ^ 2 / (x - 33/50) := by
    apply integral_mono_on lStar_lt_zero.le (intLin _ _ _ _) (intA _ (by norm_num))
    intro x hx
    have hx1 := hx.1; have hx2 := hx.2
    have hneg : x - 33/50 < 0 := by linarith
    rw [le_div_iff_of_neg hneg]
    have key : 1 ≤ (-50/33 + (-10000/5181) * x) * (x - 33/50) := by
      nlinarith [mul_nonneg (show 0 ≤ x + 1/8 by linarith [lStar_gt]) (show 0 ≤ -x by linarith)]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg (f aP bP x))
    nlinarith
  unfold G
  rw [integral_f2_lin] at hA hB
  linarith [pos_value]

/-! ### Continuity and the intermediate value theorem -/

private noncomputable def cl (c : ℝ) : ℝ := max (1 / 2) (min c (33 / 50))

/-- A globally continuous modification of `G` that agrees with `G` on `[1/2, 33/50]`. -/
private noncomputable def Gt (c : ℝ) : ℝ :=
  (∫ x in lStar..0, f aP bP x ^ 2 / min (x - cl c) (-1 / 4))
  + ∫ x in bP..1, f aP bP x ^ 2 / max (x - cl c) (1 / 50)

private lemma Gt_cont : Continuous Gt := by
  have hcl : Continuous cl := by unfold cl; fun_prop
  have hnum : Continuous fun p : ℝ × ℝ => f aP bP p.2 ^ 2 := f_sq_cont.comp continuous_snd
  have hsub : Continuous fun p : ℝ × ℝ => p.2 - cl p.1 :=
    continuous_snd.sub (hcl.comp continuous_fst)
  have hA : Continuous (Function.uncurry fun (c x : ℝ) => f aP bP x ^ 2 / min (x - cl c) (-1 / 4)) :=
    hnum.div (hsub.min continuous_const)
      (fun p => (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (-1 / 4 : ℝ) < 0)).ne)
  have hB : Continuous (Function.uncurry fun (c x : ℝ) => f aP bP x ^ 2 / max (x - cl c) (1 / 50)) :=
    hnum.div (hsub.max continuous_const)
      (fun p => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 50) (le_max_right _ _)).ne')
  unfold Gt
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA _ _).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB _ _)

private lemma Gt_eq (c : ℝ) (h1 : 1 / 2 ≤ c) (h2 : c ≤ 33 / 50) : Gt c = G c := by
  have hc : cl c = c := by
    unfold cl; rw [min_eq_left h2, max_eq_right h1]
  unfold Gt G
  rw [hc]
  congr 1
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le lStar_lt_zero.le] at hx
    have : x - c ≤ -1 / 4 := by linarith [hx.2]
    simp only [min_eq_left this]
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le bP_lt_one.le] at hx
    have : 1 / 50 ≤ x - c := by linarith [hx.1, bP_gt]
    simp only [max_eq_left this]

/-- **Existence of the balance parameter `λ_+`**, with `λ_+ ∈ (1/2, 33/50) ⊂ (1/2, b_p)`. -/
theorem exists_balance_parameter : ∃ lam, IsBalanceParameter lam := by
  have h1 : Gt (1 / 2) < 0 := by rw [Gt_eq _ le_rfl (by norm_num)]; exact G_half_neg
  have h2 : 0 < Gt (33 / 50) := by rw [Gt_eq _ (by norm_num) le_rfl]; exact G_c1_pos
  have hsub := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 33 / 50) Gt_cont.continuousOn
  obtain ⟨c, hc, hc0⟩ := hsub (show (0 : ℝ) ∈ Icc (Gt (1 / 2)) (Gt (33 / 50)) from ⟨h1.le, h2.le⟩)
  have hGc : G c = 0 := by rw [← Gt_eq c hc.1 hc.2]; exact hc0
  have hne1 : c ≠ 1 / 2 := by
    rintro rfl; rw [Gt_eq _ le_rfl (by norm_num)] at hc0; exact G_half_neg.ne hc0
  have hne2 : c ≠ 33 / 50 := by
    rintro rfl; rw [Gt_eq _ (by norm_num) le_rfl] at hc0; exact G_c1_pos.ne' hc0
  refine ⟨c, lt_of_le_of_ne hc.1 (Ne.symm hne1), ?_, hGc⟩
  have : c < 33 / 50 := lt_of_le_of_ne hc.2 hne2
  linarith [bP_gt]

/-! ### Uniqueness: `G` is strictly increasing on `(0, b_p)` -/

private lemma f_at_four_fifths : 0 < f aP bP (4 / 5) ^ 2 := by
  have hb : bP < 4 / 5 := by
    unfold bP
    have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have ha : aP < 4 / 5 := lt_trans aP_lt_bP hb
  have hne : f aP bP (4 / 5) ≠ 0 := by
    unfold f
    have h1 : (0 : ℝ) < 4 / 5 - aP := by linarith
    have h2 : (0 : ℝ) < 4 / 5 - bP := by linarith
    have : -(4 / 5 : ℝ) * (4 / 5 - aP) * (4 / 5 - bP) * (4 / 5 - 1) =
        (4 / 5) * ((4 / 5 - aP) * ((4 / 5 - bP) * (1 / 5))) := by ring
    rw [show (-(4 / 5) : ℝ) * (4 / 5 - aP) * (4 / 5 - bP) * (4 / 5 - 1) = _ from this]
    positivity
  positivity

private lemma contB (c : ℝ) (hc : c < bP) :
    ContinuousOn (fun x => f aP bP x ^ 2 / (x - c)) (Icc bP 1) := by
  apply ContinuousOn.div f_sq_cont.continuousOn (by fun_prop)
  intro x hx; have := hx.1; linarith

/-- `G` is strictly increasing on `(0, b_p)`. (Its derivative is `∫ f²/(x−c)² > 0`.) -/
theorem G_strictMonoOn : StrictMonoOn G (Ioo 0 bP) := by
  intro c₁ h₁ c₂ h₂ hlt
  have h1pos := h₁.1; have h2pos := h₂.1; have h1b := h₁.2; have h2b := h₂.2
  unfold G
  have hA : (∫ x in lStar..0, f aP bP x ^ 2 / (x - c₁)) ≤ ∫ x in lStar..0, f aP bP x ^ 2 / (x - c₂) := by
    apply integral_mono_on lStar_lt_zero.le (intA _ h1pos) (intA _ h2pos)
    intro x hx
    have hx2 := hx.2
    have hneg : x - c₁ < 0 := by linarith
    have : 1 / (x - c₁) ≤ 1 / (x - c₂) :=
      one_div_le_one_div_of_neg_of_le hneg (by linarith)
    rw [div_eq_mul_one_div (f aP bP x ^ 2) (x - c₁), div_eq_mul_one_div (f aP bP x ^ 2) (x - c₂)]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have hB : (∫ x in bP..1, f aP bP x ^ 2 / (x - c₁)) < ∫ x in bP..1, f aP bP x ^ 2 / (x - c₂) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt bP_lt_one
      (contB c₁ h1b) (contB c₂ h2b)
    · intro x hx
      have hx1 := hx.1
      have hpos : 0 < x - c₂ := by linarith
      have : 1 / (x - c₁) ≤ 1 / (x - c₂) := one_div_le_one_div_of_le hpos (by linarith)
      rw [div_eq_mul_one_div (f aP bP x ^ 2) (x - c₁), div_eq_mul_one_div (f aP bP x ^ 2) (x - c₂)]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    · have hbd : bP < 4 / 5 := by
        unfold bP
        have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      refine ⟨4 / 5, ⟨hbd.le, by norm_num⟩, ?_⟩
      have hpos : 0 < 4 / 5 - c₂ := by linarith
      have : 1 / (4 / 5 - c₁) < 1 / (4 / 5 - c₂) := one_div_lt_one_div_of_lt hpos (by linarith)
      rw [div_eq_mul_one_div (f aP bP (4 / 5) ^ 2) (4 / 5 - c₁),
        div_eq_mul_one_div (f aP bP (4 / 5) ^ 2) (4 / 5 - c₂)]
      exact mul_lt_mul_of_pos_left this f_at_four_fifths
  linarith

/-- **Uniqueness of the balance parameter `λ_+`.** -/
theorem balance_parameter_unique {l₁ l₂ : ℝ} (h₁ : IsBalanceParameter l₁)
    (h₂ : IsBalanceParameter l₂) : l₁ = l₂ := by
  obtain ⟨a1, b1, e1⟩ := h₁
  obtain ⟨a2, b2, e2⟩ := h₂
  have g1 : G l₁ = 0 := e1
  have g2 : G l₂ = 0 := e2
  have m1 : l₁ ∈ Ioo 0 bP := ⟨by linarith, b1⟩
  have m2 : l₂ ∈ Ioo 0 bP := ⟨by linarith, b2⟩
  rcases lt_trichotomy l₁ l₂ with h | h | h
  · exact absurd (G_strictMonoOn m1 m2 h) (by rw [g1, g2]; exact lt_irrefl 0)
  · exact h
  · exact absurd (G_strictMonoOn m2 m1 h) (by rw [g1, g2]; exact lt_irrefl 0)

/-- **Existence and uniqueness of `λ_+`.** -/
theorem exists_unique_balance_parameter : ∃! lam, IsBalanceParameter lam := by
  obtain ⟨l, hl⟩ := exists_balance_parameter
  exact ⟨l, hl, fun l' hl' => balance_parameter_unique hl' hl⟩

end Lie5
