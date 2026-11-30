import Lie5.Defs

/-!
# Quintic Liénard systems: definitions and exact reference data

Formalizes the family of the local two-cycle manuscript (`docs/notes/local_two_cycle_manuscript_2026-09-07.tex`,
§ "Family, reference circuit, and theorem"):

  ẋ = F_{a,b}(x) − y,   ẏ = ε (x − λ),   F'_{a,b}(x) = −x(x−a)(x−b)(x−1),  F(0)=0.

Everything in this file is fully proved (no `sorry`).
-/

open Set

namespace Lie5

lemma F_zero (a b : ℝ) : F a b 0 = 0 := by simp [F]

lemma hasDerivAt_F (a b x : ℝ) : HasDerivAt (F a b) (f a b x) x := by
  unfold F f
  have h : HasDerivAt (fun x : ℝ =>
      -(x ^ 5 / 5 - (1 + a + b) * x ^ 4 / 4 + (a * b + a + b) * x ^ 3 / 3 - a * b * x ^ 2 / 2))
      (-(5 * x ^ 4 / 5 - (1 + a + b) * (4 * x ^ 3) / 4 + (a * b + a + b) * (3 * x ^ 2) / 3
          - a * b * (2 * x) / 2)) x := by
    have := (((((hasDerivAt_pow 5 x).div_const 5).sub (((hasDerivAt_pow 4 x).const_mul (1 + a + b)).div_const 4)).add
      (((hasDerivAt_pow 3 x).const_mul (a * b + a + b)).div_const 3)).sub
      (((hasDerivAt_pow 2 x).const_mul (a * b)).div_const 2)).neg
    convert this using 1
    norm_num
  convert h using 1
  ring

lemma deriv_F (a b x : ℝ) : deriv (F a b) x = f a b x := (hasDerivAt_F a b x).deriv

/-! ### Reference shape -/

private lemma sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_gt : 2 < Real.sqrt 5 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sqrt5_lt : Real.sqrt 5 < 5 / 2 := by
  nlinarith [sq5, Real.sqrt_nonneg 5]

lemma bP_eq : bP = 1 - aP := by unfold bP aP; ring
lemma aP_pos : 0 < aP := by unfold aP; linarith [sqrt5_gt]
lemma aP_lt_bP : aP < bP := by unfold aP bP; linarith [sqrt5_lt, sqrt5_gt]
lemma bP_lt_one : bP < 1 := by unfold bP; linarith [sqrt5_gt]
lemma H_pos : 0 < H := by
  unfold H
  have : 11 < 5 * Real.sqrt 5 := by nlinarith [sq5, Real.sqrt_nonneg 5]
  linarith

/-- `F_*(x) = x²(x − b_p)²(v_* − x)/5`. -/
theorem F_ref_factor (x : ℝ) : F aP bP x = x ^ 2 * (x - bP) ^ 2 * (vStar - x) / 5 := by
  unfold F aP bP vStar
  have h := sq5
  set r := Real.sqrt 5
  have h3 : r ^ 3 = 5 * r := by rw [pow_succ, h]
  ring_nf
  simp only [h, h3]
  ring

/-- `F_*(x) − H = −(x − 1)²(x − a_p)²(x − ℓ_*)/5`. -/
theorem F_ref_sub_H (x : ℝ) :
    F aP bP x - H = -((x - 1) ^ 2 * (x - aP) ^ 2 * (x - lStar)) / 5 := by
  unfold F aP bP lStar H
  have h := sq5
  set r := Real.sqrt 5
  have h3 : r ^ 3 = 5 * r := by rw [pow_succ, h]
  ring_nf
  simp only [h, h3]
  ring

lemma F_ref_zero_bP : F aP bP bP = 0 := by rw [F_ref_factor]; simp
lemma F_ref_aP : F aP bP aP = H := by
  have := F_ref_sub_H aP; simp at this; linarith
lemma F_ref_one : F aP bP 1 = H := by
  have := F_ref_sub_H 1; simp at this; linarith

end Lie5
