-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Scalar
public import Fibers.Xi

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

namespace Fibers

/-- A secant to the exponential on [0,1/2] and a tangent to the
square root give a direct rational certificate for the first rate. -/
theorem ratio_global {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1/2) :
    24 / 29 * Real.exp w ≤ 3/2 + 2*w - Real.sqrt (1+8*w)/2 := by
  have hhalf : Real.exp (1/2) ≤ 33/20 := by
    have h : Real.exp (1/2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9]
  have hexp := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1/2:ℝ))
    (show 0 ≤ 1-2*w by linarith) (show 0 ≤ 2*w by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    show 2*w*(1/2) = w by ring] at hexp
  have he : Real.exp w ≤ 1+13*w/10 := by nlinarith only [hexp, mul_le_mul_of_nonneg_left hhalf hw]
  have hs := Real.sq_sqrt (show 0 ≤ 1+8*w by positivity)
  nlinarith only [he, hs, hu, hw, sq_nonneg (Real.sqrt (1+8*w) - 11/5)]

theorem strict_ratio : (29:ℝ)/4 < Real.exp 2 := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

end Fibers
