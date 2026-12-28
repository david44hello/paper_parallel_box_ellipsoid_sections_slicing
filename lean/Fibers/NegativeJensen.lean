-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Xi

@[expose] public section
noncomputable section
open Set Real
namespace Fibers.RadialJensen
open Xi

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {u v a l : ℝ}

/-- The Jensen argument for the density is on the negative half of the
domain of the same reciprocal integral used for the spectral defect. -/
theorem estimate (hw : ∀ i, 0 ≤ w i) (hv : 0 ≤ v)
    (ha : 0 < a) (hs : a = (∑ i, w i) + v) (hl : l = (∑ i, w i ^ 2) / a)
    (hu : 0 ≤ u) (hm : ∀ i, 0 < 1-u*w i) :
    0 < 1-u*l ∧ Real.exp (-u*v) * (∏ i, (1-u*w i)) ≤
      if l = 0 then Real.exp (-u*a) else (1-u*l) ^ (a/l) := by
  have h1 : v / a + (∑ i, w i / a) = 1 := by
    rw [← Finset.sum_div, ← add_div, add_comm v, ← hs, div_self ha.ne']
  have h2 : (∑ i, w i / a * (-u*w i)) = -u*l := by
    rw [hl, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 < 1 - u*l := by
    have ht : (∑ i, u * (w i)^2) < a := by
      rw [hs]
      by_cases h : ∀ i, w i = 0
      · simpa [h] using (by simpa [hs,h] using ha : 0 < v)
      push Not at h
      obtain ⟨i,hi⟩ := h
      refine lt_of_lt_of_le (Finset.sum_lt_sum (fun j _ => ?_)
        ⟨i, Finset.mem_univ _, ?_⟩) (le_add_of_nonneg_right hv)
      · nlinarith [mul_nonneg (hm j).le (hw j)]
      · nlinarith [mul_pos (hm i) ((hw i).lt_of_ne hi.symm)]
    rw [hl, ← mul_div_assoc, sub_pos, div_lt_iff₀ ha, one_mul, Finset.mul_sum]
    exact ht
  have hj := convexOn_jensenLog_full.map_add_sum_le
    (t := Finset.univ) (w := fun i => w i / a)
    (p := fun i => -u * w i) (v := v/a) (q := (0:ℝ))
    (fun i _ => div_nonneg (hw i) ha.le) h1
    (fun i _ => Set.mem_Ioi.mpr (by linarith [hm i]))
    (div_nonneg hv ha.le) (Set.mem_Ioi.mpr (by norm_num))
  simp only [smul_eq_mul, mul_zero, zero_add, h2, jensenLog_zero, mul_one] at hj
  have hk := mul_le_mul_of_nonpos_left hj (show -u*a ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ha.le)
  rw [mul_add, Finset.mul_sum, show -u*a*(v/a) = -u*v by field_simp] at hk
  have he (i : ι) : -u*a*(w i / a * jensenLog (-u*w i)) = Real.log (1-u*w i) := by
    rw [show 1-u*w i = 1+ -u*w i by ring, ← mul_jensenLog]
    field_simp
  simp_rw [he] at hk
  have hprod : 0 < ∏ i, (1-u*w i) := Finset.prod_pos fun i _ => hm i
  have hprodlog : Real.log (∏ i, (1-u*w i)) = ∑ i, Real.log (1-u*w i) :=
    Real.log_prod (fun i _ => (hm i).ne')
  have hbd := Real.exp_le_exp.mpr hk
  rw [Real.exp_add, ← hprodlog, Real.exp_log hprod] at hbd
  refine ⟨hpos,hbd.trans_eq ?_⟩
  by_cases hl0 : l = 0
  · simp [hl0,jensenLog_zero]
  rw [ite_eq_right hl0, Real.rpow_def_of_pos hpos]
  congr 1
  rw [show 1-u*l = 1+ -u*l by ring, ← mul_jensenLog]
  field_simp

end Fibers.RadialJensen
