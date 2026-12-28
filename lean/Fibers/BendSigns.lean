-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendSign
public import Fibers.BendBounds

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ} (d : Data n)

private theorem coeff_identity {q t b u r : ℝ} (hq : 0 < q)
    (hr : 0 < 1+3*r*b) (ht : 0 < 1+3*t*b) (he : r = t-u^2/q) :
    (1/q + 3*b/(1+3*r*b)*(u/q)^2) * (q-3*b*u^2/(1+3*t*b)) = 1 := by
  have h : r*q = t*q-u^2 := by rw [he,sub_mul,div_mul_cancel₀ _ hq.ne']
  have h1 : q*(1+3*r*b) + 3*b*u^2 = q*(1+3*t*b) := by linear_combination 3*b*h
  generalize (1+3*r*b) = R at h1 hr ⊢
  generalize (1+3*t*b) = T at h1 ht ⊢
  field_simp
  linear_combination -3*b*u^2*h1

theorem baseCoeff_strict (ht : 0 < d.t) :
    baseCoeff d*d.t^2 < 3*(1-d.P/d.p) := by
  have hden : 0 < 1+3*d.T*d.B d.b := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (by norm_num) (BendBounds.T_pos d).le) (B_nonneg d))
  have h := coeff_identity (u := d.U) d.Q_pos (denom_pos d) hden (show d.r = _ from rfl)
  have hlt := mul_lt_mul_of_pos_left (BendBounds.J_lower_mul d) (baseCoeff_pos d)
  change baseCoeff d * _ = 1 at h
  rw [h] at hlt
  rw [← show BendBounds.θ d = d.P/d.p from rfl,BendBounds.one_sub_θ]
  apply (mul_lt_mul_iff_left₀ d.p_pos).mp
  rw [mul_assoc 3, div_mul_cancel₀ _ d.p_pos.ne']
  linarith only [mul_lt_mul_of_pos_right hlt ht]

theorem signs_at_bend (ht : 0 < d.t) :
    D d d.t < 0 ∧ tailD d d.S < 0 :=
  D_negative d ht (BendBounds.S_sq_lt_T d) (BendBounds.sum_inv_A_sub_one_le d)
    (baseCoeff_strict d ht)

private theorem weighted_strict {z : ℝ} (hz : z ∈ Ioo d.S 1)
    (hcross : ∀ x ∈ Icc (0:ℝ) (d.t+1), 0 ≤ D d x*(d.z x-z))
    (hs : tailD d d.S < 0) :
    StrictMonoOn (fun v => (1-v*z)^2*d.avg (kernel d v)) (Ioo (0:ℝ) 1) := by
  intro v hv w hw hvw
  have hS : d.S ∈ Ioo (0:ℝ) 1 := ⟨S_pos d,by linarith [S_half d]⟩
  have hS' : d.t + d.S ∈ Icc (0:ℝ) (d.t+1) :=
    ⟨add_nonneg d.ht hS.1.le, add_le_add_right hS.2.le _⟩
  dsimp only
  rw [← avg_mul, ← avg_mul]
  refine avg_strict d (continuousOn_const.mul (BendKernel.continuousOn_kernel d hv.2))
    (continuousOn_const.mul (BendKernel.continuousOn_kernel d hw.2)) ?_ hS ?_
  · intro x hx
    obtain ⟨c,hc,he⟩ := frac_weight d hx hv hw hvw hz.2.le
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hc.le (hcross x hx))
  · obtain ⟨c,hc,he⟩ := frac_weight d hS' hv hw hvw hz.2.le
    apply sub_pos.mp
    rw [he,D_after d hS.1.le,z_tail d hS.1.le]
    exact mul_pos hc (mul_pos_of_neg_of_neg hs (sub_neg.mpr hz.1))

theorem crosses (ht : 0 < d.t) : Crosses (F d) := by
  obtain ⟨hfront,hmean⟩ := signs_at_bend d ht
  rcases le_or_gt (D d (d.t+1)) 0 with h | h
  · intro v w hv _ _ he
    exact ((negative_case d hfront hmean h hv).not_ge he).elim
  obtain ⟨z,hz,hd⟩ := root_sign d hfront hmean h
  refine crosses_of_weighted_difference (W := fun v => (1-v*z)^2)
    ?_ ?_ (weighted_strict d hz hd hmean) (weighted_anti d (Ioo_subset_Icc_self hz))
  · intro v hv
    exact sq_pos_of_pos (sub_pos.mpr ((mul_le_of_le_one_right hv.1.le hz.2.le).trans_lt hv.2))
  · intro v hv
    rw [(BendKernel.hasDerivAt_F d (D_avg d) hv).deriv, mul_sub]

theorem signs (ht : 0 < d.t)
    (hend : (∀ i, Interior d i) → deriv (endpoint d) 1 = d.h₀ 1 * D d (d.t+1) / d.p) :
    Signs d (F d) := by
  refine ⟨fun _ hv => (BendKernel.hasDerivAt_F d (D_avg d) hv).differentiableAt, ?_,
    fun hu => ⟨BendKernel.continuousWithinAt_F d hu, crosses d ht⟩⟩
  intro hi hzero v hv
  have hh : 0 < d.h₀ 1 := Finset.prod_pos fun i _ =>
    sub_pos.mpr (by rw [mul_one]; exact (hi i).2)
  rw [hend hi] at hzero
  have h := (mul_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right d.p_pos.ne')).resolve_left hh.ne'
  exact negative_case d (signs_at_bend d ht).1 (signs_at_bend d ht).2 h.le hv

end Fibers.BendVary
