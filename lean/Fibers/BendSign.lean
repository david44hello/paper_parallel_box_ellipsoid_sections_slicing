-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendCross
public import Fibers.BendKernel

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers.BendVary
open BendCenter

variable {n : ℕ} (d : Data n)

theorem front_to_tail {x : ℝ} (hx : 0 ≤ x) (ht : D d d.t < 0)
    (h : ∀ z : ℝ, z ∈ Icc 0 1 → tailD d z ≤ 0) (hx' : x ≤ d.t+1) : D d x ≤ 0 := by
  rcases le_total x d.t with he | he
  · exact (D_low d ht hx he).le
  have hu := z_mem d ⟨hx,hx'⟩
  have hs := h _ hu
  rw [← D_after d hu.1,Data.z,max_eq_left (sub_nonneg.mpr he),add_sub_cancel] at hs
  exact hs

theorem negative_case (ht : D d d.t < 0) (hs : tailD d d.S < 0)
    (he : D d (d.t+1) ≤ 0) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : deriv (F d) v < 0 := by
  have hS : d.S ∈ Ioo (0:ℝ) 1 := ⟨S_pos d,by linarith [S_half d]⟩
  rw [D_after d zero_le_one] at he
  have hn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : tailD d u ≤ 0 := by
    rcases hu.2.eq_or_lt with h | h
    · rwa [h]
    exact (D_mid d ht zero_lt_one he hu.1 h).le
  have hk : d.avg (kernel d v) < d.avg (fun _ => 0) := by
    apply avg_strict d (BendKernel.continuousOn_kernel d hv.2) continuousOn_const _ hS
    · unfold kernel
      rw [D_after d hS.1.le]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs (quadratic_pos d _))
        (sq_pos_of_pos (BendKernel.denom_pos d hv.2 (by linarith [hS.2])))
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (front_to_tail d hx.1 ht hn hx.2) (quadratic_pos d _).le) (sq_nonneg _)
  rw [avg_const] at hk
  rw [(BendKernel.hasDerivAt_F d (D_avg d) hv).deriv]
  exact sub_neg.mpr (hk.trans_le (correction_nonneg d hv))

theorem root_sign (ht : D d d.t < 0) (hs : tailD d d.S < 0)
    (he : 0 < D d (d.t+1)) :
    ∃ z ∈ Ioo d.S 1, ∀ x ∈ Icc (0:ℝ) (d.t+1), 0 ≤ D d x * (d.z x - z) := by
  rw [D_after d zero_le_one] at he
  have hlt : d.S < 1 := by linarith [S_half d]
  have hcont : Continuous (tailD d) := by unfold tailD; fun_prop
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc hlt.le hcont.continuousOn
    (show (0:ℝ) ∈ Icc (tailD d d.S) (tailD d 1) from ⟨hs.le,he.le⟩)
  have hS := S_pos d
  have hz0 : 0 < z := hS.trans_le hz.1
  have hc : D d d.t = -z*(linearCoeff d + quadCoeff d*z) := by
    unfold tailD at heq
    linarith
  have hlin : 0 < linearCoeff d + quadCoeff d*z := by
    rw [hc] at ht
    exact pos_of_mul_neg_right ht (neg_nonpos.mpr hz0.le)
  refine ⟨z,⟨hz.1.lt_of_ne (by rintro rfl; exact hs.ne heq),
    hz.2.lt_of_ne (by rintro rfl; exact he.ne' heq)⟩,?_⟩
  intro x hx
  rcases le_total x d.t with h | h
  · rw [Data.z,max_eq_right (sub_nonpos.mpr h)]
    exact mul_nonneg_of_nonpos_of_nonpos (D_low d ht hx.1 h).le (by linarith)
  have hu := (z_mem d hx).1
  have he' : D d x = tailD d (d.z x) := by
    rw [← D_after d hu,Data.z,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  rw [he',tailD,hc]
  have hn := mul_nonneg (sq_nonneg (d.z x - z)) (add_nonneg hlin.le
    (mul_nonneg (quadCoeff_pos d).le hu))
  convert hn using 1
  ring

theorem frac_weight {x v w z : ℝ} (hx : x ∈ Icc (0:ℝ) (d.t+1))
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (hvw : v < w) (hz : z ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      (1-w*z)^2 * kernel d w x - (1-v*z)^2 * kernel d v x =
        c * (D d x * (d.z x-z)) := by
  let g := fun y : ℝ => (1-y*z)/(1-y*d.z x)
  have h1 : 0 < 1-w*z := sub_pos.mpr ((mul_le_of_le_one_right hw.1.le hz).trans_lt hw.2)
  have h2 : 0 < 1-v*z := sub_pos.mpr ((mul_le_of_le_one_right hv.1.le hz).trans_lt hv.2)
  have hw' := BendKernel.denom_pos d hw.2 hx.2
  have hv' := BendKernel.denom_pos d hv.2 hx.2
  have hplus := add_pos (div_pos h1 hw') (div_pos h2 hv')
  refine ⟨(g w+g v)*(w-v)/((1-w*d.z x)*(1-v*d.z x))*((d.z x)^2-2*d.S*d.z x+d.T),
    mul_pos (div_pos (mul_pos hplus (sub_pos.mpr hvw)) (mul_pos hw' hv')) (quadratic_pos d _),?_⟩
  have he : g w - g v = (w-v)*(d.z x-z)/((1-w*d.z x)*(1-v*d.z x)) := by
    unfold g
    apply (eq_div_iff (mul_pos hw' hv').ne').mpr
    rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hw'.ne', mul_comm (1-w*d.z x) (1-v*d.z x),
      ← mul_assoc, div_mul_cancel₀ _ hv'.ne']
    ring
  let q := (d.z x)^2-2*d.S*d.z x+d.T
  calc
    _ = (g w+g v)*(g w-g v)*(D d x*q) := by
      rw [← sq_sub_sq]
      unfold g q kernel
      rw [div_pow,div_pow]
      ring
    _ = _ := by rw [he]; unfold q; ring

end Fibers.BendVary
