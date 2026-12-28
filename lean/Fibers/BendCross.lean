-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendQuadratic
public import Fibers.BendVaryMoment

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ} (d : Data n)

private def ratioVar (v : ℝ) := (v/(1-v*d.S))^2 * (d.T-d.S^2)

private theorem half_bound {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    1/2 < 1-v*d.S := by
  linarith [mul_lt_of_lt_one_left (S_pos d) hv.2,S_half d]

private theorem frac_pos {v z : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hz : z ≤ 1) :
    0 < 1 - v*z :=
  sub_pos.mpr ((mul_le_of_le_one_right hv.1.le hz).trans_lt hv.2)

private theorem ratioVar_bounds {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ratioVar d v ∈ Ico (0:ℝ) 1 := by
  have h1 := half_bound d hv
  have h2 := div_pos hv.1 (show 0 < 1-v*d.S by linarith)
  have h3 : v / (1-v*d.S) < 2 := (div_lt_iff₀ (by linarith : 0 < 1-v*d.S)).mpr (by linarith [hv.2])
  have h4 : d.T - d.S^2 ≤ 1/4 := by nlinarith [T_lt_S d,sq_nonneg (d.S-1/2)]
  refine ⟨mul_nonneg (sq_nonneg _) (variance_pos d).le,?_⟩
  unfold ratioVar
  nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (v/(1-v*d.S))),
    sq_lt_sq₀ h2.le (by norm_num : (0:ℝ) ≤ 2) |>.mpr h3]

private theorem ratioVar_mono : MonotoneOn (ratioVar d) (Ioo (0:ℝ) 1) := by
  intro v hv w hw hvw
  have hv' : 0 < 1-v*d.S := by linarith [half_bound d hv]
  have hw' : 0 < 1-w*d.S := by linarith [half_bound d hw]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hv.1.le hv'.le)
    ((div_le_div_iff₀ hv' hw').mpr (by linarith)) _) (variance_pos d).le

private theorem correction_form {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    correction d v = 2*beta d * ((1-ratioVar d v)/(1+ratioVar d v)^2) / (1-v*d.S)^2 := by
  have hp : 0 < 1-v*d.S := by linarith [half_bound d hv]
  have he : A d v = (1-v*d.S)^2*(1+ratioVar d v) := by
    unfold A ratioVar
    field_simp
    ring
  have hq : v^2 * (d.T-d.S^2) = (1-v*d.S)^2 * ratioVar d v := by
    unfold ratioVar
    field_simp
  rw [correction,he,hq,mul_pow]
  have hn := (ratioVar_bounds d hv).1
  field_simp

theorem correction_nonneg {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ correction d v := by
  rw [correction_form d hv]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (beta_nonneg d))
    (div_nonneg (sub_nonneg.mpr (ratioVar_bounds d hv).2.le) (sq_nonneg _))) (sq_nonneg _)

theorem weighted_anti {z : ℝ} (hz : z ∈ Icc d.S 1) :
    AntitoneOn (fun v => (1-v*z)^2 * correction d v) (Ioo (0:ℝ) 1) := by
  let g := fun v => (1-v*z)/(1-v*d.S)
  let h := fun t : ℝ => (1-t)/(1+t)^2
  have he (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      (1-v*z)^2 * correction d v = 2*beta d * (g v)^2 * h (ratioVar d v) := by
    rw [correction_form d hv]
    unfold g h
    rw [div_pow]
    ring
  intro v hv w hw hvw
  have hv' : 0 < 1-v*d.S := by linarith [half_bound d hv]
  have hw' : 0 < 1-w*d.S := by linarith [half_bound d hw]
  have hgw : 0 ≤ g w := (div_pos (frac_pos hw hz.2) hw').le
  have hgv : g w ≤ g v := (div_le_div_iff₀ hw' hv').mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr hz.1)])
  have hw0 := (ratioVar_bounds d hw).2
  have hv0 := (ratioVar_bounds d hv).1
  have ht : h (ratioVar d w) ≤ h (ratioVar d v) := by
    have hs := ratioVar_mono d hv hw hvw
    exact div_le_div₀ (by linarith : 0 ≤ 1-ratioVar d v) (by linarith)
      (by positivity) (by gcongr)
  dsimp only
  rw [he _ hw,he _ hv]
  have hb : 0 ≤ 2*beta d := mul_nonneg (by norm_num) (beta_nonneg d)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgw hgv 2) hb) ht
    (div_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))

theorem D_low (ht : D d d.t < 0) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ d.t) : D d x < 0 := by
  rw [D_front d hu]
  rw [D_front d le_rfl] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) (baseCoeff_pos d).le]

theorem D_mid (ht : D d d.t < 0) {z u : ℝ} (hz : 0 < z) (he : tailD d z ≤ 0)
    (hu : 0 ≤ u) (hu' : u < z) : tailD d u < 0 := by
  have h : z*tailD d u ≤ (z-u)*D d d.t + u*tailD d z := by
    unfold tailD
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (quadCoeff_pos d).le hz.le) hu)
      (sub_nonneg.mpr hu'.le)]
  exact neg_of_mul_neg_right (h.trans_lt (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hu') ht)
    (mul_nonpos_of_nonneg_of_nonpos hu he))) hz.le

end Fibers.BendVary
