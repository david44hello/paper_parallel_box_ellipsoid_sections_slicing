-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendMean

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ} (d : Data n)

/-- The coefficient of the axial square before the bend. -/
def baseCoeff : ℝ := 1/d.Q + alpha d * (d.U/d.Q)^2

def linearCoeff : ℝ :=
  2*d.t/d.Q - 2*alpha d*(d.U/d.Q*d.t)*(1-d.U/d.Q) -
    ∑ i, 2 * diagWeight d i * d.b i

def quadCoeff : ℝ :=
  1/d.Q + alpha d * (1-d.U/d.Q)^2 + ∑ i, diagWeight d i * d.b i ^ 2

def tailD (s : ℝ) := D d d.t + linearCoeff d * s + quadCoeff d * s ^ 2

theorem baseCoeff_pos : 0 < baseCoeff d :=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr d.Q_pos)
    (mul_nonneg (alpha_nonneg d) (sq_nonneg _))

theorem quadCoeff_pos : 0 < quadCoeff d :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (one_div_pos.mpr d.Q_pos)
    (mul_nonneg (alpha_nonneg d) (sq_nonneg _)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (diagWeight_pos d i).le (sq_nonneg _))

theorem D_front {x : ℝ} (hx : x ≤ d.t) :
    D d x = baseCoeff d * x^2 + (∑ i, diagWeight d i) - ((n:ℝ)+3) := by
  simp only [D,Data.w,Data.z,max_eq_right (sub_nonpos.mpr hx),mul_zero,sub_zero,one_pow,
    mul_one,baseCoeff]
  ring

theorem D_after {s : ℝ} (hs : 0 ≤ s) : D d (d.t+s) = tailD d s := by
  have he (i : Fin n) : diagWeight d i * d.w i (d.t+s)^2 =
      diagWeight d i - (2 * diagWeight d i * d.b i)*s + (diagWeight d i * d.b i^2)*s^2 := by
    simp only [Data.w,Data.z, add_sub_cancel_left, max_eq_left hs]
    ring
  rw [tailD,D_front d le_rfl,D]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [Data.z, add_sub_cancel_left, max_eq_left hs,linearCoeff,quadCoeff,baseCoeff]
  ring

def flatten (x : ℝ) := d.t^2 - (min d.t x)^2

theorem D_split (x : ℝ) :
    D d x = tailD d (d.z x) - baseCoeff d * flatten d x := by
  rcases le_total x d.t with h | h
  · rw [D_front d h,tailD,D_front d le_rfl,flatten,min_eq_right h, Data.z,
      max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [flatten,min_eq_left h, sub_self,mul_zero,sub_zero,
      ← D_after d (show 0 ≤ d.z x from le_max_right _ _)]
    rw [Data.z,max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

theorem flatten_avg : d.avg (flatten d) = (2*d.t^3/3) / d.p := by
  rw [Data.avg,d.raw_split _ (by unfold flatten; fun_prop)]
  have hz : (∫ v in (0:ℝ)..1, flatten d (d.t+v) * d.h₀ v) = 0 := by
    apply Eq.trans (b := ∫ _v in (0:ℝ)..1, (0:ℝ))
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro v hv
      simp only [flatten,min_eq_left (le_add_of_nonneg_right hv.1),sub_self,zero_mul]
    simp
  have he : (∫ x in (0:ℝ)..d.t, flatten d x) = ∫ x in (0:ℝ)..d.t, d.t^2-x^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.ht]
    intro x hx
    simp only [flatten,min_eq_right hx.2]
  rw [hz,he,intervalIntegral.integral_sub intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

theorem tailD_mean :
    D d d.t + linearCoeff d*d.S + quadCoeff d*d.T =
      -2 + baseCoeff d * ((2*d.t^3/3)/d.p) := by
  have h := D_avg d
  rw [show D d = (fun x => tailD d (d.z x) - baseCoeff d * flatten d x) from funext (D_split d),
    avg_sub _ _ _ (by unfold tailD; fun_prop) (by unfold flatten; fun_prop),
    avg_mul, flatten_avg] at h
  unfold tailD at h
  rw [avg_add _ _ _ (by fun_prop) (by fun_prop),avg_add _ _ _ (by fun_prop) (by fun_prop),
    avg_const,avg_mul,avg_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- The sign at the bend and at the mean follow from just the inverse-width
sum and the axial Schur complement bound. -/
theorem D_negative (ht : 0 < d.t) (hvar : d.S^2 < d.T)
    (hs : ∑ i, (1/d.A i - 1) ≤ 3*(d.P/d.p))
    (hc : baseCoeff d*d.t^2 < 3*(1-d.P/d.p)) :
    D d d.t < 0 ∧ tailD d d.S < 0 := by
  constructor
  · have hdiag : (∑ i, diagWeight d i) ≤ ∑ i, 1/d.A i :=
      Finset.sum_le_sum fun i _ => sub_le_self _ (div_nonneg
        (mul_nonneg (beta_nonneg d) (sq_nonneg _)) (sq_nonneg _))
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    rw [D_front d le_rfl]
    linarith
  · have hp : 0 < d.P / d.p := div_pos d.P_pos d.p_pos
    have htp : 0 < d.t/d.p := div_pos ht d.p_pos
    have htp' : d.t/d.p < 1 := (div_lt_one d.p_pos).mpr (by linarith [d.p_eq,d.P_pos])
    have hh := mul_lt_mul_of_pos_right (show baseCoeff d*d.t^2 < 3 by linarith) htp
    have he : baseCoeff d * ((2*d.t^3/3)/d.p) = 2/3*(baseCoeff d*d.t^2*(d.t/d.p)) := by ring
    rw [tailD]
    linarith only [mul_lt_mul_of_pos_left hvar (quadCoeff_pos d),tailD_mean d,hh,he,htp']

end Fibers.BendVary
