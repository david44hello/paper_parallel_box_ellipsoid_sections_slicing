-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendFunction

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Fibers.BendKernel
open BendCenter BendVary

variable {n : ℕ} (d : Data n) {v x : ℝ}

@[fun_prop] theorem continuous_D : Continuous (D d) := by
  unfold D
  fun_prop

theorem z_mem (hx : x ≤ d.t + 1) : d.z x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩

theorem denom_pos (hv : v < 1) (hx : x ≤ d.t + 1) : 0 < 1 - v * d.z x := by
  obtain ⟨hz, hz'⟩ := z_mem d hx
  by_cases h : 0 ≤ v
  · exact sub_pos.mpr ((mul_le_of_le_one_right h hz').trans_lt hv)
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hz).trans_lt zero_lt_one)

theorem continuousOn_kernel (hv : v < 1) :
    ContinuousOn (kernel d v) (Icc 0 (d.t + 1)) := by
  unfold kernel
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun x hx => pow_ne_zero 2 (denom_pos d hv hx.2).ne')

theorem intervalIntegrable_kernel (hv : v < 1) :
    IntervalIntegrable (fun x => kernel d v x * d.h x) volume 0 (d.t + 1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le d.end_pos.le]
  exact (continuousOn_kernel d hv).mul d.cont_h.continuousOn

theorem integrableOn_kernel (hv : v < 1) :
    IntegrableOn (fun x => kernel d v x * d.h x) (Icc 0 (d.t + 1)) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le d.end_pos.le).mp
    (intervalIntegrable_kernel d hv)

/-- The extended quadratic is the mean squared width at a trial slope. -/
theorem A_eq_avg (v : ℝ) : A d v = d.avg (fun x => (1 - v * d.z x)^2) := by
  have e : (fun x => (1 - v * d.z x)^2) =
      fun x => ((1 : ℝ) + (-(2*v)) * d.z x) + v^2 * d.z x ^ 2 := by
    ext x
    ring
  have h1 : d.avg (fun _ => 1) = 1 := div_self d.p_pos.ne'
  rw [A, e, d.avg_add _ _ (by fun_prop) (by fun_prop),
    d.avg_add _ _ (by fun_prop) (by fun_prop), h1, d.avg_scale, d.avg_scale, Data.S, Data.T]
  ring

theorem A_pos (hv : v ≤ 1) : 0 < A d v := by
  rw [A_eq_avg, Data.avg, Data.raw]
  apply div_pos _ d.p_pos
  apply intervalIntegral.integral_pos d.end_pos (by apply Continuous.continuousOn; fun_prop)
  · intro x hx
    exact mul_nonneg (sq_nonneg _) (d.h₀_nonneg (z_mem d hx.2))
  · refine ⟨d.t + 1/2, ⟨by linarith [d.ht], by linarith⟩, ?_⟩
    have he : d.z (d.t + 1/2) = 1/2 := by
      unfold Data.z
      rw [add_sub_cancel_left, max_eq_left (by norm_num)]
    rw [Data.h, he]
    exact mul_pos (pow_pos (by linarith) _) d.h₀_half

theorem hasDerivAt_A (v : ℝ) :
    HasDerivAt (A d) (-2 * d.S + 2 * v * d.T) v := by
  have hi := hasDerivAt_id' v
  unfold A
  convert (((hi.const_mul 2).mul_const d.S).const_sub 1).fun_add
    ((hi.fun_pow 2).mul_const d.T) using 1
  norm_num

/- Add v T D to the integrand. Its mean absorbs the linear term of F, and
the pointwise derivative now gives the entire kernel. -/
private def weighted (v x : ℝ) :=
  D d x * d.z x / (1 - v * d.z x) * d.h x

private def combined (v x : ℝ) :=
  A d v * weighted d v x + v * d.T * (D d x * d.h x)

private theorem int_weighted (hv : v < 1) :
    IntervalIntegrable (weighted d v) volume 0 (d.t + 1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le d.end_pos.le]
  unfold weighted
  refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ ?_) d.cont_h.continuousOn
  · fun_prop
  · fun_prop
  · exact fun x hx => (denom_pos d hv hx.2).ne'

private theorem int_D :
    IntervalIntegrable (fun x => D d x * d.h x) volume 0 (d.t + 1) :=
  ((continuous_D d).mul d.cont_h).intervalIntegrable _ _

private theorem int_combined (hv : v < 1) :
    IntervalIntegrable (combined d v) volume 0 (d.t + 1) :=
  ((int_weighted d hv).const_mul (A d v)).add ((int_D d).const_mul (v * d.T))

private theorem deriv_combined (hv : v < 1) (hx : x ≤ d.t + 1) :
    HasDerivAt (fun u => combined d u x) (kernel d v x * d.h x) v := by
  have hn := (denom_pos d hv hx).ne'
  have hi := hasDerivAt_id' v
  have hw := ((hasDerivAt_const v (D d x * d.z x)).fun_div
    ((hi.mul_const (d.z x)).const_sub 1) hn).mul_const (d.h x)
  unfold combined weighted
  convert ((hasDerivAt_A d v).fun_mul hw).fun_add
    ((hi.mul_const d.T).mul_const (D d x * d.h x)) using 1
  unfold kernel A
  simp only [zero_mul, one_mul, zero_sub, mul_neg, neg_neg]
  generalize he : 1 - v * d.z x = a at hn ⊢
  field_simp [hn]
  rw [← he]
  ring

private theorem norm_kernel_le {w : ℝ} (hvw : v ≤ w) (hw : w < 1) (hx : x ≤ d.t + 1) :
    ‖kernel d v x * d.h x‖ ≤ ‖kernel d w x * d.h x‖ := by
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold kernel
  rw [norm_div, norm_div, Real.norm_eq_abs ((1 - v * d.z x)^2),
    Real.norm_eq_abs ((1 - w * d.z x)^2), abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  have hp := denom_pos d hw hx
  apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp _)
  exact pow_le_pow_left₀ hp.le
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hvw (z_mem d hx).1) _) _

private theorem deriv_integral (hv : v < 1) :
    HasDerivAt (fun u => (∫ x in (0 : ℝ)..d.t + 1, combined d u x) / d.p)
      (d.avg (kernel d v)) v := by
  obtain ⟨w, hvw, hw⟩ := exists_between hv
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := combined d) (F' := fun u x => kernel d u x * d.h x)
    (Iio_mem_nhds hvw) ?_ (int_combined d hv)
    (intervalIntegrable_kernel d hv).aestronglyMeasurable_restrict_uIoc ?_
    (intervalIntegrable_kernel d hw).norm ?_).2.div_const d.p
  · filter_upwards [Iio_mem_nhds hv] with u hu
    exact (int_combined d hu).aestronglyMeasurable_restrict_uIoc
  · rw [uIoc_of_le d.end_pos.le]
    exact Eventually.of_forall fun x hx u hu => norm_kernel_le d (le_of_lt hu) hw hx.2
  · rw [uIoc_of_le d.end_pos.le]
    exact Eventually.of_forall fun x hx u hu => deriv_combined d (lt_trans hu hw) hx.2

private theorem deriv_correction (hv : v ≤ 1) :
    HasDerivAt (fun u => 2 * beta d * (u * (1 - u * d.S) / A d u))
      (correction d v) v := by
  have hi := hasDerivAt_id' v
  convert ((hi.fun_mul ((hi.mul_const d.S).const_sub 1)).fun_div (hasDerivAt_A d v)
    (A_pos d hv).ne').const_mul (2 * beta d) using 1
  unfold correction A
  ring

private theorem integral_eq (hD : d.avg (D d) = -2) (hv : v < 1) :
    (∫ x in (0 : ℝ)..d.t + 1, combined d v x) / d.p =
      A d v * d.avg (fun x => D d x * d.z x / (1 - v * d.z x)) - 2 * v * d.T := by
  unfold combined
  rw [intervalIntegral.integral_add ((int_weighted d hv).const_mul _)
    ((int_D d).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, add_div, mul_div_assoc, mul_div_assoc (v * d.T)]
  change A d v * _ + v * d.T * d.avg (D d) = _
  rw [hD]
  unfold weighted Data.avg Data.raw
  ring

/-- Section 6, differentiation with the vector and law held fixed. -/
theorem hasDerivAt_F_of_lt_one (hD : d.avg (D d) = -2) (hv : v < 1) :
    HasDerivAt (F d) (d.avg (kernel d v) - correction d v) v := by
  apply (((deriv_integral d hv).add_const (2 * d.S)).fun_sub
    (deriv_correction d hv.le)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hv] with u hu
  rw [F, integral_eq d hD hu]
  ring

theorem hasDerivAt_F (hD : d.avg (D d) = -2) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (F d) (d.avg (kernel d v) - correction d v) v :=
  hasDerivAt_F_of_lt_one d hD hv.2

/-- A unit slope supplies a full factor of 1 - z in the density. -/
theorem h_le_one_sub_z (hb : ∃ i, d.b i = 1) (hx : x ≤ d.t + 1) :
    d.h x ≤ 1 - d.z x := by
  obtain ⟨i, hi⟩ := hb
  calc
    d.h x ≤ ∏ j ∈ ({i} : Finset (Fin n)), d.w j x := by
      change (∏ j, d.w j x) ≤ _
      apply Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      · exact fun j _ => d.w_nonneg j hx
      · intro j _ _
        exact sub_le_self _ (mul_nonneg (d.hb j).1 (z_mem d hx).1)
    _ = 1 - d.z x := by simp [Data.w, hi]

private theorem weighted_bound (hb : ∃ i, d.b i = 1) (hv : v ≤ 1) (hx : x ≤ d.t + 1) :
    ‖weighted d v x‖ ≤ ‖D d x * d.z x‖ := by
  have hh : 0 ≤ d.h x := d.h₀_nonneg (z_mem d hx)
  have hle : d.h x ≤ 1 - v * d.z x :=
    (h_le_one_sub_z d hb hx).trans (sub_le_sub_left
      (mul_le_of_le_one_left (z_mem d hx).1 hv) _)
  have hn : 0 ≤ 1 - v * d.z x := hh.trans hle
  rw [weighted, div_mul_eq_mul_div, mul_div_assoc, norm_mul, Real.norm_eq_abs (d.h x / _),
    abs_of_nonneg (div_nonneg hh hn)]
  exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ hle hn)

private theorem weighted_cont (hb : ∃ i, d.b i = 1) (hx : x ≤ d.t + 1) :
    ContinuousAt (fun v => weighted d v x) 1 := by
  by_cases hz : d.z x = 1
  · have hh : d.h x = 0 := le_antisymm
      (by simpa [hz] using h_le_one_sub_z d hb hx) (d.h₀_nonneg (z_mem d hx))
    simp only [weighted, hh, mul_zero]
    exact continuousAt_const
  · unfold weighted
    apply ContinuousAt.mul _ continuousAt_const
    exact ContinuousAt.div continuousAt_const (by fun_prop)
      (by simpa only [one_mul, sub_ne_zero] using Ne.symm hz)

private theorem meas_weighted (v : ℝ) : Measurable (weighted d v) := by
  unfold weighted
  fun_prop

/-- The weighted integrand in F is integrable up to and including the unit slope. -/
theorem intervalIntegrable_of_unit (hb : ∃ i, d.b i = 1) (hv : v ≤ 1) :
    IntervalIntegrable (fun x => D d x * d.z x / (1 - v * d.z x) * d.h x)
      volume 0 (d.t + 1) := by
  refine (((continuous_D d).mul d.cont_z).intervalIntegrable 0 (d.t + 1)).mono_fun
    (meas_weighted d v).aestronglyMeasurable ?_
  rw [uIoc_of_le d.end_pos.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact weighted_bound d hb hv hx.2

theorem continuousWithinAt_avg (hb : ∃ i, d.b i = 1) :
    ContinuousWithinAt
      (fun v => d.avg (fun x => D d x * d.z x / (1 - v * d.z x))) (Iic 1) 1 := by
  have hc : ContinuousWithinAt (fun v => ∫ x in (0 : ℝ)..d.t + 1, weighted d v x)
      (Iic 1) 1 := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := weighted d) (bound := fun x => ‖D d x * d.z x‖) ?_ ?_
      (((continuous_D d).mul d.cont_z).norm.intervalIntegrable _ _) ?_
    · exact Eventually.of_forall fun v => (meas_weighted d v).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [uIoc_of_le d.end_pos.le]
      exact Eventually.of_forall fun x hx => weighted_bound d hb hv hx.2
    · rw [uIoc_of_le d.end_pos.le]
      exact Eventually.of_forall fun x hx => (weighted_cont d hb hx.2).continuousWithinAt
  exact hc.div_const d.p

/-- The original F extends continuously from the left at a unit slope. -/
theorem continuousWithinAt_F (hb : ∃ i, d.b i = 1) :
    ContinuousWithinAt (F d) (Iic 1) 1 := by
  have ha := (hasDerivAt_A d 1).continuousAt.continuousWithinAt (s := Iic 1)
  have hc := (deriv_correction d (le_refl 1)).continuousAt.continuousWithinAt (s := Iic 1)
  exact ((ha.mul (continuousWithinAt_avg d hb)).add (by fun_prop)).sub hc

end Fibers.BendKernel
