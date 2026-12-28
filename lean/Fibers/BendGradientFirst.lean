-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientCoord

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

variable (d : Data n)

def tailQ (v : ℝ) := ∫ z in (0:ℝ)..1, tailD d z * z / (1-v*z) * d.h₀ z

/-- No continuity at the last point is needed to remove the zero integrand
on the plateau. -/
theorem raw_tail (v : ℝ) :
    d.raw (fun x => D d x * d.z x / (1-v*d.z x)) = tailQ d v := by
  let f := fun x => D d x * d.z x / (1-v*d.z x) * d.h x
  have h : (∫ x in (0:ℝ)..d.t+1, f x) = ∫ x in d.t..d.t+1, f x := by
    rw [intervalIntegral.integral_of_le d.end_pos.le,
      intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left d.ht)
    intro x hx
    have ht : x ≤ d.t := le_of_not_gt (fun h => hx.2 ⟨h,hx.1.2⟩)
    simp [f, Data.z, max_eq_right (sub_nonpos.mpr ht)]
  change (∫ x in (0:ℝ)..d.t+1, f x) = _
  rw [h]
  have he := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) f d.t
  rw [add_zero] at he
  rw [← he, tailQ]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro z hz
  have hZ : d.z (d.t+z) = z := by simp [Data.z, max_eq_left hz.1]
  simp only [f, D_tail d hz.1, Data.h, hZ]

theorem F_tail (v : ℝ) : F d v = A d v * (tailQ d v/d.p) +
    2*(d.S-v*d.T) - 2*beta d*(v*(1-v*d.S)/A d v) := by
  rw [F, Data.avg, raw_tail]

/-- Cancellation of the differentiated density factor is on the open interval.
This includes the case bᵢ = 1. -/
theorem tailQ_coord (i : Fin n) : tailQ d (d.b i) = -integrate (rho d i) (tailD d) := by
  rw [tailQ, integrate, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro z hz
  have h : 0 < 1-d.b i*z :=
    sub_pos.mpr ((mul_le_of_le_one_left hz.1.le (d.hb i).2).trans_lt hz.2)
  dsimp only
  rw [factor_density d i, rho, ← mul_assoc, div_mul_cancel₀ _ h.ne']
  ring

set_option maxHeartbeats 700000 in
theorem integrate_D {r : ℝ → ℝ} (hr : Continuous r) :
    integrate r (tailD d) =
      integrate r (fun z => (d.t+z)^2) / d.Q +
      alpha d * (integrate r (fun z => z^2) -
        2*(d.U/d.Q)*integrate r (fun z => (d.t+z)*z) +
        (d.U/d.Q)^2*integrate r (fun z => (d.t+z)^2)) +
      (∑ k, diagWeight d k * integrate r (fun z => (1-d.b k*z)^2)) -
      ((n:ℝ)+3)*integrate r (fun _ => 1) := by
  have he (z) : tailD d z * r z =
      (1/d.Q)*((d.t+z)^2*r z) + alpha d*(z^2*r z -
        2*(d.U/d.Q)*((d.t+z)*z*r z) + (d.U/d.Q)^2*((d.t+z)^2*r z)) +
      (∑ k, diagWeight d k * ((1-d.b k*z)^2*r z)) -
      ((n:ℝ)+3)*(1*r z) := by
    simp only [tailD, sub_mul, add_mul, Finset.sum_mul, mul_assoc]
    ring
  unfold integrate
  simp_rw [he]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_finsetSum
        (f := fun k z => diagWeight d k * ((1-d.b k*z)^2*r z))
        (by intro k _; apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem slope_change (i : Fin n) : slopeChange d i =
    integrate (rho d i) (tailD d)/d.p - 2*(d.S-d.b i*d.T)*diagWeight d i +
    beta d * (2*d.b i/d.A i) := by
  have hc : (∑ k, diagWeight d k * dcSlope d i k) =
      (∑ k, diagWeight d k * integrate (rho d i) (fun z => (1-d.b k*z)^2)) -
      diagWeight d i * (2*d.p*(d.S-d.b i*d.T)) := by
    simp only [dcSlope, mul_sub (diagWeight d _) (integrate _ _) _, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (s := Finset.univ)
      (f := fun k => diagWeight d k *
        (2*d.p*(d.S-d.b k*d.T)*(Pi.single i (1:ℝ) : Vec n) k))]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hb : (∑ k, 2*d.b k*(Pi.single i (1:ℝ) : Vec n) k/d.A k) = 2*d.b i/d.A i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [slopeChange, changeValue, hc, hb, integrate_D d (rho_cont d i)]
  have hp := d.p_pos
  field_simp
  ring

theorem first_identity (i : Fin n) : deriv (coord d i) (d.b i) = -F d (d.b i)/d.A i := by
  rw [coord_deriv, slope_change, F_tail, tailQ_coord, A_slope, diagWeight]
  have ha := d.A_pos i
  have hp := d.p_pos
  field_simp
  rw [d.A_eq]
  ring

end Fibers.BendVary.Gradient
