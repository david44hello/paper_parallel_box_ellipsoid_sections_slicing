-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.InfiniteBoxScale
public import Fibers.SlackRay

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.InfiniteBox
open MeasureTheory Real
variable {n : ℕ}

def unit (t : ℝ) : ℝ := if t ≤ 1 then 1 else 0

def energy (V : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), V t * exp (-V t)
def second (V : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), t^2 * exp (-V t)
def diff (V : ℝ → ℝ) (t : ℝ) := exp (-V t) - unit t

variable {V : ℝ → ℝ}

theorem unit_mass : (∫ t in Ioi (0:ℝ), unit t) = 1 := by
  have he : unit = (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [unit, indicator]
  rw [he, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  simp

namespace UnitRay
variable (h : UnitRay V)
include h

theorem integrable : IntegrableOn (fun t => exp (-V t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (h.norm.trans_ne one_ne_zero)

theorem diff_int : IntegrableOn (diff V) (Ioi 0) :=
  h.integrable.sub (Integrable.of_integral_ne_zero (unit_mass.trans_ne one_ne_zero))

theorem diff_zero : (∫ t in Ioi (0:ℝ), diff V t) = 0 := by
  unfold diff
  rw [integral_sub h.integrable (Integrable.of_integral_ne_zero
    (unit_mass.trans_ne one_ne_zero)), h.norm, unit_mass, sub_self]

theorem nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ V t :=
  h.zero ▸ h.mono (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht

/-- Choose a single sign for the mean-zero term according to V(1). On the
side where the absolute value costs extra, control that cost by V exp(-V). -/
theorem pointwise (t : ℝ) (ht : 0 ≤ t) :
    |diff V t| ≤ 2*exp 1*(V t*exp (-V t)) +
      (if V 1 ≤ 1 then (1:ℝ) else -1)*diff V t := by
  have hv := h.nonneg ht
  have hp := exp_pos (-V t)
  have h0 := mul_nonneg (exp_pos 1).le (mul_nonneg hv hp.le)
  by_cases ht1 : t ≤ 1
  · rw [diff, unit, ite_eq_left ht1, abs_of_nonpos
      (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hv)))]
    split
    · next h1 =>
      have hvt := (h.mono ht (show (1:ℝ) ∈ Ici 0 from zero_le_one) ht1).trans h1
      have he : 1 ≤ exp 1 * exp (-V t) := by
        rw [← exp_add]
        exact one_le_exp_iff.mpr (by linarith)
      have hh := mul_le_mul_of_nonneg_left he hv
      linarith only [hh, add_one_le_exp (-V t)]
    · linarith only [h0]
  · rw [diff, unit, ite_eq_right ht1, sub_zero, abs_of_pos hp]
    split
    · linarith only [h0]
    · next h1 =>
      have he : 1 ≤ V t := (le_of_not_ge h1).trans
        (h.mono (show (1:ℝ) ∈ Ici 0 from zero_le_one) ht (le_of_not_ge ht1))
      have hh := mul_le_mul_of_nonneg_right he hp.le
      have hg := mul_le_mul_of_nonneg_right
        (one_le_exp_iff.mpr (show (0:ℝ) ≤ 1 by norm_num)) (mul_nonneg hv hp.le)
      linarith only [hh,hg]

theorem axis_bound : (∫ t in Ioi (0:ℝ), |diff V t|) ≤ 2*exp 1*energy V := by
  have he := (Slack.Ray.moments h.convex h.mono h.zero h.norm).2
  let c := if V 1 ≤ 1 then (1:ℝ) else -1
  have hi := he.const_mul (2*exp 1)
  have hj := h.diff_int.const_mul c
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), 2*exp 1*(V t*exp (-V t)) + c*diff V t := by
      apply integral_mono_ae h.diff_int.abs (hi.add hj)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact h.pointwise t (le_of_lt ht)
    _ = _ := by
      rw [integral_add hi hj, integral_const_mul, integral_const_mul, h.diff_zero,
        mul_zero, add_zero, energy]

theorem slack : 2*energy V ≤ Slack.constant * log (exp (2*energy V)/(3*second V)) :=
  Slack.Ray.initial h.convex h.mono h.zero h.norm

theorem energy_pos : 0 < energy V := Slack.Ray.positive h.convex h.mono h.zero h.norm

end UnitRay
end Fibers.InfiniteBox
