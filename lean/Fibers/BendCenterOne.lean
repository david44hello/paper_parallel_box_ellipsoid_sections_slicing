-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

private theorem cubic (f : ℝ → ℝ) (a b c e : ℝ) (hf : ∀ x, f x = a+b*x+c*x^2+e*x^3) :
    (∫ x in (0:ℝ)..1, f x) = a+b/2+c/3+e/4 := by
  simp_rw [hf]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  push_cast
  simp
  ring

namespace Data
theorem one_formula (d : Data 1) :
    d.p^4*(1-d.R d.b) = d.b 0 * (1-d.b 0)^2 *
      (d.t^3 + (4-d.b 0)*d.t^2/2 + (5-2*d.b 0)*d.t/4 + (2-d.b 0)/8) := by
  have h (v : ℝ) : d.h₀ v = 1 - d.b 0 * v := by simp [h₀]
  have hp : d.P = 1 + (-d.b 0)/2 + 0/3 + 0/4 :=
    cubic d.h₀ 1 (-d.b 0) 0 0 (by intro x; rw [h]; ring)
  have hs : d.S₀ = 0 + 1/2 + (-d.b 0)/3 + 0/4 :=
    cubic (fun x => x*d.h₀ x) 0 1 (-d.b 0) 0 (by intro x; rw [h]; ring)
  have ht : d.T₀ = 0 + 0/2 + 1/3 + (-d.b 0)/4 :=
    cubic (fun x => x^2*d.h₀ x) 0 0 1 (-d.b 0) (by intro x; rw [h]; ring)
  have hc : d.C 0 = 1 + (-3*d.b 0)/2 + (3*d.b 0^2)/3 + (-(d.b 0)^3)/4 :=
    cubic (fun x => (1-d.b 0*x)^2*d.h₀ x) 1 (-3*d.b 0) (3*d.b 0^2) (-(d.b 0)^3)
      (by intro x; rw [h]; ring)
  have hR := d.bendexplicit
  simp [prodC, sumC, delta, J, hp, hs, ht, hc] at hR
  rw [p_eq, hp, mul_sub, mul_one]
  linear_combination -hR

theorem one_le (d : Data 1) : d.R d.b ≤ 1 ∧ (d.R d.b = 1 ↔ d.b 0 = 0 ∨ d.b 0 = 1) := by
  obtain ⟨h0,h1⟩ := d.hb 0
  have ht := d.ht
  have hp : 0 < d.p^4 := pow_pos d.p_pos _
  have hq : 0 < d.t^3 + (4-d.b 0)*d.t^2/2 + (5-2*d.b 0)*d.t/4 + (2-d.b 0)/8 := by
    have h4 : 0 < 4-d.b 0 := by linarith
    have h5 : 0 < 5-2*d.b 0 := by linarith
    have h2 : 0 < 2-d.b 0 := by linarith
    positivity
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [one_formula]
    exact mul_nonneg (mul_nonneg h0 (sq_nonneg _)) hq.le
  · have e : d.R d.b = 1 ↔ d.p^4*(1-d.R d.b) = 0 := by
      simp [hp.ne',sub_eq_zero]
      exact eq_comm
    rw [e, one_formula]
    simp [hq.ne', sub_eq_zero]
    tauto

end Data

end Fibers.BendCenter
