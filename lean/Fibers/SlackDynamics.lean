-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackIntegration

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Pointwise

variable {d : ℕ} {p : Fibers.Path d} {x b : ℝ}

/-- Ordinary widths move in fixed coordinates. The remaining part of a is the
potential velocity. The tangent estimates below are proved for diagonal profiles. -/
structure Step (p : Fibers.Path d) (x : ℝ) : Prop where
  move : ∀ i, HasDerivAt (fun t => p.δ t i)
    ((1 + p.δ x i) * (p.δ x i - 2 * p.α x i)) x
  rate : ∀ i, p.α x i ∈ Icc (0 : ℝ) (2 * p.δ x i)
  potential : p.a x - ∑ i, p.α x i ∈ Icc (0 : ℝ) (2 * p.Dstar x)

structure Diagonal (p : Fibers.Path d) : Prop where
  reg : p.Regular
  zero : ∀ t, 0 ≤ t → p.D t = 0
  bounded : ∃ B, ∀ t, 0 ≤ t → p.Dstar t ≤ B
  ac : ∀ i, RayAC (fun t => p.δ t i) 0
  step : ∀ᵐ t, 0 ≤ t → Step p t

theorem inc {f g : ℝ → ℝ} {s t : ℝ} (hf : RayAC f 0) (hg : RayAC g 0)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : ∀ᵐ x, x ∈ Icc s t → deriv f x ≤ deriv g x) :
    f t - f s ≤ g t - g s := by
  have ha := hf.tail hs t hst
  have hb := hg.tail hs t hst
  rw [← ha.integral_deriv_eq_sub, ← hb.integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict hst ha.intervalIntegrable_deriv
    hb.intervalIntegrable_deriv ((ae_restrict_iff' measurableSet_Icc).mpr hd)

theorem lower {f : ℝ → ℝ} (hf : RayAC f 0)
    (hd : ∀ᵐ x, 0 ≤ x → -6 * f x ≤ deriv f x) (hx : 0 ≤ x) :
    exp (-6 * x) * f 0 ≤ f x := by
  have hh := inc (RayAC.const 0) ((((RayAC.const 6).mul ac_id).exp).mul hf) le_rfl hx
    (by
      filter_upwards [hd, hf.ae_diff] with t h ht ht0
      have he := ((hasDerivAt_id' t).const_mul (6:ℝ)).exp.mul (ht ht0.1).hasDerivAt
      rw [deriv_const', show deriv (fun x => exp (6*x) * f x) t = _ from he.deriv]
      linarith only [mul_le_mul_of_nonneg_left (h ht0.1) (exp_pos (6*t)).le])
  simp only [mul_zero, exp_zero, one_mul, sub_self, sub_nonneg] at hh
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact hh

theorem upper {f : ℝ → ℝ} (hf : RayAC f 0)
    (hd : ∀ᵐ x, 0 ≤ x → deriv f x ≤ 2 * f x) (hx : 0 ≤ x) :
    exp (-2 * x) * f x ≤ f 0 := by
  have hh := inc ((((RayAC.const (-2)).mul ac_id).exp).mul hf) (RayAC.const 0) le_rfl hx
    (by
      filter_upwards [hd, hf.ae_diff] with t h ht ht0
      have he := ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp.mul (ht ht0.1).hasDerivAt
      rw [deriv_const', show deriv (fun x => exp (-2*x) * f x) t = _ from he.deriv]
      linarith only [mul_le_mul_of_nonneg_left (h ht0.1) (exp_pos (-2*t)).le])
  simpa only [mul_zero, exp_zero, one_mul, sub_self, sub_nonpos] using hh

namespace Diagonal

variable (H : Diagonal p)
include H

theorem xi_le (x : ℝ) (hx : 0 ≤ x) : p.ξ x ≤ 2 :=
  xi_bound H.reg H.zero H.bounded hx

theorem delta_motion (i : Fin d) (hx : 0 ≤ x) :
    exp (-6*x) * p.δ 0 i ≤ p.δ x i ∧ exp (-2*x) * p.δ x i ≤ p.δ 0 i := by
  have h : ∀ᵐ t, 0 ≤ t →
      -6 * p.δ t i ≤ deriv (fun u => p.δ u i) t ∧
      deriv (fun u => p.δ u i) t ≤ 2 * p.δ t i := by
    filter_upwards [H.step] with t h ht
    obtain ⟨hd, hu⟩ := H.reg.increments t ht i
    obtain ⟨ha, hb⟩ := (h ht).rate i
    rw [((h ht).move i).deriv]
    constructor <;> nlinarith
  exact ⟨lower (H.ac i) (by filter_upwards [h] with t ht ht'; exact (ht ht').1) hx,
    upper (H.ac i) (by filter_upwards [h] with t ht ht'; exact (ht ht').2) hx⟩

theorem delta0_ac : RayAC p.Dstar 0 := by
  have he : RayAC p.η 0 := RayAC.sum Finset.univ (fun i t => p.δ t i) H.ac
  exact (H.reg.total.sub he).congr_ray fun t _ => by rw [Path.ξ, add_sub_cancel_left]

theorem delta0_motion (hx : 0 ≤ x) : exp (-6*x) * p.Dstar 0 ≤ p.Dstar x := by
  apply lower H.delta0_ac _ hx
  filter_upwards [H.step, H.reg.motion, H.delta0_ac.ae_diff] with t he hm hd ht
  have hη : HasDerivAt p.η (∑ i, (1 + p.δ t i) * (p.δ t i - 2 * p.α t i)) t :=
    HasDerivAt.fun_sum fun i _ => (he ht).move i
  have hi := (hη.add (hd ht).hasDerivAt).unique (hm ht).total
  simp_rw [show ∀ a b : ℝ, (1+a)*(a-2*b) = a - 2*b + a^2 - 2*(a*b) by intro _ _; ring] at hi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, H.zero t ht] at hi
  unfold Path.ξ Path.η Path.σ Path.t at hi
  linarith only [hi, (he ht).potential.2, (H.reg.gaps t ht).2]

theorem xi_motion (hx : 0 ≤ x) : exp (-6*x) * p.ξ 0 ≤ p.ξ x := by
  unfold Path.ξ Path.η
  rw [mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => (H.delta_motion i hx).1) (H.delta0_motion hx)

theorem rest_motion (i : Fin d) (hx : 0 ≤ x) :
    exp (-6*x) * (p.ξ 0 - p.δ 0 i) ≤ p.ξ x - p.δ x i := by
  have he (t : ℝ) : p.ξ t - p.δ t i = (∑ j ∈ Finset.univ.erase i, p.δ t j) + p.Dstar t := by
    rw [Path.ξ, Path.η, ← Finset.add_sum_erase Finset.univ (p.δ t) (Finset.mem_univ i)]
    ring
  rw [he, he, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun j _ => (H.delta_motion j hx).1) (H.delta0_motion hx)

end Diagonal

end Fibers.Slack
