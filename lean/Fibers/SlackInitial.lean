-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackDynamics
public import Fibers.StabilityCost

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Pointwise

variable {d : ℕ} {p : Fibers.Path d} {j : Fin d} {x : ℝ}

def window : ℝ := 1 / 100

theorem window_pos : 0 < window := by norm_num [window]

namespace Diagonal

variable (H : Diagonal p)

include H

theorem fast_bound (i : Fin d) (hx : 0 ≤ x) : p.δ x i ≤ p.δ 0 i + 2 * x := by
  have hh := (H.delta_motion i hx).2
  obtain ⟨hd,hu⟩ := H.reg.increments x hx i
  linarith only [hh, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*x)) hd,
    mul_le_mul_of_nonneg_left hu hx]

theorem stays_large (hj : 3 / 4 ≤ p.δ 0 j) (hx : x ∈ Icc 0 window) :
    1 / 2 ≤ p.δ x j := by
  have he : 2 / 3 ≤ exp (-6*x) := by
    unfold window at hx
    linarith [hx.2, Real.add_one_le_exp (-6*x)]
  have hh := mul_le_mul he hj (by norm_num) (exp_pos _).le
  linarith only [hh, (H.delta_motion j hx.1).1]

theorem decline : ∀ᵐ x, x ∈ Icc 0 window →
    deriv (budget p) x ≤ -(x * p.K x) / 2 := by
  filter_upwards [budget_deriv H.reg H.xi_le, H.reg.motion] with t hd hm ht
  have hk := (Path.forcing_sign H.reg ht.1 (hm ht.1) (H.xi_le t ht.1)).1
  have he : 1 / 2 ≤ exp (-3*t) := by
    unfold window at ht
    linarith [ht.2, Real.add_one_le_exp (-3*t)]
  linarith only [hd ht.1, mul_le_mul_of_nonneg_right he (mul_nonneg ht.1 hk)]

/-- Charge a constant amount of forcing throughout the short time window. -/
theorem charge {c : ℝ} (hc : ∀ᵐ t, t ∈ Icc 0 window → c ≤ 4000000000 * p.K t) :
    c ≤ 160000000000000 * p.U 0 := by
  have hg := (RayAC.const (-c / 16000000000)).mul (ac_id.mul ac_id)
  have hh := inc (budget_ac H.reg) hg le_rfl window_pos.le (by
    filter_upwards [hc, H.decline] with t ht hd h
    have he := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (-c / 16000000000)
    rw [show deriv (fun u => -c / 16000000000 * (u*u)) t = _ from he.deriv]
    linarith only [hd h, mul_le_mul_of_nonneg_left (ht h) h.1])
  rw [budget_zero] at hh
  have hb := budget_nonneg H.reg window_pos.le (H.xi_le window window_pos.le)
  unfold window at hh hb
  linarith only [hh, hb]

theorem small (hsmall : ∀ i, p.δ 0 i < 3 / 4) :
    p.ξ 0 ≤ 160000000000000 * p.U 0 := by
  apply H.charge
  filter_upwards [H.reg.motion] with t hm ht
  have hall (i : Fin d) : p.δ t i ≤ 9 / 10 := by
    have hi := H.fast_bound i ht.1
    unfold window at ht
    linarith [ht.2, hsmall i]
  have he : 1 / 2 ≤ exp (-6*t) := by
    unfold window at ht
    linarith [ht.2, Real.add_one_le_exp (-6*t)]
  linarith only [H.xi_motion ht.1, xi_nonneg H.reg le_rfl,
    mul_le_mul_of_nonneg_right he (xi_nonneg H.reg le_rfl),
    force_small H.reg ht.1 (hm ht.1) (H.xi_le t ht.1) hall]

theorem rest (hj : 3 / 4 ≤ p.δ 0 j) :
    p.ξ 0 - p.δ 0 j ≤ 160000000000000 * p.U 0 := by
  apply H.charge
  filter_upwards [H.reg.motion] with t hm ht
  have he : 1 / 2 ≤ exp (-6*t) := by
    unfold window at ht
    linarith [ht.2, Real.add_one_le_exp (-6*t)]
  have hn := sub_nonneg.mpr (xi_ge H.reg le_rfl j)
  linarith only [H.rest_motion j ht.1, hn, mul_le_mul_of_nonneg_right he hn,
    dispersion H.reg ht.1 (hm ht.1) (H.xi_le t ht.1) (H.stays_large hj ht)]

theorem active (hj : 3 / 4 ≤ p.δ 0 j) : ∀ᵐ t, t ∈ Icc 0 window →
    (1 - p.δ t j)^2 + (1 - 2 * p.α t j) ≤ 1000000000 * p.K t := by
  filter_upwards [H.reg.motion, H.step] with t hm hs ht
  have ha := (Finset.single_le_sum (fun i _ => ((hs ht.1).rate i).1) (Finset.mem_univ j)).trans
    (sub_nonneg.mp (hs ht.1).potential.1)
  have hd := force_large H.reg ht.1 (hm ht.1) (H.xi_le t ht.1) (H.stays_large hj ht) ha
  linarith only [hd, xi_ge H.reg ht.1 j]

theorem rapid (hj : 3 / 4 ≤ p.δ 0 j) {t : ℝ} (ht : t ∈ Icc 0 window)
    (hdrop : 1 - p.δ t j < (1 - p.δ 0 j) / 2) :
    (1 - p.δ 0 j) ^ 2 ≤ 160000000000000 * p.U 0 := by
  let r := 1 - p.δ 0 j
  let s := r / 8
  have hr : 0 ≤ r := sub_nonneg.mpr (H.reg.increments 0 le_rfl j).2
  have hs : 0 ≤ s := by unfold s; positivity
  have hst : s ≤ t := by unfold s r; linarith [H.fast_bound j ht.1, ht.1]
  have h0 := inc (budget_ac H.reg) (RayAC.const 0) le_rfl hs (by
    filter_upwards [H.decline, H.reg.motion] with u hd hm hu
    have hk := (Path.forcing_sign H.reg hu.1 (hm hu.1) (H.xi_le u hu.1)).1
    rw [deriv_const]
    linarith only [hd ⟨hu.1, hu.2.trans (hst.trans ht.2)⟩, mul_nonneg hu.1 hk])
  rw [budget_zero] at h0
  have hcost := inc (budget_ac H.reg) ((RayAC.const (-r / 32000000000)).mul (H.ac j)) hs hst
    (by
      filter_upwards [H.decline, H.active hj, H.step, H.reg.motion] with u hd ha hstep hm hu
      have hu' : u ∈ Icc 0 window := ⟨hs.trans hu.1, hu.2.trans ht.2⟩
      have hα : 0 ≤ 1 - 2 * p.α u j := by linarith [alpha_half (hm hu'.1) j]
      have hδ := (H.reg.increments u hu'.1 j).2
      have hv : (1 + p.δ u j) * (p.δ u j - 2 * p.α u j) ≤ 2 * (1 - 2 * p.α u j) := by
        apply (mul_le_mul_of_nonneg_left
          (show p.δ u j - 2 * p.α u j ≤ 1 - 2 * p.α u j by linarith)
          (show 0 ≤ 1 + p.δ u j by linarith [(H.reg.increments u hu'.1 j).1])).trans
        exact mul_le_mul_of_nonneg_right (by linarith) hα
      have he := ((hstep hu'.1).move j).const_mul (-r / 32000000000)
      rw [show deriv (fun x => -r / 32000000000 * p.δ x j) u = _ from he.deriv]
      have hm1 : r / 8 ≤ u := hu.1
      linarith only [hd hu', mul_le_mul_of_nonneg_left (ha hu') hu'.1,
        mul_nonneg hu'.1 (sq_nonneg (1 - p.δ u j)), mul_le_mul_of_nonneg_right hm1 hα,
        mul_le_mul_of_nonneg_left hv hr])
  have hi : r / 4 ≤ p.δ t j - p.δ s j := by
    have h := H.fast_bound j hs
    change p.δ s j ≤ p.δ 0 j + 2 * (r / 8) at h
    unfold r at h ⊢
    linarith only [h, hdrop]
  change r ^ 2 ≤ _
  linarith only [h0, hcost, budget_nonneg H.reg ht.1 (H.xi_le t ht.1),
    mul_le_mul_of_nonneg_left hi hr, (Path.system H.reg).comparison.1]

theorem square (hj : 3 / 4 ≤ p.δ 0 j) :
    (1 - p.δ 0 j) ^ 2 ≤ 160000000000000 * p.U 0 := by
  by_cases hh : ∀ t ∈ Icc 0 window, (1 - p.δ 0 j) / 2 ≤ 1 - p.δ t j
  · apply H.charge
    filter_upwards [H.active hj, H.reg.motion] with t h hm ht
    have hn := sub_nonneg.mpr (H.reg.increments 0 le_rfl j).2
    linarith only [h ht, alpha_half (hm ht.1) j,
      pow_le_pow_left₀ (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2)) (hh t ht) 2]
  push Not at hh
  obtain ⟨t,ht,h⟩ := hh
  exact H.rapid hj ht h

end Diagonal

def constant : ℝ := 320000000000000 * exp 2

theorem constant_pos : 0 < constant := by unfold constant; positivity

theorem initial_slack (H : Diagonal p) (hq : 0 < p.q 0)
    (hmax : ∀ i, p.δ 0 i ≤ p.δ 0 j) :
    Stability.initial (p.ξ 0) (p.δ 0 j) ≤ constant * log (p.P 0 / (3 * p.q 0)) := by
  have hh := gap_bound H.reg (H.xi_le 0 le_rfl) hq
  unfold Stability.initial constant
  split
  next h =>
    linarith only [H.small (fun i => (hmax i).trans_lt h), hh, (Path.system H.reg).comparison.1]
  next h =>
    have hj := le_of_not_gt h
    linarith only [H.rest hj, H.square hj, hh]

end Fibers.Slack
