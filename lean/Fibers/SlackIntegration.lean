-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Comparison
public import Fibers.SlackPointwise

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Pointwise

variable {d : ℕ} {p : Fibers.Path d} {x b : ℝ}

theorem xi_bound (reg : p.Regular) (hD : ∀ x, 0 ≤ x → p.D x = 0)
    (hbd : ∃ B, ∀ x, 0 ≤ x → p.Dstar x ≤ B) (hx : 0 ≤ x) : p.ξ x ≤ 2 := by
  obtain ⟨B, hB⟩ := hbd
  apply neg_le_neg_iff.mp
  change -(2 : ℝ) ≤ (-p.ξ) x
  refine bounded_below_comparison (fun y hy => (reg.total.tail hx y hy).neg)
    ⟨-((d : ℝ) + B), ?_⟩ ?_
  · intro t ht
    have he : p.η t ≤ d := by
      simpa [Path.η] using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (reg.increments t (hx.trans ht) i).2)
    exact neg_le_neg (add_le_add he (hB t (hx.trans ht)))
  filter_upwards [reg.motion] with t hm ht _
  have h := hm (hx.trans ht)
  rw [deriv.neg, Pi.neg_apply, h.total.deriv, hD t (hx.trans ht)]
  have hh : 0 ≤ ∑ i, (p.δ t i ^ 2 - 2 * (p.δ t i * p.α t i) + p.α t i ^ 2) :=
    Finset.sum_nonneg fun i _ => by linarith only [sq_nonneg (p.δ t i - p.α t i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  unfold Path.σ Path.t
  linarith only [hh, h.slope, (slope_bounds h.slope).2, sq_nonneg (p.a t - 1)]

/-- The two backward equations can be integrated in a single step. -/
def budget (p : Fibers.Path d) (x : ℝ) := exp (-3 * x) * (p.U x + x * p.W x)

theorem ac_id : RayAC (fun t : ℝ => t) 0 :=
  fun _ _ => contDiffOn_id.absolutelyContinuousOnInterval

theorem budget_ac (reg : p.Regular) : RayAC (budget p) 0 :=
  (((RayAC.const (-3)).mul ac_id).exp).mul
    ((Path.system reg).U_ac.add (ac_id.mul (Path.system reg).W_ac))

theorem budget_zero (p : Fibers.Path d) : budget p 0 = p.U 0 := by simp [budget]

theorem budget_nonneg (reg : p.Regular) (hx : 0 ≤ x) (hu : p.ξ x ≤ 2) :
    0 ≤ budget p x := by
  obtain ⟨ha,hb⟩ := (Path.system reg).global_comparison x hx
  exact mul_nonneg (exp_pos _).le (add_nonneg ha (mul_nonneg hx (hb hu)))

theorem budget_deriv (reg : p.Regular) (hu : ∀ x, 0 ≤ x → p.ξ x ≤ 2) :
    ∀ᵐ x, 0 ≤ x → deriv (budget p) x ≤ -(exp (-3*x) * (x * p.K x)) := by
  have hs := Path.system reg
  filter_upwards [hs.forcing, hs.U_ac.ae_diff, hs.W_ac.ae_diff] with x hf hU hW hx
  have h := hf hx (hu x hx)
  obtain ⟨hn, hw⟩ := hs.global_comparison x hx
  have hd := ((hasDerivAt_id' x).const_mul (-3 : ℝ)).exp.mul
    ((hU hx).hasDerivAt.add ((hasDerivAt_id' x).mul (hW hx).hasDerivAt))
  have hu' : deriv p.U x ≤ 3 * p.U x - p.W x := by
    linarith only [h.U_eq, mul_nonneg h.a_nonneg hn, mul_nonneg h.D_nonneg h.P_pos.le]
  have hw' : deriv p.W x ≤ 3 * p.W x - p.K x := by
    have hz := hw (hu x hx)
    linarith only [h.W_eq, hz, mul_nonneg h.a_nonneg hz,
      mul_le_mul_of_nonneg_right (P_ge_one reg hx) h.K_nonneg,
      mul_nonneg h.P_pos.le (mul_nonneg (sub_nonneg.mpr (hu x hx)) h.D_nonneg)]
  have hde : deriv (budget p) x = exp (-3*x) *
      (deriv p.U x - 3*p.U x + p.W x + x*(deriv p.W x - 3*p.W x)) := by
    change deriv (fun t => exp (-3 * t) * (p.U t + t * p.W t)) x = _
    exact hd.deriv.trans (by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  rw [hde, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [hu', mul_le_mul_of_nonneg_left hw' hx]

theorem gap_bound (reg : p.Regular) (hu : p.ξ 0 ≤ 2) (hq : 0 < p.q 0) :
    p.U 0 ≤ exp 2 * log (p.P 0 / (3 * p.q 0)) := by
  have hp : 0 < p.P 0 := exp_pos _
  have hpp : p.P 0 ≤ exp 2 := exp_le_exp.mpr (by linarith [(Path.bounds reg le_rfl).1])
  have h3 : 0 < 3 * p.q 0 := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos h3 hp)
  rw [← inv_div, Real.log_inv] at hh
  have hlog := Real.log_nonneg ((one_le_div h3).mpr (Path.comparison reg))
  apply le_trans _ (mul_le_mul_of_nonneg_right hpp hlog)
  have hi := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_sub, inv_div, mul_div_cancel₀ _ hp.ne'] at hi
  unfold Path.U
  linarith

/-- The forcing is integrable on compact time intervals. The derivatives of
ξ and Xi recover the rate and the scalar product a.e., even though the
individual spectral entries in a general Path need not be measurable. -/
theorem forcing_integrable (reg : p.Regular) (hb : 0 ≤ b) :
    IntervalIntegrable p.K volume 0 b := by
  have hsub : uIcc 0 b ⊆ Ici (0:ℝ) := by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self
  have cx := (reg.total b hb).continuousOn
  have cd := reg.gap.mono hsub
  have ci := (reg.defect b hb).continuousOn
  have cp : ContinuousOn p.P (uIcc 0 b) := (cx.sub ci).rexp
  have ix : IntervalIntegrable (deriv p.ξ) volume 0 b :=
    (reg.total b hb).intervalIntegrable_deriv
  have ii : IntervalIntegrable (deriv p.Xi) volume 0 b :=
    (reg.defect b hb).intervalIntegrable_deriv
  let A := fun t => (p.ξ t - p.D t - deriv p.ξ t + deriv p.Xi t) * (1 / 2)
  have ia : IntervalIntegrable A volume 0 b :=
    ((((cx.sub cd).intervalIntegrable).sub ix).add ii).mul_const _
  have c0 : ContinuousOn (fun t => 6 - 4*p.ξ t + p.ξ t ^ 2 - 6/p.P t) (uIcc 0 b) :=
    ((continuousOn_const.sub (continuousOn_const.mul cx)).add (cx.pow 2)).sub
      (continuousOn_const.div cp (fun t _ => (exp_pos _).ne'))
  have hi : IntervalIntegrable (fun t => 6 - 4*p.ξ t + p.ξ t ^ 2 - 6/p.P t +
      (1-p.ξ t) * A t + deriv p.Xi t) volume 0 b :=
    (c0.intervalIntegrable.add (ia.continuousOn_mul (continuousOn_const.sub cx))).add ii
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_of_ae reg.motion, ae_restrict_mem measurableSet_Icc] with t hm ht
  unfold A Path.K slack
  rw [(hm ht.1).total.deriv, (hm ht.1).defect.deriv]
  ring

/-- Equation (stabintegration), including the exponential constant. -/
theorem integration (reg : p.Regular) (hu : ∀ x, 0 ≤ x → p.ξ x ≤ 2)
    (hq : 0 < p.q 0) (hb : 0 ≤ b) :
    exp (-2-3*b) * (∫ x in (0:ℝ)..b, x * p.K x) ≤ log (p.P 0 / (3 * p.q 0)) := by
  have hgb := gap_bound reg (hu 0 le_rfl) hq
  have hi : IntervalIntegrable (fun x => x * p.K x) volume 0 b :=
    (forcing_integrable reg hb).continuousOn_mul continuousOn_id
  have ha := budget_ac reg b hb
  have h := intervalIntegral.integral_mono_ae_restrict hb ha.intervalIntegrable_deriv
    (hi.const_mul (-exp (-3*b))) (by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [budget_deriv reg hu, reg.motion] with x hd hm hx
      have hk := (Path.forcing_sign reg hx.1 (hm hx.1) (hu x hx.1)).1
      apply (hd hx.1).trans
      rw [neg_mul (exp _)]
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by linarith [hx.2])) (mul_nonneg hx.1 hk)))
  rw [ha.integral_deriv_eq_sub, budget_zero, intervalIntegral.integral_const_mul] at h
  rw [sub_eq_add_neg, ← neg_mul, exp_add, exp_neg, mul_assoc, inv_mul_le_iff₀ (exp_pos _)]
  linarith only [h, budget_nonneg reg hb (hu b hb), hgb]

end Fibers.Slack
