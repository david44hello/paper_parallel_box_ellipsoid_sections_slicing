-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackConditions
public import Fibers.SlackInitial

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

namespace Box
variable (P : Stability.HalfProfile L V f) (j : Fin d) {t s : ℝ}
include P j

theorem good_clock :
    ∀ᵐ t, 0 ≤ t → Good V f ((box L V f).clock t) := by
  apply ae_clock (regular P j)
  exact (ae_restrict_iff' measurableSet_Ico).mpr (good_ae P)

theorem displacement (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let p := box L V f
    p.z (p.clock t) * (1 - exp (-s)) ≤ p.clock (t+s) - p.clock t := by
  let p := box L V f
  have reg := regular P j
  have hx := clock_mem reg ht
  have hc : ContinuousOn (fun w => p.z (p.clock (t+w))) (Ici 0) :=
    (continuousOn_z_clock reg).comp (continuous_const.add continuous_id).continuousOn
      (fun _ hw => add_nonneg ht hw)
  have hi : IntervalIntegrable (fun w => p.z (p.clock (t+w))) volume 0 s :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hs]; exact hc.mono Icc_subset_Ici_self)
  dsimp only
  rw [clock_add_sub reg ht hs]
  calc
    _ = ∫ w in (0:ℝ)..s, p.z (p.clock t) * exp (-w) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]
      simp [p]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hs (Continuous.intervalIntegrable (by fun_prop) _ _)
        hi (fun u hu => ?_)
      have hy := clock_mem reg (add_nonneg ht hu.1)
      have hxy := (strictMonoOn_clock reg).monotoneOn ht (add_nonneg ht hu.1)
        (le_add_of_nonneg_right hu.1)
      change p.z (p.clock t) * _ ≤ p.z (p.clock (t+u))
      rw [Profile.z, Profile.z, mass_clock_add reg ht hu.1, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (mass_pos reg hx).le (exp_pos _).le)
        (reg.hpos _ hy) (density_anti P hx hy hxy)

omit P j in
private theorem exp_int {k : ℝ} (hk : k < 0) :
    IntegrableOn (fun u => exp (k*u)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi hk _

omit P j in
private theorem exp1 : IntegrableOn (fun u => exp (-u)) (Ici 0) := by
  simpa using exp_int (show (-1:ℝ) < 0 by norm_num)

theorem mean_id (ht : 0 ≤ t) :
    let p := box L V f
    p.z (p.clock t) / 2 ≤ p.avg (p.clock t) id - p.clock t := by
  let p := box L V f
  let x := p.clock t
  have reg := regular P j
  have hx : x ∈ Ico 0 L := clock_mem reg ht
  have hi : IntegrableOn (fun s => exp (-s) * id (p.clock (t+s))) (Ici 0) :=
    (integrableOn_clock_iff reg ht id).mp
      ((integrableOn_h_mul_id reg (scale_antitone reg (conditions P j))).mono_set (tail_subset hx))
  have hi1 : IntegrableOn (fun s => exp (-s) * (x + p.z x)) (Ici 0) := exp1.mul_const _
  have hi2 : IntegrableOn (fun s => exp (-2*s) * p.z x) (Ici 0) :=
    (exp_int (by norm_num : (-2:ℝ) < 0)).mul_const _
  have hh := integral_mono_ae (hi1.sub hi2) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs' : 0 ≤ s := hs
    have hd : p.z x * (1 - exp (-s)) ≤ p.clock (t+s) - x := displacement P j ht hs'
    simp only [Pi.sub_apply, id_eq, show (-2:ℝ)*s = -s + -s by ring, exp_add]
    linarith only [mul_le_mul_of_nonneg_left hd (exp_pos (-s)).le])
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hi1 hi2, integral_mul_const, integral_mul_const,
    integral_Ici_eq_integral_Ioi (f := fun s => exp (-s)), integral_exp_neg_Ioi,
    integral_Ici_eq_integral_Ioi (f := fun s => exp (-2*s)),
    integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)] at hh
  norm_num at hh
  change p.z x / 2 ≤ p.avg (p.clock t) id - x
  rw [avg_clock reg ht]
  simp only [id_eq]
  linarith only [hh]

theorem speedV (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let p := box L V f
    V (p.clock (t+s)) - V (p.clock t) ≤ s := by
  have reg := regular P j
  have hac := comp_ac reg (acV P)
  have h := inc hac ac_id ht (le_add_of_nonneg_right hs) (by
    filter_upwards [ae_derivative reg (acV P), good_clock P j,
      slope_mem reg (conditions P j), volume.ae_ne (0:ℝ)] with u hd hg ha hn hu
    have hu0 := ht.trans hu.1
    have hx := clock_mem reg hu0
    have hx0 := clock_pos reg (hu0.lt_of_ne hn.symm)
    have hi := (ha hu0).2
    rw [a_eq P hx (hg hu0) hx0] at hi
    rw [(hd hu0).deriv, (hasDerivAt_id' u).deriv]
    apply le_trans _ hi
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => rate_nonneg P hx (hg hu0) hx0 i)) (z_pos reg hx).le)
  simpa only [add_sub_cancel_left] using h

theorem mean_V (ht : 0 ≤ t) :
    let p := box L V f
    p.avg (p.clock t) V - V (p.clock t) ≤ 1 := by
  let p := box L V f
  have reg := regular P j
  have hx : p.clock t ∈ Ico 0 L := clock_mem reg ht
  have hi := (integrableOn_clock_iff reg ht V).mp
    ((integrableOn_h_mul_V reg).mono_set (tail_subset hx))
  have hi1 : IntegrableOn (fun s => exp (-s) * V (p.clock t)) (Ici 0) := exp1.mul_const _
  have hi2 : IntegrableOn (fun s => exp (-s) * s) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hh := Real.GammaIntegral_convergent (show 0 < (2:ℝ) by norm_num)
    norm_num at hh
    exact hh
  have he : (∫ s in Ici (0:ℝ), exp (-s) * s) = 1 := by
    rw [integral_Ici_eq_integral_Ioi]
    have hh := Real.Gamma_eq_integral (show 0 < (2:ℝ) by norm_num)
    norm_num at hh
    exact hh.symm
  have hh := integral_mono_ae hi (hi1.add hi2) (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hd : V (p.clock (t+s)) - V (p.clock t) ≤ s := speedV P j ht hs
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left hd (exp_pos (-s)).le])
  simp only [Pi.add_apply] at hh
  rw [integral_add hi1 hi2, he, integral_mul_const, integral_Ici_eq_integral_Ioi
    (f := fun s => exp (-s)), integral_exp_neg_Ioi, neg_zero, exp_zero, one_mul] at hh
  dsimp only
  rw [avg_clock reg ht, sub_le_iff_le_add, add_comm (1:ℝ)]
  exact hh

end Box

end Fibers.Slack
