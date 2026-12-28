-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.ClockAC
public import Fibers.ClockMoments
public import Fibers.SpectralOperator
public import Fibers.Comparison

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace Fibers
open Global Clock
variable {d : ℕ}

/-- Conditional expectations parametrized by their logarithmic survival time. -/
def Profile.tailData (p : Profile d) : Tail d where
  x := p.clock
  z := p.z ∘ p.clock
  logh := fun t => Real.log (p.h (p.clock t))
  V := p.V ∘ p.clock
  EV := fun t => p.avg (p.clock t) p.V
  Et := fun t => p.avg (p.clock t) id
  Et2 := fun t => p.avg (p.clock t) (fun s => s^2)
  M := p.M ∘ p.clock
  A := p.A ∘ p.clock
  a := p.a ∘ p.clock

namespace Clock
variable {p : Profile d} (reg : p.Regular)
include reg

theorem logh_ac : RayAC p.tailData.logh 0 :=
  (comp_ac reg reg.ac_h).log (fun _ ht => reg.hpos _ (clock_mem reg ht))

theorem logh_motion :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt p.tailData.logh (-p.a (p.clock t)) t := by
  have h := ae_derivative_of_comp reg (f := fun x => Real.log (p.h x)) (logh_ac reg)
  simpa only [Profile.a, Profile.tailData, neg_neg] using h

theorem scale_eq {t : ℝ} (ht : 0 ≤ t) :
    p.z (p.clock t) = p.mass 0 * Real.exp (-t - p.tailData.logh t) := by
  rw [Profile.z, mass_clock reg ht, Real.exp_sub, ← mul_div_assoc]
  simp only [Profile.tailData, Real.exp_log (reg.hpos _ (clock_mem reg ht))]

theorem scale_ac : RayAC (p.z ∘ p.clock) 0 := by
  have hm : RayAC (fun t : ℝ => -t) 0 :=
    fun _ _ => (show ContDiffOn ℝ 1 (fun t : ℝ => -t) _ by fun_prop).absolutelyContinuousOnInterval
  exact ((RayAC.const _).mul (hm.sub (logh_ac reg)).exp).congr_ray fun _ ht => (scale_eq reg ht).symm

theorem scale_motion :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (p.z ∘ p.clock)
      ((p.a (p.clock t)-1)*p.z (p.clock t)) t := by
  filter_upwards [logh_motion reg, volume.ae_ne (0:ℝ)] with t ht ht' ht0
  have hd := (((hasDerivAt_id' t).neg.sub (ht ht0)).exp).const_mul (p.mass 0)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ici_mem_nhds (ht0.lt_of_ne ht'.symm)] with s hs using scale_eq reg hs
  · simp only [Pi.sub_apply, Pi.neg_apply, scale_eq reg ht0]
    ring

theorem matrix_motion :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (p.M ∘ p.clock) (p.dotM (p.clock t)) t := by
  have hi := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_derivative reg (reg.ac_M i j)
  filter_upwards [hi] with t ht ht0
  exact Det.hasDerivAt_matrix_iff.mpr fun i j => ht i j ht0

theorem slope_mem (cond : p.Conditions) :
    ∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_clock reg cond.slope, ae_clock reg (Spectral.dotM_isSymm_ae reg)]
    with t hs hv ht
  have h := (Spectral.relative_trace_sq (reg.matrix _ (clock_mem reg ht)) (hv ht)).1
  have hsq : 0 ≤ p.slopeSq (p.clock t) := div_nonneg h (by norm_num)
  have hn := hsq.trans (hs ht)
  constructor <;> nlinarith [sq_nonneg (p.a (p.clock t)),sq_nonneg (1-p.a (p.clock t))]

theorem scale_antitone (cond : p.Conditions) : AntitoneOn (p.z ∘ p.clock) (Ici 0) := by
  intro a ha b _ hab
  have hc := ((scale_ac reg).tail ha) b hab
  have hd : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv (p.z ∘ p.clock) t ≤ 0 := by
    filter_upwards [slope_mem reg cond, scale_motion reg] with t ht hm ht'
    have hn : 0 ≤ t := le_trans ha ht'.1
    rw [(hm hn).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht hn).2)
      (z_pos reg (clock_mem reg hn)).le
  have hi := intervalIntegral.integral_mono_ae_restrict hab hc.intervalIntegrable_deriv
    (intervalIntegrable_const (c := (0 : ℝ))) ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  rw [hc.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_zero] at hi
  exact sub_nonpos.mp hi

theorem profile_second_moment (cond : p.Conditions) :
    IntegrableOn (fun t => p.h t * t^2) p.L.axis :=
  integrableOn_h_mul_sq reg (scale_antitone reg cond)

theorem sign_iff (hA : 0 < (p.A 0).det) :
    let q := (p.tailData.Et2 0 - 2*p.tailData.x 0*p.tailData.Et 0 + p.tailData.x 0^2) /
      p.tailData.z 0^2
    (p.lhs ≤ p.rhs ↔ 3*q ≤ Real.exp (p.tailData.logP 0)) ∧
    (p.lhs = p.rhs ↔ 3*q = Real.exp (p.tailData.logP 0)) := by
  have hh := reg.hpos 0 reg.interval
  have hp := mass_pos reg reg.interval
  simp only [Profile.tailData, Tail.logP, Function.comp_apply, clock_zero reg, mul_zero,
    zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Profile.z,
    Real.exp_sub, Real.exp_add, Real.exp_log hA,
    Profile.lhs, Profile.rhs]
  rw [show (2:ℝ)*Real.log (p.h 0) = Real.log (p.h 0) + Real.log (p.h 0) by ring,
    Real.exp_add, Real.exp_log hh]
  constructor <;> field_simp

end Clock
end Fibers
