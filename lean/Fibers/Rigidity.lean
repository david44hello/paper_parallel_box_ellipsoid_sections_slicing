-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Sign
public import Fibers.Taper
public import Fibers.SpectralRigid

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology Matrix

namespace Fibers.Profile
open Global Clock

private theorem ray_constant {f : ℝ → ℝ} (hac : RayAC f 0)
    (hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hz : ∀ᵐ u : ℝ, u ∈ uIcc 0 t → HasDerivAt f 0 u := by
    filter_upwards [hd,volume.ae_ne (0:ℝ)] with u hu hn hu'
    rw [uIcc_of_le ht] at hu'
    exact hu (hu'.1.lt_of_ne hn.symm)
  obtain ⟨c,hc⟩ := (hac t ht).const_of_ae_hasDerivAt_zero hz
  exact (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm

variable {d : ℕ} {p : Profile d} (reg : p.Regular)
include reg

private theorem constant_matrix (he : ∀ x ∈ p.L.axis, p.A x = p.M x) :
    ∀ x ∈ p.L.axis, p.M x = p.M 0 := by
  intro x hx
  rw [← he x hx, ← he 0 reg.interval]
  ext i j
  let f := fun t => p.A (p.clock t) i j
  have hf : RayAC f 0 := average_matrix_ac reg i j
  have hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt f 0 t := by
    filter_upwards with t ht
    have h := Det.hasDerivAt_entry (average_matrix_motion reg ht) i j
    have he' : p.tailData.A t = p.tailData.M t := he _ (clock_mem reg ht.le)
    rw [he',sub_self, Matrix.zero_apply] at h
    exact h
  simpa only [f, clock_logSurvival reg hx, clock_zero reg] using
    ray_constant hf hd (logSurvival_nonneg reg hx)

private theorem finite_of_constant (hv : ∀ x ∈ p.L.axis, p.V x = p.V 0)
    (hd : ∀ x ∈ p.L.axis, p.D x = 0) (hm : ∀ x ∈ p.L.axis, p.M x = p.M 0) :
    ∃ b, p.L = .finite b := by
  cases hL : p.L with
  | finite b => exact ⟨b,rfl⟩
  | infinite =>
    have hh (x : ℝ) (hx : 0 ≤ x) : p.h x = p.h 0 := by
      have hx' : x ∈ p.L.axis := by rw [hL]; exact hx
      have he := hd x hx'
      have h0 := hd 0 reg.interval
      unfold D at he h0
      rw [hm x hx',hv x hx'] at he
      exact Real.log_injOn_pos (reg.hpos _ hx') (reg.hpos _ reg.interval) (by linarith)
    let b := p.mass 0 / p.h 0
    have hb : 0 < b := z_pos reg reg.interval
    have hx : b ∈ p.L.axis := by rw [hL]; exact hb.le
    have hint : (∫ t in (0:ℝ)..b, p.L.axis.indicator p.h t) = p.mass 0 := by
      have he : EqOn (p.L.axis.indicator p.h) (fun _ => p.h 0) (uIcc 0 b) := by
        rw [uIcc_of_le hb.le]
        intro t ht
        have ht' : t ∈ p.L.axis := by rw [hL]; exact ht.1
        exact (indicator_of_mem ht' p.h).trans (hh t ht.1)
      rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      exact div_mul_cancel₀ _ (reg.hpos _ reg.interval).ne'
    have hp := mass_pos reg hx
    rw [mass_eq_sub_integral reg hb.le, hint, sub_self] at hp
    exact (lt_irrefl _ hp).elim

private theorem logh_half (ha : ∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) = 1/2)
    {t : ℝ} (ht : 0 ≤ t) :
    p.tailData.logh t = Real.log (p.h 0) - t / 2 := by
  have hi : RayAC (fun t : ℝ => t) 0 :=
    fun _ _ => (show ContDiffOn ℝ 1 (fun t : ℝ => t) _ by fun_prop).absolutelyContinuousOnInterval
  have hac := (logh_ac reg).add (hi.mul (RayAC.const (1/2)))
  have hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt (fun u => p.tailData.logh u + u*(1/2)) 0 t := by
    filter_upwards [ha,logh_motion reg] with t hat ht' hpos
    refine ((ht' hpos.le).add ((hasDerivAt_id' t).mul_const (1/2))).congr_deriv ?_
    rw [hat hpos.le]
    ring
  have he := ray_constant hac hd ht
  simp only [tailData, clock_zero reg] at he ⊢
  linarith

private theorem clock_half (ha : ∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) = 1/2)
    {t : ℝ} (ht : 0 ≤ t) :
    p.clock t = 2*p.z 0 * (1 - Real.exp ((-1/2)*t)) := by
  have hac := (clock_ac reg).add ((RayAC.const 2).mul (scale_ac reg))
  have hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt (fun u => p.clock u + 2*p.z (p.clock u)) 0 t := by
    filter_upwards [ha,scale_motion reg] with t hat ht' hpos
    refine ((hasDerivAt_clock reg hpos).add ((ht' hpos.le).const_mul 2)).congr_deriv ?_
    rw [hat hpos.le]
    ring
  have he := ray_constant hac hd ht
  simp only [Function.comp_apply, clock_zero reg, zero_add] at he
  have hscale : p.z (p.clock t) = p.z 0 * Real.exp ((-1/2)*t) := by
    rw [scale_eq reg ht, logh_half reg ha ht,
      show -t - (Real.log (p.h 0) - t/2) = (-1/2)*t - Real.log (p.h 0) by ring,
      Real.exp_sub, Real.exp_log (reg.hpos _ reg.interval), z]
    ring
  rw [hscale] at he
  linarith

private theorem length_half (ha : ∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) = 1/2) :
    p.L = .finite (2*p.z 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp ((-1/2)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ) < 0))
  have ht : Tendsto p.clock atTop (𝓝 (2*p.z 0)) := by
    have ht' := ((tendsto_const_nhds (x := (1:ℝ))).sub he).const_mul (2*p.z 0)
    rw [sub_zero,mul_one] at ht'
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (clock_half reg ha ht).symm
  cases hL : p.L with
  | infinite =>
    obtain ⟨t,h1,h2⟩ := ((tendsto_clock_of_infinite reg hL |>.eventually
      (eventually_gt_atTop (2*p.z 0+1))).and (ht.eventually (gt_mem_nhds
        (show 2*p.z 0 < 2*p.z 0+1 by linarith)))).exists
    exact (not_lt_of_ge h1.le h2).elim
  | finite b =>
    have heq := tendsto_nhds_unique (tendsto_clock_of_finite reg hL |>.mono_right
      nhdsWithin_le_nhds) ht
    rw [heq]

theorem rigid_of_value (cond : p.Conditions) (he : p.lhs = p.rhs) : p.Rigid := by
  obtain ⟨ht,hs⟩ := equality_data reg cond he
  have hv := fun x hx => (ht x hx).1
  have hd := fun x hx => (ht x hx).2
  rcases hs with h | ⟨B,i,hM,hA⟩
  · have hconst := constant_matrix reg h
    obtain ⟨b,hb⟩ := finite_of_constant reg hv hd hconst
    exact ⟨b,hb,hv,hd,Or.inl hconst⟩
  obtain ⟨hb,ha,heq⟩ := Spectral.matrix_rigidity reg cond (integrableOn_h_mul_entry reg)
    B i hM hA
  refine ⟨_,length_half reg ha,hv,hd,Or.inr ⟨B,i,hb,?_⟩⟩
  intro x hx
  obtain ⟨t,ht0,rfl⟩ := surjOn_clock reg hx
  rw [heq t ht0]
  have hz : 2*p.z 0 ≠ 0 := ne_of_gt (by have := z_pos reg reg.interval; positivity)
  have hpow : (1 - p.clock t / (2*p.z 0))^2 = Real.exp (-t) := by
    rw [clock_half reg ha ht0,mul_div_cancel_left₀ _ hz,sub_sub_cancel, sq, ← Real.exp_add]
    congr 1
    ring
  rw [hpow]

omit reg in
/-- Theorem 2.1. -/
theorem profile : ProfileClaim := by
  intro n f h c
  exact ⟨(inequality h c).1,(inequality h c).2,rigid_of_value h c,value_of_rigid h⟩

end Fibers.Profile
