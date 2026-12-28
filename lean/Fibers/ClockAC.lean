-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Clock
public import Fibers.Regularity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Fibers.Clock
open Global
variable {d : ℕ} {p : Profile d} (reg : p.Regular)

include reg

theorem image_clock_Ioc {b : ℝ} (hb : 0 ≤ b) :
    p.clock '' Ioc 0 b = Ioc 0 (p.clock b) := by
  have hm := strictMonoOn_clock reg
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨clock_pos reg ht.1,hm.monotoneOn ht.1.le hb ht.2⟩
  · intro hx
    have hu := clock_mem reg hb
    have hax : x ∈ p.L.axis := by
      cases hL : p.L with
      | finite c =>
        rw [hL] at hu
        exact ⟨hx.1.le,hx.2.trans_lt hu.2⟩
      | infinite => exact hx.1.le
    have hx0 := logSurvival_nonneg reg hax
    have ht := clock_logSurvival reg hax
    refine ⟨_, ⟨?_,?_⟩,ht⟩
    · exact hx0.lt_of_ne (by intro h; rw [← h, clock_zero reg] at ht; exact hx.1.ne ht)
    · exact (hm.le_iff_le hx0 hb).mp (ht.le.trans hx.2)

theorem clock_ac : RayAC p.clock 0 := by
  intro b hb
  have hi : IntervalIntegrable (fun t => p.z (p.clock t)) volume 0 b :=
    (continuousOn_z_clock reg).mono (show uIcc 0 b ⊆ Ici 0 by
      rw [uIcc_of_le hb]; exact Icc_subset_Ici_self) |>.intervalIntegrable
  apply (hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)).congr
  rw [uIcc_of_le hb]
  intro t ht
  simpa only [zero_add, clock_zero reg, sub_zero] using (clock_add_sub reg le_rfl ht.1).symm

theorem comp_ac {f : ℝ → ℝ} (h : p.L.localAC f) : RayAC (fun t => f (p.clock t)) 0 := by
  let g := fun u => |p.z (p.clock u)| • deriv f (p.clock u)
  have hd (b : ℝ) : ∀ u ∈ Ioc 0 b,
      HasDerivWithinAt p.clock (p.z (p.clock u)) (Ioc 0 b) u :=
    fun _ hu => (hasDerivAt_clock reg hu.1).hasDerivWithinAt
  have hi (b : ℝ) : InjOn p.clock (Ioc 0 b) :=
    (strictMonoOn_clock reg).injOn.mono (fun _ ht => ht.1.le)
  intro b hb
  have ht := (h _ (clock_mem reg hb)).intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (axis_nonneg (clock_mem reg hb)),
    ← image_clock_Ioc reg hb, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioc (hd b) (hi b)] at ht
  have hgi : IntervalIntegrable g volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr ht
  have hac := hgi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply (hac.add (RayAC.const (f 0) b hb)).congr
  rw [uIcc_of_le hb]
  intro t hτ
  change (∫ u in (0:ℝ)..t, g u) + f 0 = f (p.clock t)
  rw [intervalIntegral.integral_of_le hτ.1]
  have hτ' := clock_mem reg hτ.1
  have heq := (h _ hτ').integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le (axis_nonneg hτ'), ← image_clock_Ioc reg hτ.1,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc (hd t) (hi t)] at heq
  exact eq_sub_iff_add_eq.mp heq

/-- The inverse map is differentiable on the open axis, so replacing x by
its clock value preserves every almost-everywhere derivative identity. -/
theorem ae_clock {P : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict p.L.axis, P x) :
    ∀ᵐ t : ℝ, 0 ≤ t → P (p.clock t) := by
  let s := {x : ℝ | x ∈ p.L.axis ∧ 0 < x ∧ ¬P x}
  have hs : volume s = 0 := by
    suffices he : ∀ᵐ x : ℝ, x ∉ s by simpa only [ae_iff, not_not, ofPred_mem_eq] using he
    filter_upwards [(ae_restrict_iff' (measurableSet_axis p.L)).mp h] with x hx
    exact fun h' => h'.2.2 (hx h'.1)
  have hd : DifferentiableOn ℝ p.logSurvival s :=
    fun _ hx => (hasDerivAt_logSurvival reg hx.1 hx.2.1).differentiableAt.differentiableWithinAt
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hs
  have hne : ∀ᵐ t : ℝ, t ∉ p.logSurvival '' s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  filter_upwards [hne, volume.ae_ne (0:ℝ)] with t ht ht' ht0
  by_contra hp
  exact ht ⟨p.clock t,⟨clock_mem reg ht0,clock_pos reg (ht0.lt_of_ne ht'.symm),hp⟩,
    logSurvival_clock reg ht0⟩

theorem ae_derivative_of_comp {f : ℝ → ℝ} (hf : RayAC (fun t => f (p.clock t)) 0) :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (fun s => f (p.clock s))
      (p.z (p.clock t) * deriv f (p.clock t)) t := by
  filter_upwards [hf.ae_diff,volume.ae_ne (0:ℝ)] with t ht ht' ht0
  have hp := ht0.lt_of_ne ht'.symm
  have hx := clock_mem reg ht0
  have h' : DifferentiableAt ℝ (fun u => f (p.clock u)) (p.logSurvival (p.clock t)) := by
    rw [logSurvival_clock reg ht0]
    exact ht ht0
  have hg := h'.comp (p.clock t) (hasDerivAt_logSurvival reg hx (clock_pos reg hp)).differentiableAt
  have hdf : DifferentiableAt ℝ f (p.clock t) := by
    apply hg.congr_of_eventuallyEq
    filter_upwards [axis_mem_nhds hx (clock_pos reg hp)] with u hu
    simp only [Function.comp_apply, clock_logSurvival reg hu]
  simpa only [Function.comp_def, mul_comm] using hdf.hasDerivAt.comp t (hasDerivAt_clock reg hp)

theorem ae_derivative {f : ℝ → ℝ} (hf : p.L.localAC f) :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (fun s => f (p.clock s))
      (p.z (p.clock t) * deriv f (p.clock t)) t :=
  ae_derivative_of_comp reg (comp_ac reg hf)

end Fibers.Clock
