-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology

namespace Fibers

variable {d : ℕ}

/-- Logarithmic survival time, written as a difference for differentiation. -/
def Profile.logSurvival (p : Profile d) (x : ℝ) : ℝ :=
  log (p.mass 0) - log (p.mass x)

/-- Inverse on the actual axis. Its values are used only for nonnegative times. -/
def Profile.clock (p : Profile d) : ℝ → ℝ :=
  Function.invFunOn p.logSurvival p.L.axis

namespace Clock

variable {p : Profile d} {x τ : ℝ}

/-! ### Tail mass on finite and infinite axes -/

theorem measurableSet_axis (L : Length) : MeasurableSet L.axis := by
  cases L
  · exact measurableSet_Ico
  · exact measurableSet_Ici

theorem axis_nonneg {L : Length} (hx : x ∈ L.axis) : 0 ≤ x := by
  cases L
  · exact hx.1
  · exact hx

theorem axis_mem_nhds {L : Length} (hx : x ∈ L.axis) (h : 0 < x) : L.axis ∈ 𝓝 x := by
  cases L
  · exact Ico_mem_nhds h hx.2
  · exact Ici_mem_nhds h

theorem axis_exists_gt {L : Length} (hx : x ∈ L.axis) : ∃ y ∈ L.axis, x < y := by
  have hx₀ := axis_nonneg hx
  cases L with
  | finite b =>
    obtain ⟨y, hxy, hy⟩ := exists_between hx.2
    exact ⟨y, ⟨hx₀.trans hxy.le, hy⟩, hxy⟩
  | infinite =>
    obtain ⟨y, hxy⟩ := exists_gt x
    exact ⟨y, hx₀.trans hxy.le, hxy⟩

theorem tail_eq_inter (L : Length) (hx : 0 ≤ x) : L.tail x = Ici x ∩ L.axis := by
  cases L <;> ext t <;> simp only [Length.axis, Length.tail, mem_inter_iff, mem_Ico, mem_Ici] <;>
    grind

theorem continuousOn_h (reg : p.Regular) : ContinuousOn p.h p.L.axis := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := axis_exists_gt hx
  have h := (reg.ac_h y hy).continuousOn
  rw [uIcc_of_le (axis_nonneg hy)] at h
  apply (h x ⟨axis_nonneg hx, hxy.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
    with t ht ht'
  exact ⟨axis_nonneg ht, le_of_lt ht'⟩

theorem integrableOn_h (reg : p.Regular) : IntegrableOn p.h p.L.axis := by
  refine Integrable.mono' reg.integrable
    ((continuousOn_h reg).aestronglyMeasurable (measurableSet_axis _)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_axis p.L)] with t ht
  have h := (reg.hpos t ht).le
  rw [Real.norm_of_nonneg h]
  exact le_mul_of_one_le_right h
    (le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (reg.matrix t ht).posSemidef.trace_nonneg))

/-- The zero extension makes the same tail formula work at and beyond a finite endpoint. -/
theorem mass_eq_integral_Ici (p : Profile d) (hx : 0 ≤ x) :
    p.mass x = ∫ t in Ici x, p.L.axis.indicator p.h t := by
  rw [Profile.mass, setIntegral_indicator (measurableSet_axis _), tail_eq_inter _ hx]

private theorem integrable_density (reg : p.Regular) :
    Integrable (p.L.axis.indicator p.h) :=
  (integrable_indicator_iff (measurableSet_axis _)).2 (integrableOn_h reg)

theorem mass_eq_sub_integral (reg : p.Regular) (hx : 0 ≤ x) :
    p.mass x = p.mass 0 - ∫ t in (0 : ℝ)..x, p.L.axis.indicator p.h t := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq,
    mass_eq_integral_Ici p hx, mass_eq_integral_Ici p le_rfl]
  exact (intervalIntegral.integral_Ici_sub_Ici' (integrable_density reg).integrableOn
    (integrable_density reg).integrableOn).symm

theorem continuousOn_mass_Ici (reg : p.Regular) : ContinuousOn p.mass (Ici 0) :=
  (continuous_const.sub ((integrable_density reg).continuous_primitive 0)).continuousOn.congr
    fun _ hx => mass_eq_sub_integral reg hx

theorem continuousOn_mass (reg : p.Regular) : ContinuousOn p.mass p.L.axis :=
  (continuousOn_mass_Ici reg).mono fun _ hx => axis_nonneg hx

theorem hasDerivAt_mass (reg : p.Regular) (hx : x ∈ p.L.axis) (h : 0 < x) :
    HasDerivAt p.mass (-p.h x) x := by
  have hax := axis_mem_nhds hx h
  have heq : p.L.axis.indicator p.h =ᶠ[𝓝 x] p.h := by
    filter_upwards [hax] with t ht using indicator_of_mem ht _
  have hc := ((continuousOn_h reg).continuousAt hax).congr heq.symm
  have hi := integrable_density reg
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0)
    hi.intervalIntegrable hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  rw [indicator_of_mem hx] at hd
  apply (hd.const_sub (p.mass 0)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds h] with t ht using mass_eq_sub_integral reg ht

theorem strictAntiOn_mass (reg : p.Regular) : StrictAntiOn p.mass p.L.axis := by
  have hc : Convex ℝ p.L.axis := by
    cases p.L
    · exact convex_Ico _ _
    · exact convex_Ici _
  apply strictAntiOn_of_deriv_neg hc (continuousOn_mass reg)
  intro x hx
  have hx₀ : x ∈ interior (Ici (0 : ℝ)) :=
    interior_mono (show p.L.axis ⊆ Ici 0 from fun _ ht => axis_nonneg ht) hx
  rw [interior_Ici] at hx₀
  rw [(hasDerivAt_mass reg (interior_subset hx) hx₀).deriv]
  exact neg_neg_of_pos (reg.hpos x (interior_subset hx))

theorem mass_pos (reg : p.Regular) (hx : x ∈ p.L.axis) : 0 < p.mass x := by
  obtain ⟨y, hy, hxy⟩ := axis_exists_gt hx
  refine lt_of_le_of_lt ?_ (strictAntiOn_mass reg hx hy hxy)
  rw [Profile.mass, tail_eq_inter _ (axis_nonneg hy)]
  exact setIntegral_nonneg (measurableSet_Ici.inter (measurableSet_axis _))
    fun t ht => (reg.hpos t ht.2).le

theorem tendsto_mass_atTop (p : Profile d) : Tendsto p.mass atTop (𝓝 0) := by
  refine (tendsto_integral_Ici_zero (f := p.L.axis.indicator p.h) (μ := volume)
    (tendsto_id (α := ℝ))).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using (mass_eq_integral_Ici p ht).symm

/-- A positive tail cannot start at or beyond the excluded endpoint. In the
infinite case the axis already contains every nonnegative real. -/
theorem mem_axis_of_mass_pos (hx : 0 ≤ x) (hm : 0 < p.mass x) : x ∈ p.L.axis := by
  unfold Profile.mass at hm
  cases hL : p.L with
  | infinite => exact hx
  | finite b =>
    refine ⟨hx, lt_of_not_ge fun hb => ?_⟩
    rw [hL, Length.tail, Ico_eq_empty_of_le hb, setIntegral_empty] at hm
    exact lt_irrefl _ hm

/-- Even on the unbounded axis, the tail tends to zero. Thus an IVT
argument on a sufficiently long compact interval attains each positive level. -/
theorem exists_mass_eq (reg : p.Regular) {m : ℝ} (hm : 0 < m) (hm₀ : m ≤ p.mass 0) :
    ∃ x ∈ p.L.axis, p.mass x = m := by
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_mass_atTop p).eventually (gt_mem_nhds hm))).exists
  obtain ⟨x, hx, hmx⟩ := intermediate_value_Icc' hb
    ((continuousOn_mass_Ici reg).mono Icc_subset_Ici_self) (show m ∈ Icc (p.mass b) (p.mass 0)
      from ⟨le_of_lt hb', hm₀⟩)
  exact ⟨x, mem_axis_of_mass_pos hx.1 (hmx.symm ▸ hm), hmx⟩

theorem z_pos (reg : p.Regular) (hx : x ∈ p.L.axis) : 0 < p.z x :=
  div_pos (mass_pos reg hx) (reg.hpos x hx)

theorem continuousOn_z (reg : p.Regular) : ContinuousOn p.z p.L.axis :=
  (continuousOn_mass reg).div (continuousOn_h reg) fun t ht => (reg.hpos t ht).ne'

/-! ### Log survival time and its inverse -/

theorem logSurvival_eq_log_div (reg : p.Regular) (hx : x ∈ p.L.axis) :
    p.logSurvival x = log (p.mass 0 / p.mass x) :=
  (log_div (mass_pos reg reg.interval).ne' (mass_pos reg hx).ne').symm

theorem logSurvival_zero (p : Profile d) : p.logSurvival 0 = 0 :=
  sub_self _

theorem continuousOn_logSurvival (reg : p.Regular) :
    ContinuousOn p.logSurvival p.L.axis :=
  continuousOn_const.sub ((continuousOn_mass reg).log fun _ hx => (mass_pos reg hx).ne')

theorem strictMonoOn_logSurvival (reg : p.Regular) :
    StrictMonoOn p.logSurvival p.L.axis := by
  intro x hx y hy hxy
  exact sub_lt_sub_left (log_lt_log (mass_pos reg hy) (strictAntiOn_mass reg hx hy hxy)) _

theorem logSurvival_nonneg (reg : p.Regular) (hx : x ∈ p.L.axis) :
    0 ≤ p.logSurvival x := by
  rw [← logSurvival_zero p]
  exact (strictMonoOn_logSurvival reg).monotoneOn reg.interval hx (axis_nonneg hx)

theorem surjOn_logSurvival (reg : p.Regular) :
    SurjOn p.logSurvival p.L.axis (Ici 0) := by
  intro τ hτ
  have hm₀ := mass_pos reg reg.interval
  obtain ⟨x, hx, heq⟩ := exists_mass_eq reg (mul_pos hm₀ (exp_pos (-τ)))
    (mul_le_of_le_one_right hm₀.le (exp_le_one_iff.mpr (neg_nonpos.mpr hτ)))
  refine ⟨x, hx, ?_⟩
  rw [Profile.logSurvival, heq, log_mul hm₀.ne' (exp_pos _).ne', log_exp]
  ring

theorem clock_mem (reg : p.Regular) (hτ : 0 ≤ τ) : p.clock τ ∈ p.L.axis :=
  Function.invFunOn_mem (surjOn_logSurvival reg hτ)

theorem logSurvival_clock (reg : p.Regular) (hτ : 0 ≤ τ) : p.logSurvival (p.clock τ) = τ :=
  Function.invFunOn_eq (surjOn_logSurvival reg hτ)

theorem clock_logSurvival (reg : p.Regular) (hx : x ∈ p.L.axis) :
    p.clock (p.logSurvival x) = x :=
  (strictMonoOn_logSurvival reg).injOn.leftInvOn_invFunOn hx

theorem clock_zero (reg : p.Regular) : p.clock 0 = 0 := by
  simpa only [logSurvival_zero] using clock_logSurvival reg reg.interval

theorem strictMonoOn_clock (reg : p.Regular) : StrictMonoOn p.clock (Ici 0) := by
  intro a ha b hb hab
  apply ((strictMonoOn_logSurvival reg).lt_iff_lt (clock_mem reg ha) (clock_mem reg hb)).mp
  rwa [logSurvival_clock reg ha, logSurvival_clock reg hb]

theorem clock_pos (reg : p.Regular) (hτ : 0 < τ) : 0 < p.clock τ := by
  simpa only [clock_zero reg] using strictMonoOn_clock reg (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    hτ.le hτ

theorem surjOn_clock (reg : p.Regular) : SurjOn p.clock (Ici 0) p.L.axis :=
  fun _ hx => ⟨_, logSurvival_nonneg reg hx, clock_logSurvival reg hx⟩

theorem image_clock (reg : p.Regular) : p.clock '' Ici 0 = p.L.axis :=
  Set.Subset.antisymm (MapsTo.image_subset (fun _ ht => clock_mem reg ht)) (surjOn_clock reg)

theorem continuousAt_clock (reg : p.Regular) (hτ : 0 < τ) : ContinuousAt p.clock τ := by
  apply (strictMonoOn_clock reg).continuousAt_of_image_mem_nhds (Ici_mem_nhds hτ)
  rw [image_clock reg]
  exact axis_mem_nhds (clock_mem reg hτ.le) (clock_pos reg hτ)

theorem continuousOn_clock (reg : p.Regular) : ContinuousOn p.clock (Ici 0) := by
  intro τ hτ
  rcases (show 0 ≤ τ from hτ).eq_or_lt with rfl | h
  · apply (strictMonoOn_clock reg).continuousWithinAt_right_of_image_mem_nhdsWithin
      self_mem_nhdsWithin
    rw [image_clock reg, clock_zero reg]
    have h₀ : (0 : ℝ) ∈ p.L.axis := reg.interval
    cases hL : p.L with
    | infinite => exact self_mem_nhdsWithin
    | finite b =>
      rw [hL] at h₀
      exact Ico_mem_nhdsGE h₀.2
  · exact (continuousAt_clock reg h).continuousWithinAt

theorem mass_clock (reg : p.Regular) (hτ : 0 ≤ τ) :
    p.mass (p.clock τ) = p.mass 0 * exp (-τ) := by
  have heq := logSurvival_clock reg hτ
  unfold Profile.logSurvival at heq
  calc
    _ = exp (log (p.mass (p.clock τ))) := (exp_log (mass_pos reg (clock_mem reg hτ))).symm
    _ = exp (log (p.mass 0) + -τ) := by congr 1; linarith
    _ = _ := by rw [exp_add, exp_log (mass_pos reg reg.interval)]

theorem hasDerivAt_logSurvival (reg : p.Regular) (hx : x ∈ p.L.axis) (h : 0 < x) :
    HasDerivAt p.logSurvival (p.z x)⁻¹ x := by
  have hd := ((hasDerivAt_mass reg hx h).log (mass_pos reg hx).ne').const_sub (log (p.mass 0))
  rw [Profile.z, inv_div]
  rw [neg_div, neg_neg] at hd
  exact hd

theorem hasDerivAt_clock (reg : p.Regular) (hτ : 0 < τ) :
    HasDerivAt p.clock (p.z (p.clock τ)) τ := by
  have hx := clock_mem reg hτ.le
  have hd := hasDerivAt_logSurvival reg hx (clock_pos reg hτ)
  have hid : ∀ᶠ t in 𝓝 τ, p.logSurvival (p.clock t) = t := by
    filter_upwards [Ici_mem_nhds hτ] with t ht using logSurvival_clock reg ht
  simpa only [inv_inv] using hd.of_local_left_inverse (continuousAt_clock reg hτ)
    (inv_ne_zero (z_pos reg hx).ne') hid

theorem deriv_clock (reg : p.Regular) (hτ : 0 < τ) : deriv p.clock τ = p.z (p.clock τ) :=
  (hasDerivAt_clock reg hτ).deriv

theorem continuousOn_z_clock (reg : p.Regular) :
    ContinuousOn (fun s => p.z (p.clock s)) (Ici 0) :=
  (continuousOn_z reg).comp (continuousOn_clock reg) fun _ ht => clock_mem reg ht

/-- At time zero the derivative is taken from the right. -/
theorem hasDerivWithinAt_clock (reg : p.Regular) (hτ : 0 ≤ τ) :
    HasDerivWithinAt p.clock (p.z (p.clock τ)) (Ici 0) τ := by
  rcases hτ.eq_or_lt with rfl | h
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun _ ht => (hasDerivAt_clock reg ht).differentiableAt.differentiableWithinAt)
      (((continuousOn_clock reg) 0 le_rfl).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    have hc := ((continuousOn_z_clock reg) 0 le_rfl).mono Ioi_subset_Ici_self
    refine hc.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (deriv_clock reg ht).symm
  · exact (hasDerivAt_clock reg h).hasDerivWithinAt

theorem tendsto_clock_of_infinite (reg : p.Regular) (hL : p.L = .infinite) :
    Tendsto p.clock atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : max 0 b ∈ p.L.axis := by
    rw [hL]
    exact le_max_left _ _
  filter_upwards [eventually_ge_atTop (p.logSurvival (max 0 b))] with t ht
  have h := logSurvival_nonneg reg hb
  have hle := (strictMonoOn_clock reg).monotoneOn h (h.trans ht) ht
  rw [clock_logSurvival reg hb] at hle
  exact (le_max_right _ _).trans hle

theorem tendsto_clock_of_finite (reg : p.Regular) {b : ℝ} (hL : p.L = .finite b) :
    Tendsto p.clock atTop (𝓝[<] b) := by
  have hlt : ∀ᶠ t in atTop, p.clock t < b := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hx := clock_mem reg ht
    rw [hL] at hx
    exact hx.2
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨?_, ?_⟩, hlt⟩
  · intro a ha
    have h₀ : (0 : ℝ) ∈ p.L.axis := reg.interval
    rw [hL] at h₀
    have hx : max 0 a ∈ p.L.axis := by
      rw [hL]
      exact ⟨le_max_left _ _, max_lt h₀.2 ha⟩
    filter_upwards [eventually_gt_atTop (p.logSurvival (max 0 a))] with t ht
    have h := logSurvival_nonneg reg hx
    have hle := strictMonoOn_clock reg h (h.trans ht.le) ht
    rw [clock_logSurvival reg hx] at hle
    exact (le_max_right _ _).trans_lt hle
  · exact fun _ hb => hlt.mono fun _ ht => ht.trans hb

/-! ### Change of variables on a tail starting at time τ -/

theorem image_clock_add (reg : p.Regular) (hτ : 0 ≤ τ) :
    (fun s => p.clock (τ + s)) '' Ici 0 = p.L.tail (p.clock τ) := by
  rw [tail_eq_inter _ (axis_nonneg (clock_mem reg hτ))]
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h := add_nonneg hτ (show 0 ≤ s from hs)
    exact ⟨(strictMonoOn_clock reg).monotoneOn hτ h (le_add_of_nonneg_right hs), clock_mem reg h⟩
  · rintro ⟨hle, ht⟩
    have h := (strictMonoOn_logSurvival reg).monotoneOn (clock_mem reg hτ) ht hle
    rw [logSurvival_clock reg hτ] at h
    refine ⟨p.logSurvival t - τ, sub_nonneg.mpr h, ?_⟩
    simp only [add_sub_cancel, clock_logSurvival reg ht]

theorem strictMonoOn_clock_add (reg : p.Regular) (hτ : 0 ≤ τ) :
    StrictMonoOn (fun s => p.clock (τ + s)) (Ici 0) :=
  fun _ ha _ hb hab => strictMonoOn_clock reg (add_nonneg hτ ha) (add_nonneg hτ hb)
    (add_lt_add_right hab τ)

theorem hasDerivWithinAt_clock_add (reg : p.Regular) (hτ : 0 ≤ τ) :
    ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun w => p.clock (τ + w))
      (p.z (p.clock (τ + s))) (Ici 0) s := by
  intro s hs
  have hd : HasDerivWithinAt (fun w => τ + w) 1 (Ici 0) s :=
    ((hasDerivAt_id' s).const_add τ).hasDerivWithinAt
  have hc := (hasDerivWithinAt_clock reg (add_nonneg hτ hs)).comp s hd
    (fun _ ht => add_nonneg hτ ht)
  rw [mul_one] at hc
  exact hc

/-- Elapsed distance is the time integral of the inverse hazard. -/
theorem clock_add_sub (reg : p.Regular) (hτ : 0 ≤ τ) {s : ℝ} (hs : 0 ≤ s) :
    p.clock (τ + s) - p.clock τ = ∫ w in (0 : ℝ)..s, p.z (p.clock (τ + w)) := by
  have hc : ContinuousOn (fun w => p.clock (τ + w)) (Ici 0) :=
    fun w hw => (hasDerivWithinAt_clock_add reg hτ w hw).continuousWithinAt
  have hz : ContinuousOn (fun w => p.z (p.clock (τ + w))) (Ici 0) :=
    (continuousOn_z reg).comp hc fun _ hw => clock_mem reg (add_nonneg hτ hw)
  have hi : IntervalIntegrable (fun w => p.z (p.clock (τ + w))) volume 0 s :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hs]; exact hz.mono Icc_subset_Ici_self)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (hc.mono Icc_subset_Ici_self) (fun w hw =>
      (hasDerivWithinAt_clock_add reg hτ w hw.1.le).hasDerivAt (Ici_mem_nhds hw.1)) hi
  simpa only [add_zero] using heq.symm

theorem mass_clock_add (reg : p.Regular) (hτ : 0 ≤ τ) {s : ℝ} (hs : 0 ≤ s) :
    p.mass (p.clock (τ + s)) = p.mass (p.clock τ) * exp (-s) := by
  rw [mass_clock reg (add_nonneg hτ hs), mass_clock reg hτ, neg_add, exp_add, mul_assoc]

private theorem weighted_jacobian (reg : p.Regular) (hτ : 0 ≤ τ) (f : ℝ → ℝ) :
    EqOn (fun s => |p.z (p.clock (τ + s))| • (p.h (p.clock (τ + s)) * f (p.clock (τ + s))))
      (fun s => p.mass (p.clock τ) * (exp (-s) * f (p.clock (τ + s)))) (Ici 0) := by
  intro s hs
  have hx := clock_mem reg (add_nonneg hτ hs)
  dsimp only
  rw [smul_eq_mul, abs_of_pos (z_pos reg hx), ← mul_assoc, Profile.z,
    div_mul_cancel₀ _ (reg.hpos _ hx).ne', mass_clock_add reg hτ hs, mul_assoc]

/-- Equivalence of integrability under the conditional law and under the
standard exponential law in elapsed time. -/
theorem integrableOn_clock_iff (reg : p.Regular) (hτ : 0 ≤ τ) (f : ℝ → ℝ) :
    IntegrableOn (fun t => p.h t * f t) (p.L.tail (p.clock τ)) ↔
      IntegrableOn (fun s => exp (-s) * f (p.clock (τ + s))) (Ici 0) := by
  rw [← image_clock_add reg hτ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
      (hasDerivWithinAt_clock_add reg hτ) (strictMonoOn_clock_add reg hτ).injOn,
    integrableOn_congr_fun (weighted_jacobian reg hτ f) measurableSet_Ici]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mass_pos reg (clock_mem reg hτ)).ne') _

/-- Change of variables on any tail. The integral identity also holds with
Lean's zero convention for nonintegrable functions, by the equivalence above. -/
theorem integral_clock (reg : p.Regular) (hτ : 0 ≤ τ) (f : ℝ → ℝ) :
    (∫ t in p.L.tail (p.clock τ), p.h t * f t) =
      p.mass (p.clock τ) * ∫ s in Ici (0 : ℝ), exp (-s) * f (p.clock (τ + s)) := by
  rw [← image_clock_add reg hτ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
      (hasDerivWithinAt_clock_add reg hτ) (strictMonoOn_clock_add reg hτ).injOn,
    setIntegral_congr_fun measurableSet_Ici (weighted_jacobian reg hτ f), integral_const_mul]

theorem avg_clock (reg : p.Regular) (hτ : 0 ≤ τ) (f : ℝ → ℝ) :
    p.avg (p.clock τ) f = ∫ s in Ici (0 : ℝ), exp (-s) * f (p.clock (τ + s)) := by
  rw [Profile.avg, integral_clock reg hτ,
    mul_div_cancel_left₀ _ (mass_pos reg (clock_mem reg hτ)).ne']

theorem avg_eq_integral_exp (reg : p.Regular) (hx : x ∈ p.L.axis) (f : ℝ → ℝ) :
    p.avg x f = ∫ s in Ici (0 : ℝ), exp (-s) * f (p.clock (p.logSurvival x + s)) := by
  simpa only [clock_logSurvival reg hx] using avg_clock reg (logSurvival_nonneg reg hx) f

theorem log_mass_ratio (reg : p.Regular) (hx : x ∈ p.L.axis) {s : ℝ} (hs : 0 ≤ s) :
    log (p.mass x / p.mass (p.clock (p.logSurvival x + s))) = s := by
  have hτ := logSurvival_nonneg reg hx
  have heq := logSurvival_clock reg (add_nonneg hτ hs)
  rw [log_div (mass_pos reg hx).ne' (mass_pos reg (clock_mem reg (add_nonneg hτ hs))).ne']
  unfold Profile.logSurvival at *
  linarith

/-- Conditional on the tail at x, the future log mass ratio is standard exponential. -/
theorem avg_log_mass_ratio (reg : p.Regular) (hx : x ∈ p.L.axis) (f : ℝ → ℝ) :
    p.avg x (fun t => f (log (p.mass x / p.mass t))) =
      ∫ s in Ici (0 : ℝ), exp (-s) * f s := by
  rw [avg_eq_integral_exp reg hx]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s hs
  simp only [log_mass_ratio reg hx hs]

theorem integrableOn_log_mass_ratio_iff (reg : p.Regular) (hx : x ∈ p.L.axis) (f : ℝ → ℝ) :
    IntegrableOn (fun t => p.h t * f (log (p.mass x / p.mass t))) (p.L.tail x) ↔
      IntegrableOn (fun s => exp (-s) * f s) (Ici 0) := by
  have hi := integrableOn_clock_iff reg (logSurvival_nonneg reg hx)
    (fun t => f (log (p.mass x / p.mass t)))
  rw [clock_logSurvival reg hx] at hi
  refine hi.trans (integrableOn_congr_fun ?_ measurableSet_Ici)
  intro s hs
  simp only [log_mass_ratio reg hx hs]

end Clock
end Fibers
