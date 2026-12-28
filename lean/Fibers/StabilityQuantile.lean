-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityFlow

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! Quantile concavity in the original coordinate. The slope with respect to y
is q, so no differentiability of the inverse distribution function is needed. -/

structure Quantile (L : ℝ) (y h u du q : ℝ → ℝ) : Prop where
  len : 0 < L
  cdf : Flow L y h
  pos : ∀ x ∈ Ioo 0 L, 0 < h x
  left : y 0 = 0
  right : y L = 1
  curve : Flow L u du
  start : u 0 = 0
  finish : 0 ≤ u L
  slope : ∀ x ∈ Ioo 0 L, du x = q x * h x
  anti : AntitoneOn q (Ioo 0 L)

namespace Quantile

variable {L : ℝ} {y h u du q : ℝ → ℝ} (Q : Quantile L y h u du q)
include Q

theorem strict : StrictMonoOn y (Icc 0 L) := by
  intro a ha b hb hab
  rw [← sub_pos, Q.cdf.inc ha.1 hab.le hb.2]
  have hi : IntervalIntegrable h volume a b :=
    (Q.cdf.int Q.len.le).mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))
  have ht : ∀ x ∈ Ioo a b, 0 < h x := fun x hx =>
    Q.pos x ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  have nz : 0 ≤ᵐ[volume.restrict (uIoc a b)] h := by
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => (ht x hx).le
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' nz hi]
  refine ⟨hab, ?_⟩
  apply lt_of_lt_of_le (show 0 < volume (Ioo a b) by simp [hab])
  exact measure_mono fun x hx => ⟨(ht x hx).ne', hx.1, hx.2.le⟩

theorem supportLeft {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ∈ Ioo 0 L) :
    q b * (y b - y a) ≤ u b - u a := by
  rw [mul_sub]
  apply (Q.cdf.scale (q b)).le Q.curve ha hab hb.2.le
  intro x hx
  have hx' : x ∈ Ioo 0 L := ⟨ha.trans_lt hx.1, hx.2.trans hb.2⟩
  rw [Q.slope x hx']
  exact mul_le_mul_of_nonneg_right (Q.anti hx' hb hx.2.le) (Q.pos x hx').le

theorem supportRight {b c : ℝ} (hb : b ∈ Ioo 0 L) (hbc : b ≤ c) (hc : c ≤ L) :
    u c - u b ≤ q b * (y c - y b) := by
  rw [mul_sub]
  apply Q.curve.le (Q.cdf.scale (q b)) hb.1.le hbc hc
  intro x hx
  have hx' : x ∈ Ioo 0 L := ⟨hb.1.trans hx.1, hx.2.trans_le hc⟩
  rw [Q.slope x hx']
  exact mul_le_mul_of_nonneg_right (Q.anti hb hx' hx.1.le) (Q.pos x hx').le

theorem chord {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) :
    (y c - y a) * u b ≥ (y c - y b) * u a + (y b - y a) * u c := by
  rcases hab.eq_or_lt with rfl | hl
  · simp
  rcases hbc.eq_or_lt with rfl | hr
  · simp
  have hb : b ∈ Ioo 0 L := ⟨ha.trans_lt hl, hr.trans_le hc⟩
  have hl' := Q.strict ⟨ha, hab.trans (hbc.trans hc)⟩ (Ioo_subset_Icc_self hb) hl
  have hr' := Q.strict (Ioo_subset_Icc_self hb) ⟨ha.trans (hab.trans hbc), hc⟩ hr
  linarith only [mul_le_mul_of_nonneg_right (Q.supportLeft ha hab hb) (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_right (Q.supportRight hb hbc hc) (sub_nonneg.mpr hl'.le)]

theorem nonneg {b : ℝ} (hb : b ∈ Icc 0 L) : 0 ≤ u b := by
  have h := Q.chord le_rfl hb.1 hb.2 le_rfl
  have hy := Q.strict.monotoneOn ⟨le_rfl, Q.len.le⟩ hb hb.1
  rw [Q.left] at hy
  rw [Q.left, Q.right, Q.start] at h
  linarith only [h, mul_nonneg hy Q.finish]

/-- Integrate the two chords from a point b to the endpoints with respect to dy. -/
theorem peak {b : ℝ} (hb : b ∈ Icc 0 L) :
    u b ≤ 2 * prim (fun x => u x * h x) L := by
  let s := prim (fun x => u x * h x)
  have hs : Flow L s (fun x => u x * h x) :=
    Flow.integral ((Q.cdf.int Q.len.le).continuousOn_mul Q.curve.ac.continuousOn)
  have hs0 : s 0 = 0 := prim_zero _
  have hl : u b * y b ≤ 2 * s b := by
    rcases hb.1.eq_or_lt with e | e
    · rw [← e, Q.left, hs0]
      simp
    have hy := Q.strict ⟨le_rfl, Q.len.le⟩ hb e
    rw [Q.left] at hy
    have ineq := (Q.cdf.sq.scale (u b)).le (hs.scale (2 * y b)) le_rfl hb.1 hb.2
      (fun x hx => by
        have h := Q.chord le_rfl hx.1.le hx.2.le hb.2
        rw [Q.start, Q.left] at h
        linarith only [mul_le_mul_of_nonneg_right h (Q.pos x ⟨hx.1, hx.2.trans_le hb.2⟩).le])
    rw [Q.left, hs0] at ineq
    apply le_of_mul_le_mul_left _ hy
    linarith only [ineq]
  have hr : u b * (1 - y b) ≤ 2 * (s L - s b) := by
    rcases hb.2.eq_or_lt with e | e
    · rw [e, Q.right]
      simp
    have hy := Q.strict hb ⟨Q.len.le, le_rfl⟩ e
    rw [Q.right] at hy
    have ineq := (((Flow.const L 1).sub Q.cdf).sq.scale (-u b)).le
      (hs.scale (2 * (1 - y b))) hb.1 hb.2 le_rfl (fun x hx => by
        have h := Q.chord hb.1 hx.1.le hx.2.le le_rfl
        rw [Q.right] at h
        have hx' : x ∈ Ioo 0 L := ⟨hb.1.trans_lt hx.1, hx.2⟩
        have hxy := Q.strict hb (Ioo_subset_Icc_self hx') hx.1
        have hn := mul_nonneg (sub_nonneg.mpr hxy.le) Q.finish
        have hi := Q.pos x hx'
        linarith only [mul_le_mul_of_nonneg_right h hi.le, mul_nonneg hn hi.le])
    rw [Q.right] at ineq
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hy)
    linarith only [ineq]
  change u b ≤ 2 * s L
  linarith only [hl, hr]

/-- The derivative changes sign at most once. Its absolute integral is at most twice
the peak height, even if the right endpoint value is positive. -/
theorem variation :
    prim (fun x => |du x|) L ≤ 4 * prim (fun x => u x * h x) L := by
  obtain ⟨b, hb, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Q.len.le)
    (Q.curve.cont Q.len.le)
  have hv := Flow.integral (Q.curve.int Q.len.le).abs
  have hl := hv.le Q.curve le_rfl hb.1 hb.2 (fun x hx => by
    have hx' : x ∈ Ioo 0 L := ⟨hx.1, hx.2.trans_le hb.2⟩
    have hxy := Q.strict (Ioo_subset_Icc_self hx') hb hx.2
    have hq := nonneg_of_mul_nonneg_left
      ((sub_nonneg.mpr (hm (Ioo_subset_Icc_self hx'))).trans (Q.supportRight hx' hx.2.le hb.2))
      (sub_pos.mpr hxy)
    rw [abs_of_nonneg (show 0 ≤ du x by rw [Q.slope x hx']; exact mul_nonneg hq (Q.pos x hx').le)])
  have hr := hv.le (Q.curve.scale (-1)) hb.1 hb.2 le_rfl (fun x hx => by
    have hx' : x ∈ Ioo 0 L := ⟨hb.1.trans_lt hx.1, hx.2⟩
    have hxy := Q.strict hb (Ioo_subset_Icc_self hx') hx.1
    have hq := nonpos_of_mul_nonpos_left
      ((Q.supportLeft hb.1 hx.1.le hx').trans (sub_nonpos.mpr (hm (Ioo_subset_Icc_self hx'))))
      (sub_pos.mpr hxy)
    rw [abs_of_nonpos (show du x ≤ 0 by
      rw [Q.slope x hx']
      exact mul_nonpos_of_nonpos_of_nonneg hq (Q.pos x hx').le), neg_one_mul])
  rw [prim_zero, Q.start] at hl
  linarith only [hl, hr, Q.finish, Q.peak hb]

end Quantile

end Fibers.Stability
