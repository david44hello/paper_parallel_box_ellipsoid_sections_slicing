-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackRates

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

namespace Box
variable (P : Stability.HalfProfile L V f)
include P

theorem rate_shift (hx : x ∈ Ico 0 L) (hg : Good V f x) (hx0 : 0 < x)
    (hy : y ∈ Ico 0 L) (hg' : Good V f y) (hxy : x < y) (i : Fin d) :
    0 < 1 - rate f x i * (y-x) ∧
    rate f x i ≤ rate f y i * (1 - rate f x i * (y-x)) := by
  have ht := tangent P hx hg hy hxy.le i
  have hp := P.pos i y hy
  have hp' := P.pos i x hx
  have hm := ((P.conc i).deriv_le_slope hx hy hxy (hg'.width i)).trans
    ((P.conc i).slope_le_deriv hx hy hxy (hg.width i))
  refine ⟨pos_of_mul_pos_right (hp.trans_le ht) hp'.le, ?_⟩
  apply le_of_mul_le_mul_left _ hp'
  rw [rate, mul_div_cancel₀ _ hp'.ne']
  have h := mul_le_mul_of_nonneg_left ht (rate_nonneg P hy hg' (hx0.trans hxy) i)
  rw [show rate f y i * f i y = -deriv (f i) y by
    rw [rate, div_mul_cancel₀ _ hp.ne']] at h
  unfold rate at *
  linarith only [h, hm]

/-- A reciprocal tangent estimate. This avoids changing variables or estimating
an integral of a nonintegral power. -/
theorem speed (hx : x ∈ Ico 0 L) (hg : Good V f x) (hx0 : 0 < x)
    (hy : y ∈ Ico 0 L) (hg' : Good V f y) (hxy : x < y) :
    (total V f x) ^ 2 ≤ (total V f x - squares f x * (y - x)) * total V f y := by
  let A := total V f x
  let B := A - squares f x * (y-x)
  have h0 := derivV_nonneg P hx hg hx0
  have h1 := (P.convex.deriv_le_slope hx hy hxy hg.pot).trans
    (P.convex.slope_le_deriv hx hy hxy hg'.pot)
  have h2 (i : Fin d) := rate_nonneg P hx hg hx0 i
  have he : B = deriv V x + ∑ i, rate f x i * (1 - rate f x i * (y-x)) := by
    simp only [B, A, total, squares, mul_sub, mul_one, ← mul_assoc, ← pow_two,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hn : 0 ≤ B := he.symm ▸ add_nonneg h0 (Finset.sum_nonneg fun i _ =>
    mul_nonneg (h2 i) (rate_shift P hx hg hx0 hy hg' hxy i).1.le)
  change A ^ 2 ≤ B * total V f y
  rcases hn.eq_or_lt with hz | hp
  · have hd : deriv V x = 0 := by
      have h := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        mul_nonneg (h2 i) (rate_shift P hx hg hx0 hy hg' hxy i).1.le
      linarith only [he, h, h0, hz]
    have hh (i : Fin d) : rate f x i = 0 := by
      have h := Finset.single_le_sum (fun i _ =>
        mul_nonneg (h2 i) (rate_shift P hx hg hx0 hy hg' hxy i).1.le) (Finset.mem_univ i)
      exact (mul_eq_zero.mp (show rate f x i * (1 - rate f x i * (y-x)) = 0 by
        linarith only [h, hd, he, hz, mul_nonneg (h2 i)
          (rate_shift P hx hg hx0 hy hg' hxy i).1.le])).resolve_right
            (rate_shift P hx hg hx0 hy hg' hxy i).1.ne'
    rw [← hz, zero_mul]
    simp [A, total, hd, hh]
  have hs (i : Fin d) : 2 * (A * B) * rate f x i -
      A ^ 2 * (rate f x i * (1 - rate f x i * (y-x))) ≤ B ^ 2 * rate f y i := by
    obtain ⟨hd,hr⟩ := rate_shift P hx hg hx0 hy hg' hxy i
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg B),
      mul_nonneg (h2 i) (sq_nonneg (B - A * (1 - rate f x i * (y-x))))]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  have hv : 2 * (A * B) * deriv V x - A^2 * deriv V x ≤ B^2 * deriv V y := by
    linarith only [mul_nonneg h0 (sq_nonneg (B-A)), mul_le_mul_of_nonneg_left h1 (sq_nonneg B)]
  have he' : A = deriv V x + ∑ i, rate f x i := rfl
  apply le_of_mul_le_mul_left _ hp
  rw [total]
  linarith only [hh, hv, congrArg (fun z => A^2*z) he, congrArg (fun z => 2*A*B*z) he']

/-- The derivative of h(y) times the affine factor is at most
−(A²+S) h(y), where A and S are frozen at x. -/
theorem speed_integral (j : Fin d) (hx : x ∈ Ico 0 L) (hg : Good V f x) (hx0 : 0 < x) :
    (total V f x ^ 2 + squares f x) * (box L V f).mass x ≤
      total V f x * Stability.density V f x := by
  let A := total V f x
  let S := squares f x
  let h := Stability.density V f
  let F := fun u => (A - S * (u - x)) * h u
  have hi : IntervalIntegrable h volume x L := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hx.2.le]
    exact (integrableOn_h (regular P j)).mono_set (Ico_subset_Ico_left hx.1)
  have bound (b : ℝ) (hb : b ∈ Ico x L) :
      (A ^ 2 + S) * (∫ u in x..b, h u) ≤ A * h x := by
    have hb' : b ∈ Ico 0 L := ⟨hx.1.trans hb.1, hb.2⟩
    have hac : AbsolutelyContinuousOnInterval F x b :=
      (show ContDiffOn ℝ 1 (fun u => A - S * (u - x)) (uIcc x b) by
        fun_prop).absolutelyContinuousOnInterval.mul ((acH P b hb').mono
          (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hx.1, hb.1⟩) (by simp)))
    have it : IntervalIntegrable h volume x b :=
      hi.mono_set (uIcc_subset_uIcc (by simp) (Icc_subset_uIcc (Ico_subset_Icc_self hb)))
    have hd := intervalIntegral.integral_mono_ae_restrict hb.1 hac.intervalIntegrable_deriv
      (it.const_mul (-(A^2+S))) (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        apply (ae_restrict_iff' measurableSet_Ioo).mpr
        filter_upwards [good_ae P] with u hu ht
        have hux := lt_trans hx0 ht.1
        have hu' : u ∈ Ico 0 L := ⟨hux.le, ht.2.trans hb.2⟩
        have hd' := ((hasDerivAt_const u A).sub
          (((hasDerivAt_id' u).sub_const x).const_mul S)).mul
          (density_deriv P hu' (hu hu') hux)
        rw [show deriv F u = _ from hd'.deriv]
        simp only [Pi.sub_apply]
        have hs : A ^ 2 ≤ (A - S * (u-x)) * total V f u :=
          speed P hx hg hx0 hu' (hu hu') ht.1
        change _ ≤ -(A ^ 2 + S) * Stability.density V f u
        linarith only [mul_le_mul_of_nonneg_right hs (density_pos P hu').le])
    rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hd
    have hn : 0 ≤ F b := by
      apply mul_nonneg _ (density_pos P hb').le
      have hr (i : Fin d) : 0 ≤ 1 - rate f x i * (b - x) :=
        (pos_of_mul_pos_right ((P.pos i b hb').trans_le (tangent P hx hg hb' hb.1 i))
          (P.pos i x hx).le).le
      have hs := Finset.sum_nonneg (s := Finset.univ)
        (fun i _ => mul_nonneg (rate_nonneg P hx hg hx0 i) (hr i))
      simp only [mul_sub, mul_one, ← mul_assoc, ← pow_two, Finset.sum_sub_distrib,
        ← Finset.sum_mul] at hs
      unfold A total S squares
      linarith only [hs, derivV_nonneg P hx hg hx0]
    rw [show F x = A * h x by simp [F]] at hd
    linarith only [hd, hn]
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (a := x) (by simp)
  rw [uIcc_of_le hx.2.le] at hc
  have H := le_on_closure bound (continuousOn_const.mul
    (show ContinuousOn (fun b => ∫ u in x..b, h u) (closure (Ico x L)) by
      rwa [closure_Ico hx.2.ne])) continuousOn_const
    (show L ∈ closure (Ico x L) by rw [closure_Ico hx.2.ne]; exact ⟨hx.2.le, le_rfl⟩)
  rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo] at H
  exact H

theorem slope (j : Fin d) (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) :
    (box L V f).slopeSq x ≤ (box L V f).a x * (1 - (box L V f).a x) := by
  have he := speed_integral P j hx hg h0
  have hp : 0 < (box L V f).h x := density_pos P hx
  have hi : (total V f x ^ 2 + squares f x) * (box L V f).z x ≤ total V f x := by
    rw [Profile.z, ← mul_div_assoc, div_le_iff₀ hp]
    exact he
  rw [slope_eq P hx hg, a_eq P hx hg h0]
  linarith only [mul_le_mul_of_nonneg_right hi (z_pos (regular P j) hx).le]

end Box

end Fibers.Slack
