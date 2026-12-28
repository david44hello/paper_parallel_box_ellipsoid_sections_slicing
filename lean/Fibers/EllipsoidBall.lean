-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidGeometry
public import Fibers.Ball
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open WithLp

theorem ball_eq (n : ℕ) :
    ball n = toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext y
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have h := EuclideanSpace.real_norm_sq_eq (toLp 2 y)
  change ‖toLp 2 y‖^2 = ∑ i, (y i)^2 at h
  change (∑ i, (y i)^2) ≤ 1 ↔ _
  rw [← h]
  constructor <;> intro ht <;> nlinarith [norm_nonneg (toLp 2 y)]

theorem compact_ball (n : ℕ) : IsCompact (ball n) := by
  rw [ball_eq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

theorem vol_ball (hn : 0 < n) : volume.real (ball n) = Ball.unitBallVolume n := by
  rw [ball_eq, Measure.real_def, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, Ball.volume_unitBall_eq _ hn]

theorem vol_pos (hn : 0 < n) : 0 < volume.real (ball n) :=
  (vol_ball hn).symm ▸ Ball.unitBallVolume_pos _

theorem vol_disk (A : Frame n) :
    volume.real (disk A) = Real.sqrt (shape A).det * volume.real (ball n) := by
  rw [sqrt_det, Measure.real_def, Measure.real_def]
  change (volume ((A : Vec n →ₗ[ℝ] Vec n) '' ball n)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem vol_disk_pos (hn : 0 < n) (A : Frame n) :
    0 < volume.real (disk A) := by
  rw [vol_disk]
  exact mul_pos (Real.sqrt_pos.mpr (shape_pos A).det_pos) (vol_pos hn)

abbrev insert (i : Fin (n+1)) (t : ℝ) (y : Vec n) : Vec (n+1) :=
  Fin.insertNth (α := fun _ => ℝ) i t y

theorem by_coord (i : Fin (n+1)) {g : Vec (n+1) → ℝ} (hg : Integrable g) :
    (∫ z, g z) = ∫ y : Vec n, ∫ t : ℝ, g (insert i t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  rw [← he.integral_comp' g]
  exact integral_prod_symm (g ∘ e) ((he.integrable_comp_emb e.measurableEmbedding).mpr hg)

theorem insert_sq (i : Fin (n+1)) (t : ℝ) (y : Vec n) :
    ∑ j, (insert i t y j)^2 = t^2 + ∑ k, (y k)^2 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [insert]

theorem ball_slice (i : Fin (n+1)) {g : Vec (n+1) → ℝ} (hg : Continuous g)
    (h : ∀ (y : Vec n) (r : ℝ), 0 ≤ r → r^2 = 1 - ∑ k, (y k)^2 →
      (∫ t in -r..r, g (insert i t y)) = 0) :
    (∫ z in ball (n+1), g z) = 0 := by
  have hm := (compact_ball (n+1)).measurableSet
  rw [← integral_indicator hm, by_coord i ((integrable_indicator_iff hm).mpr
    (hg.continuousOn.integrableOn_compact (compact_ball (n+1))))]
  suffices ∀ y : Vec n, (∫ t : ℝ, (ball (n+1)).indicator g (insert i t y)) = 0 by
    simp_rw [this]
    exact integral_zero _ _
  intro y
  let a := 1 - ∑ k, (y k)^2
  have hmem (t : ℝ) : insert i t y ∈ ball (n+1) ↔ t^2 ≤ a := by
    simp only [ball, mem_ofPred_eq, insert_sq, a, le_sub_iff_add_le]
  by_cases ha : 0 ≤ a
  · let r := Real.sqrt a
    have hr := Real.sqrt_nonneg a
    have he : (fun t => (ball (n+1)).indicator g (insert i t y)) =
        (Icc (-r) r).indicator (fun t => g (insert i t y)) := by
      funext t
      simp only [Set.indicator, hmem, Real.sq_le ha, mem_Icc, r]
    rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self hr)]
    exact h y r hr (Real.sq_sqrt ha)
  · have hno (t : ℝ) : insert i t y ∉ ball (n+1) :=
      fun ht => ha ((sq_nonneg t).trans ((hmem _).mp ht))
    simp [hno]

theorem first_zero (i : Fin (n+1)) : (∫ z in ball (n+1), z i) = 0 := by
  apply ball_slice i (continuous_apply _)
  intro y r _ _
  simp only [insert, Fin.insertNth_apply_same]
  rw [integral_id]
  ring

theorem mixed_zero {i j : Fin (n+1)} (hne : i ≠ j) :
    (∫ z in ball (n+1), z i * z j) = 0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne.symm
  apply ball_slice i (by fun_prop)
  intro y r _ _
  simp only [insert, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

def slack (z : Vec n) := 1 - ∑ j, z j ^ 2

/-- On a chord of radius r parallel to axis i, the slack is r² − t².
Its integral equals twice the integral of t². -/
theorem chord_identity (i : Fin (n+1)) :
    (∫ z in ball (n+1), slack z) = 2 * ∫ z in ball (n+1), z i ^ 2 := by
  have h : (∫ z in ball (n+1), slack z - 2 * z i ^ 2) = 0 := by
    apply ball_slice i (by unfold slack; fun_prop)
    intro y r _ hr
    have he (t : ℝ) : slack (insert i t y) - 2 * insert i t y i ^ 2 = r^2 - 3 * t^2 := by
      rw [slack, insert_sq, hr]
      simp only [insert, Fin.insertNth_apply_same]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by exact (show Continuous (fun t : ℝ => 3 * t^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [integral_sub ((show Continuous (@slack (n+1)) by unfold slack; fun_prop).continuousOn.integrableOn_compact
    (compact_ball _)) ((show Continuous (fun z : Vec (n+1) => 2 * z i ^ 2) by fun_prop).continuousOn.integrableOn_compact
    (compact_ball _)), integral_const_mul, sub_eq_zero] at h
  exact h

/-- The chord identity gives the same second moment for every coordinate.
Summing over the coordinates determines that common value. -/
theorem ball_second (i : Fin n) :
    (∫ z in ball n, z i ^ 2) * (volume.real (ball n))⁻¹ = ((n : ℝ) + 2)⁻¹ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi (j : Fin (n+1)) : IntegrableOn (fun z : Vec (n+1) => z j ^ 2) (ball (n+1)) :=
      (show Continuous (fun z : Vec (n+1) => z j ^ 2) by fun_prop).continuousOn.integrableOn_compact
        (compact_ball _)
    have he (j : Fin (n+1)) : (∫ z in ball (n+1), z j ^ 2) = (∫ z in ball (n+1), z i ^ 2) := by
      linarith only [chord_identity i, chord_identity j]
    have h := chord_identity i
    unfold slack at h
    rw [integral_sub (continuous_const.continuousOn.integrableOn_compact (compact_ball _))
      (integrable_finsetSum _ (fun j _ => hi j)), setIntegral_const, smul_eq_mul, mul_one,
      integral_finsetSum _ (fun j _ => hi j), Finset.sum_congr rfl (fun j _ => he j),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
    rw [← div_eq_mul_inv, div_eq_iff (vol_pos (Nat.succ_pos n)).ne',
      ← div_eq_inv_mul, eq_div_iff (by positivity)]
    linarith only [h]

theorem unif_integral {B : Set (Vec n)} (hB : MeasurableSet B) (g : Vec n → ℝ) :
    (∫ z, g z * Fibers.uniform B z) = (∫ z in B, g z) * (volume.real B)⁻¹ := by
  unfold Fibers.uniform
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator hB, integral_mul_const]

theorem ball_mean (n : ℕ) : Affine.mean (Fibers.uniform (ball n)) = 0 := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Affine.mean, unif_integral (compact_ball _).measurableSet (fun z => z i), first_zero, zero_mul]
    rfl

theorem ball_cov (n : ℕ) :
    Affine.cov (Fibers.uniform (ball n)) = ((n : ℝ) + 2)⁻¹ • (1 : Mat n) := by
  ext i j
  rw [Affine.cov, of_apply, ball_mean, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [sub_zero]
  rw [unif_integral (compact_ball _).measurableSet (fun z => z i * z j)]
  split
  · next h =>
      subst j
      simp_rw [← sq, mul_one]
      exact ball_second i
  · next h =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n => rw [mixed_zero h, zero_mul, mul_zero]

theorem ball_law (hn : 0 < n) : FiniteLaw (Fibers.uniform (ball n)) := by
  refine ⟨law_uniform (compact_ball _).measurableSet (vol_pos hn), ?_, ?_⟩
  · intro i
    apply Integrable.of_integral_ne_zero
    rw [unif_integral (compact_ball _).measurableSet (fun z => z i ^ 2), ball_second]
    positivity
  · rw [ball_cov]
    exact PosDef.one.smul (by positivity)

theorem ball_gap (hn : 0 < n) : G (Fibers.uniform (ball n)) = Ball.ballGap n := by
  have h : entropy volume (Fibers.uniform (ball n)) = Real.log (volume.real (ball n)) :=
    entropy_uniform (compact_ball _).measurableSet (vol_pos hn)
  rw [G, h, ball_cov, gap, Ball.unitBall_cov_det, Fintype.card_fin, vol_ball hn]
  rfl

end Fibers.Ellipsoid
