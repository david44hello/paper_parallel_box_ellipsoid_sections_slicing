-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.PlaneCutGeometry
public import Fibers.SumsSchurBox

@[expose] public section

noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278

namespace Fibers.PlaneCut
open Stability

variable {n : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

/-! The uniform cut has the absolute
base law B. Fitting a linear shear isolates the nonnegative excess variance. -/

variable (P : HalfProfile L V (fun i x => f x i)) (h : Compatible (.finite L) f m)
  (j : Fin n) (hb : b ∈ Ioc 0 L)

local notation "K" => cut b f m j
local notation "ν" => TVScalar.B b (fun x => f x j)
local notation "C" => Affine.cov (uniform K)

include P hb

theorem axis_pos : 0 < square ν id :=
  (div_pos (pow_pos hb.1 2) (by norm_num : (0:ℝ) < 48)).trans_le (TVScalar.slice_id P j hb)

theorem width_pos : 0 < square ν (fun t => f t j) :=
  (by norm_num : (0:ℝ) < 1 / 16).trans_le (TVScalar.slice_f P j hb)

private theorem mem_base {g : ℝ → ℝ} {A : ℝ} (hc : ContinuousOn g (Ioo 0 b))
    (ha : ∀ x ∈ Ioo 0 b, |g x| ≤ A) : MemLp g 2 ν := by
  have := TVScalar.B_prob P j hb
  apply MemLp.of_bound (μ := ν) ((hc.aestronglyMeasurable measurableSet_Ioo).mono_ac
    (withDensity_absolutelyContinuous _ _)) A
  filter_upwards [TVScalar.B_supp b (fun x => f x j)] with x hx
  exact (Real.norm_eq_abs _).trans_le (ha x hx)

private theorem width_cont : ContinuousOn (fun x => f x j) (Ioo 0 b) := by
  have hc := (P.conc j).continuousOn_interior
  rw [interior_Ico] at hc
  exact hc.mono (Ioo_subset_Ioo le_rfl hb.2)

include h

theorem center_mem : MemLp (fun x => m x j) 2 ν := by
  have hp := (h.2 j).1.continuousOn_interior
  rw [MovingLaw.axis_eq, isOpen_Ioo.interior_eq] at hp
  have hs : Ioo 0 b ⊆ Ioo (-L) L :=
    fun _ hx => ⟨(neg_neg_of_pos P.len).trans hx.1, hx.2.trans_le hb.2⟩
  have hc : ContinuousOn (fun x => m x j) (Ioo 0 b) := by
    apply ((hp.mono hs).sub (width_cont P j hb)).congr
    intro x hx
    simp [abs_of_pos hx.1]
  obtain ⟨A, hA⟩ := ((compact h j hb).image (continuous_apply 1)).isBounded.exists_norm_le
  apply mem_base P j hb hc (A := A)
  intro x hx
  rw [← Real.norm_eq_abs]
  apply hA
  refine ⟨![x, m x j], subset_closure ?_, rfl⟩
  change |x| < b ∧ |m x j - m x j| ≤ f |x| j
  rw [abs_of_pos hx.1, sub_self, abs_zero]
  exact ⟨hx.2, (P.pos j x ⟨hx.1.le, hx.2.trans_le hb.2⟩).le⟩

/-- Pass from a second moment on each interval to its normalized base average.
Only the integral over the interval must be even. -/
private theorem cov_entry (k l : Fin 2) (q : ℝ → ℝ)
    (hq : ∀ x : ℝ, |x| ∈ Ico 0 b →
      (∫ y : Vec 1, (Fin.cons x y : Vec 2) k * (Fin.cons x y : Vec 2) l *
        (MovingLaw.box (coord m j x) (coord f j |x|)).indicator (fun _ => (1:ℝ)) y) =
        2 * (q |x| * f |x| j)) :
    C k l = ∫ x, q x ∂ν := by
  have hm : MeasurableSet (raw b f m j) := by
    rw [raw_eq]
    exact MovingLaw.measurableSet (compatible h j hb)
  have hi : Integrable ((raw b f m j).indicator (fun z => z k * z l)) := by
    rw [integrable_indicator_iff hm]
    exact (((continuous_apply k).mul (continuous_apply l)).continuousOn.integrableOn_compact
      (compact h j hb)).mono_set subset_closure
  have he : (∫ z, (raw b f m j).indicator (fun z => z k * z l) z) =
      2 * ∫ t in Ico 0 b, 2 * (q t * f t j) := by
    apply MovingLaw.integral_symmetric (n := 1) hi
    · intro x hx
      refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (hq x hx)
      rw [raw_eq]
      by_cases hy : y ∈ MovingLaw.box (coord m j x) (coord f j |x|)
      · rw [indicator_of_mem ((MovingLaw.cons_mem x y).mpr ⟨hx, hy⟩),
          indicator_of_mem hy, mul_one]
      · rw [indicator_of_notMem (fun hz => hy ((MovingLaw.cons_mem x y).mp hz).2),
          indicator_of_notMem hy, mul_zero]
    · intro x hx y
      rw [raw_eq]
      exact indicator_of_notMem (fun hz => hx ((MovingLaw.cons_mem x y).mp hz).1) _
  rw [Affine.cov, Matrix.of_apply, Sums.uniform_mean_zero (symmetric h j hb)]
  simp only [sub_zero, uniform]
  simp_rw [← Set.indicator_mul_right K (fun z => z k * z l)]
  rw [integral_indicator (compact h j hb).measurableSet, integral_mul_const,
    setIntegral_congr_set (cut_ae h j hb), ← integral_indicator hm, he, integral_const_mul,
    volume_cut P h j hb, TVScalar.B_expectation P j hb, prim,
    intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo,
    integral_Ico_eq_integral_Ioo]
  ring

theorem cov_axis : C 0 0 = square ν id := by
  apply cov_entry P h j hb 0 0 (fun t => t ^ 2)
  intro x hx
  have hr : ∀ i, 0 ≤ coord f j |x| i := fun _ => (P.pos j _ ⟨hx.1, hx.2.trans_le hb.2⟩).le
  simp only [Fin.cons_zero, integral_const_mul, MovingLaw.box_mass _ _ _ hr,
    Fin.prod_univ_one, coord, sq_abs]
  ring

theorem cov_cross : C 0 1 = moment ν (fun t => m t j) := by
  apply cov_entry P h j hb 0 1 (fun t => t * m t j)
  intro x hx
  have hr : ∀ i, 0 ≤ coord f j |x| i := fun _ => (P.pos j _ ⟨hx.1, hx.2.trans_le hb.2⟩).le
  have he : x * m x j = |x| * m |x| j := by
    rcases le_total 0 x with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, h.1 x ⟨hx.1, hx.2.trans_le hb.2⟩, Pi.neg_apply, neg_mul_neg]
  simp only [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_zero, Fin.cons_succ,
    mul_assoc x, integral_const_mul, MovingLaw.box_first _ _ _ hr 0, Fin.prod_univ_one, coord]
  rw [← mul_assoc, he]
  ring

theorem cov_fiber : C 1 1 = square ν (fun t => f t j) / 3 + square ν (fun t => m t j) := by
  have hf : Integrable (fun t => f t j ^ 2) ν :=
    Integrable.of_integral_ne_zero (width_pos P j hb).ne'
  rw [square, square, ← integral_div,
    ← integral_add (hf.div_const _) (center_mem P h j hb).integrable_sq]
  apply cov_entry P h j hb 1 1 (fun t => f t j ^ 2 / 3 + m t j ^ 2)
  intro x hx
  have hr : ∀ i, 0 ≤ coord f j |x| i := fun _ => (P.pos j _ ⟨hx.1, hx.2.trans_le hb.2⟩).le
  have he : m x j * m x j = m |x| j ^ 2 := by
    rcases le_total 0 x with ht | ht
    · rw [abs_of_nonneg ht, sq]
    · rw [abs_of_nonpos ht, h.1 x ⟨hx.1, hx.2.trans_le hb.2⟩, Pi.neg_apply, neg_sq, sq]
  simp only [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ,
    MovingLaw.box_second _ _ _ hr 0 0, ite_true, Fin.prod_univ_one, coord, he]
  ring

/-- The excess in the determinant is exactly the base variance times
the least-squares loss of the center. -/
theorem det_eq :
    (C).det = square ν id * (square ν (fun t => f t j) / 3 + loss ν (fun t => m t j)) := by
  have hx := mem_base P j hb (A := b) continuousOn_id fun x hx => by
    simpa only [id_eq, abs_of_pos hx.1] using hx.2.le
  have he : C 1 0 = C 0 1 := by
    simp only [Affine.cov, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [Matrix.det_fin_two, he, cov_axis P h j hb, cov_cross P h j hb, cov_fiber P h j hb,
    loss_formula hx (axis_pos P j hb) (center_mem P h j hb)]
  have hp := (axis_pos P j hb).ne'
  field_simp
  ring

theorem det_lower :
    square ν id * (square ν (fun t => f t j) / 3) ≤ (C).det := by
  rw [det_eq P h j hb]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (loss_nonneg _ _)) (axis_pos P j hb).le

/-- Section 5's planar cut estimate, with no linearity condition on the center. -/
theorem G_le :
    G (uniform K) ≤ 2 * Real.log (TVScalar.s b (fun x => f x j)) -
      Real.log (3 * square ν id) - Real.log (square ν (fun x => f x j)) := by
  have hs := TVScalar.s_pos P j hb
  have hx := axis_pos P j hb
  have hf := width_pos P j hb
  have hd := Real.log_le_log (mul_pos hx (div_pos hf (by norm_num))) (det_lower P h j hb)
  rw [G, LogConcaveEntropy278.gap,
    Sums.uniform_entropy (compact h j hb).measurableSet (volume_pos P h j hb),
    volume_cut P h j hb, Fintype.card_fin]
  refine (sub_le_sub_left hd _).trans_eq ?_
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hs.ne',
    Real.log_mul hx.ne' (div_pos hf (by norm_num : (0:ℝ) < 3)).ne',
    Real.log_div hf.ne' (by norm_num), Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hx.ne',
    show (12:ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  push_cast
  ring

end Fibers.PlaneCut
