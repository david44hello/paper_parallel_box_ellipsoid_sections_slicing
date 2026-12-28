-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidRigid
public import Fibers.EllipsoidLaw
public import Fibers.ParallelDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock
variable {A : ℝ → Frame n}

theorem lhs_pos (hk : Axial K b V) (hs : Sliced K b A) : 0 < (profile A b V).lhs :=
  mul_pos (mul_pos (by norm_num) (avg_sq_pos hk hs))
    (A_posDef (reg hk hs) (reg hk hs).interval).det_pos

theorem rhs_pos (hk : Axial K b V) (hs : Sliced K b A) : 0 < (profile A b V).rhs :=
  mul_pos (pow_pos (mass_pos (reg hk hs) (reg hk hs).interval) _) (Real.exp_pos _)

/-- In the gap difference, the common ball volume and covariance scale cancel.
The remaining terms are exactly the two sides of the profile comparison. -/
theorem gap_identity (hk : Axial K b V) (hs : Sliced K b A) :
    G (density K b V) - G (Fibers.uniform (ball n)) =
      Real.log (profile A b V).rhs - Real.log (profile A b V).lhs := by
  have hm := mass_pos (reg hk hs) (reg hk hs).interval
  have hq := avg_sq_pos hk hs
  have hd := (A_posDef (reg hk hs) (reg hk hs).interval).det_pos
  have hv := vol_pos hk.dimension
  have hu : 0 < ((n:ℝ)+2)⁻¹ ^ n := by positivity
  have hl : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [ball_gap hk.dimension, Ball.ballGap, ← vol_ball hk.dimension, G, gap, Fintype.card_fin,
    joint_entropy hk hs, normalizer hk hs, cov_det hk hs, Profile.rhs, Profile.lhs,
    Real.log_mul (mul_pos two_pos hv).ne' hm.ne', Real.log_mul two_ne_zero hv.ne',
    Real.log_mul hq.ne' (mul_pos hu hd).ne', Real.log_mul hu.ne' hd.ne',
    Real.log_mul (pow_pos hm 2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow _ 2,
    Real.log_mul (mul_pos (by norm_num : (0:ℝ) < 3) hq).ne' hd.ne',
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hq.ne', hl,
    show (profile A b V).V = V from rfl]
  push_cast
  ring

theorem centered (hk : Axial K b V) (hs : Sliced K b A) :
    G (Fibers.uniform (ball n)) ≤ G (density K b V) ∧
    (G (density K b V) = G (Fibers.uniform (ball n)) ↔
      (∀ t ∈ Ico 0 b, V t = V 0) ∧ Forms A b) := by
  obtain ⟨_,hle,heq⟩ := comparison hk hs
  constructor
  · rw [← sub_nonneg, gap_identity hk hs, sub_nonneg]
    exact Real.log_le_log (lhs_pos hk hs) hle
  · rw [← sub_eq_zero, gap_identity hk hs, sub_eq_zero, eq_comm,
      ← rigid_iff hk.dimension hk.pos hk.body.2.1 hs hk.weight, ← heq]
    exact ⟨fun h => Real.log_injOn_pos (lhs_pos hk hs) (rhs_pos hk hs) h,
      congrArg Real.log⟩

theorem axial_shear (hk : Axial K b V) (v : Vec n) : Axial (shear v ⁻¹' K) b V := by
  let e := (shear v).toContinuousLinearEquiv.toHomeomorph
  refine ⟨hk.dimension, hk.pos, ⟨e.isCompact_preimage.mpr hk.body.1,
    hk.body.2.1.linear_preimage (shear v).toLinearMap, ?_⟩, ?_, ?_, hk.weight⟩
  · change (interior (e ⁻¹' K)).Nonempty
    rw [← e.preimage_interior]
    exact hk.body.2.2.preimage e.surjective
  · intro z
    change shear v z ∈ K ↔ shear v (-z) ∈ K
    rw [map_neg, ← hk.symmetric]
  · rw [← hk.projection]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨shear v z,hz,shear_head _ _⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,rfl⟩ := (shear v).surjective z
      exact ⟨y,hz,rfl⟩

/-- The shear preserves the gap. The two discarded hyperplanes are null. -/
theorem transfer (hk : Axial K b V) {v : Vec n} (hs : Sliced (shear v ⁻¹' K) b A) :
    FiniteLaw (weighted K V) ∧ G (weighted K V) = G (density (shear v ⁻¹' K) b V) := by
  refine Parallel.transfer (shear v) one_ne_zero ?_
    (indicator_nonneg (fun _ _ => (Real.exp_pos _).le)) (finite (axial_shear hk v) hs)
  filter_upwards [Parallel.ae_off_ends n b] with z hz
  have ht : head ((shear v).symm z) = head z :=
    (shear_head v _).symm.trans (congrArg head ((shear v).apply_symm_apply z))
  have he : (shear v).symm z ∈ strip (shear v ⁻¹' K) b ↔ z ∈ K := by
    simp only [strip, mem_ofPred_eq, mem_preimage, LinearEquiv.apply_symm_apply, ht]
    exact ⟨And.left, fun h => ⟨h,(Parallel.head_bound hk h).lt_of_ne hz⟩⟩
  simp only [raw, Set.indicator, he, one_mul, potential, ht]

/-- Proposition 4.4, including both directions of the equality classification. -/
theorem prop44 : EllipsoidClaim := by
  intro n K b V hk c v h
  obtain ⟨A,hs⟩ := straighten hk h
  obtain ⟨hf,hg⟩ := transfer hk hs
  obtain ⟨hle,he⟩ := centered (axial_shear hk v) hs
  rw [forms_iff hk.pos hs] at he
  refine ⟨hf, hle.trans_eq hg.symm, ?_, by rw [hg]; exact he⟩
  intro hn
  rw [ball_gap hk.dimension]
  exact Ball.ballGap_pos hn

end Fibers.Ellipsoid
