-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

theorem EvenLaw.integrable {f : Density n} (hf : EvenLaw f) : Integrable f := by
  by_contra h
  have hm := hf.mass
  rw [integral_undef h] at hm
  exact zero_ne_one hm

theorem tv_nonneg (f g : Density n) : 0 ≤ tv f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem distCube_nonneg (f : Density n) : 0 ≤ distCube f :=
  le_ciInf fun _ => tv_nonneg _ _

theorem distCube_le (f : Density n) (A : Frame n) :
    distCube f ≤ tv f (unif (A '' cube n)) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun _ => tv_nonneg _ _⟩ A

theorem distCube_lt_iff (f : Density n) (a : ℝ) :
    distCube f < a ↔ ∃ A : Frame n, tv f (unif (A '' cube n)) < a := by
  constructor
  · intro h
    by_contra! hall
    exact (not_le.mpr h) (le_ciInf hall)
  · rintro ⟨A, h⟩
    exact (distCube_le f A).trans_lt h

theorem cube_vol (n : ℕ) : vol (cube n) = 2 ^ n := by
  unfold vol cube Measure.real
  rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num

theorem cube_body (n : ℕ) : Body (cube n) := by
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, ?_⟩
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    change Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => (1 : ℝ)) ∈ 𝓝 (0 : Space n)
    refine mem_of_superset (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num)) ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hb (i : Fin n) : |x i| ≤ 1 :=
      (norm_le_pi_norm x i).trans hx.le
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  · rintro x ⟨hl, hu⟩
    constructor <;> intro i
    · simpa using neg_le_neg (hu i)
    · simpa using neg_le_neg (hl i)

theorem cube_feasible_one (n : ℕ) : feasible (cube n) 1 := by
  refine ⟨le_rfl, LinearEquiv.refl ℝ _, ?_, ?_⟩
  · change dilate (1 : ℝ)⁻¹ (cube n) ⊆ id '' cube n
    simp [dilate]
  · change id '' cube n ⊆ cube n
    simp

theorem bm_cube (n : ℕ) : bm (cube n) = 1 := by
  unfold bm
  have hm : (1 : ℝ) ∈ {r | feasible (cube n) r} := cube_feasible_one n
  exact le_antisymm (csInf_le ⟨1, fun _ hr => hr.1⟩ hm)
    (le_csInf ⟨1, hm⟩ fun _ hr => hr.1)

theorem cube_dist_zero (n : ℕ) : distCube (unif (cube n)) = 0 := by
  refine le_antisymm ?_ (distCube_nonneg _)
  have h : distCube (unif (cube n)) ≤ tv (unif (cube n)) (unif (id '' cube n)) :=
    distCube_le _ (LinearEquiv.refl ℝ _)
  simpa [tv] using h

theorem cube_example :
    ∃ K : Set (Space 2), Body K ∧ 0 < vol K ∧ bm K ≤ 1 + radius 2 ∧ distCube (unif K) = 0 := by
  refine ⟨cube 2, cube_body _, ?_, ?_, cube_dist_zero _⟩
  · rw [cube_vol]; norm_num
  · rw [bm_cube]; norm_num [radius]

end CubeLocal
