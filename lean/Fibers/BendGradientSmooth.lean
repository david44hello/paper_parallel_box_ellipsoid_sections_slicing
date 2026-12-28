-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientFirst

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

/-- Smoothness of a family of admissible data only refers to its two
coordinates. The range proofs need no topology. -/
structure SmoothAt (e : ℝ → Data n) (x : ℝ) : Prop where
  ht : ContDiffAt ℝ 2 (fun y => (e y).t) x
  hb : ContDiffAt ℝ 2 (fun y => (e y).b) x

namespace SmoothAt
variable {e : ℝ → Data n} {x : ℝ} (h : SmoothAt e x)
include h

theorem b (i : Fin n) : ContDiffAt ℝ 2 (fun y => (e y).b i) x :=
  contDiffAt_pi.mp h.hb i

theorem P : ContDiffAt ℝ 2 (fun y => (e y).P) x := by
  simpa only [moment_zero] using moment_contDiffAt 0 h.hb

theorem S₀ : ContDiffAt ℝ 2 (fun y => (e y).S₀) x := by
  simpa only [moment_one] using moment_contDiffAt 1 h.hb

theorem T₀ : ContDiffAt ℝ 2 (fun y => (e y).T₀) x := moment_contDiffAt 2 h.hb

theorem p : ContDiffAt ℝ 2 (fun y => (e y).p) x := by
  simp_rw [Data.p_eq]
  exact h.ht.add h.P

theorem S : ContDiffAt ℝ 2 (fun y => (e y).S) x := by
  have he (d : Data n) : d.S = d.S₀ / d.p := by
    rw [eq_div_iff d.p_pos.ne', mul_comm]
    exact (base_s d).symm
  simp_rw [he]
  exact h.S₀.div h.p (e x).p_pos.ne'

theorem T : ContDiffAt ℝ 2 (fun y => (e y).T) x := by
  have he (d : Data n) : d.T = d.T₀ / d.p := by
    rw [eq_div_iff d.p_pos.ne', mul_comm, d.p_T]
  simp_rw [he]
  exact h.T₀.div h.p (e x).p_pos.ne'

theorem U : ContDiffAt ℝ 2 (fun y => (e y).U) x := by
  have he (d : Data n) : d.U = (d.t*d.S₀+d.T₀)/d.p := by
    rw [eq_div_iff d.p_pos.ne', mul_comm, d.p_U]
  simp_rw [he]
  exact ((h.ht.mul h.S₀).add h.T₀).div h.p (e x).p_pos.ne'

theorem Q : ContDiffAt ℝ 2 (fun y => (e y).Q) x := by
  have he (d : Data n) : d.Q = d.J/d.p := by
    rw [eq_div_iff d.p_pos.ne', mul_comm, d.p_Q]
  simp_rw [he]
  apply ContDiffAt.div _ h.p (e x).p_pos.ne'
  have ht := h.ht
  have hP := h.P
  have hS := h.S₀
  have hT := h.T₀
  unfold Data.J
  fun_prop

theorem r : ContDiffAt ℝ 2 (fun y => (e y).r) x := by
  unfold Data.r
  exact h.T.sub ((h.U.pow 2).div h.Q (e x).Q_pos.ne')

theorem width (i : Fin n) : ContDiffAt ℝ 2 (fun y => (e y).A i) x := by
  simp_rw [Data.A_eq]
  have hb := h.b i
  have hs := h.S
  have ht := h.T
  fun_prop

theorem B : ContDiffAt ℝ 2 (fun y => (e y).B (e y).b) x := by
  unfold Data.B
  apply ContDiffAt.sum
  intro i _
  exact ((h.b i).pow 2).div (h.width i) ((e x).A_pos i).ne'

theorem factor : ContDiffAt ℝ 2 (fun y => 1+3*(e y).r*(e y).B (e y).b) x :=
  contDiffAt_const.add ((contDiffAt_const.mul h.r).mul h.B)

theorem beta_smooth : ContDiffAt ℝ 2 (fun y => beta (e y)) x :=
  (contDiffAt_const.mul h.r).div h.factor (factor_pos (e x)).ne'

theorem alpha_smooth : ContDiffAt ℝ 2 (fun y => alpha (e y)) x :=
  (contDiffAt_const.mul h.B).div h.factor (factor_pos (e x)).ne'

theorem diag (i : Fin n) : ContDiffAt ℝ 2 (fun y => diagWeight (e y) i) x := by
  have hp := ((e x).A_pos i).ne'
  exact (contDiffAt_const.div (h.width i) hp).sub
    ((h.beta_smooth.mul ((h.b i).pow 2)).div ((h.width i).pow 2) (pow_ne_zero _ hp))

end SmoothAt

end Fibers.BendVary.Gradient
