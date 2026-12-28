-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientPath

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

variable (d : Data n)

def tailD (z : ℝ) := (d.t+z)^2 / d.Q +
  alpha d * (z - d.U/d.Q*(d.t+z))^2 +
  (∑ i, diagWeight d i * (1-d.b i*z)^2) - ((n:ℝ)+3)

theorem D_tail {z : ℝ} (hz : 0 ≤ z) : D d (d.t+z) = tailD d z := by
  simp [D, tailD, Data.w, Data.z, max_eq_left hz]

theorem transfer {f g : ℝ → ℝ} {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hu : UniqueDiffOn ℝ s)
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g y x) (he : EqOn f g s) :
    deriv f x = y := by
  have h := hu x hx
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin h]
  exact (hg.hasDerivWithinAt.congr he (he hx)).derivWithin h

theorem tail_deriv (f : ℝ → ℝ) (hf : Continuous f) :
    HasDerivAt (fun L => tail d.b L f) (f 1 * d.h₀ 1) 1 := by
  have h := hf.mul d.cont_h₀
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem change_end :
    changeValue d (1*d.h₀ 1) ((d.t+1)^2*d.h₀ 1) ((d.t+1)*1*d.h₀ 1) (1^2*d.h₀ 1)
      (fun i => (1-d.b i*1)^2*d.h₀ 1) (fun _ => 0) = d.h₀ 1 * D d (d.t+1) / d.p := by
  rw [D_tail d zero_le_one, tailD, changeValue]
  have h : (∑ i, diagWeight d i * ((1-d.b i*1)^2*d.h₀ 1)) =
      (∑ i, diagWeight d i * (1-d.b i*1)^2)*d.h₀ 1 := by
    simp only [Finset.sum_mul, mul_assoc]
  rw [h]
  simp only [mul_zero, zero_div, Finset.sum_const_zero, add_zero]
  ring

theorem path_deriv_end :
    HasDerivAt (path d.t d.b) (d.h₀ 1 * D d (d.t+1) / d.p) 1 := by
  rw [← change_end]
  exact value_deriv d
    (c := fun L i => d.t + tail d.b L (fun z => (1-d.b i*z)^2))
    (b := fun _ => d.b)
    ((tail_deriv d (fun _ => 1) continuous_const).const_add _)
    ((tail_deriv d (fun z => (d.t+z)^2) (by fun_prop)).const_add _)
    (tail_deriv d (fun z => (d.t+z)*z) (by fun_prop))
    (tail_deriv d (fun z => z^2) (by fun_prop))
    (fun i => (tail_deriv d (fun z => (1-d.b i*z)^2) (by fun_prop)).const_add _)
    (fun i => hasDerivAt_const _ _) (base_p d) (base_j d) (base_u d) (base_l d)
    (base_c d) rfl

/-- The physical endpoint path agrees with the rescaled objective from the left
even when some slopes are one. Both paths are differentiable at L = 1. -/
theorem endpoint_identity : deriv (endpoint d) 1 = d.h₀ 1 * D d (d.t+1) / d.p := by
  apply transfer (s := Icc ((1:ℝ)/2) 1) (by constructor <;> norm_num)
    (uniqueDiffOn_Icc (by norm_num)) ((endpoint_smooth d).differentiableAt (by norm_num))
    (path_deriv_end d)
  intro L hL
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  let e : Data n := ⟨d.t/L, fun i => L*d.b i, div_nonneg d.ht hp.le,
    fun i => ⟨mul_nonneg hp.le (d.hb i).1,
      (mul_le_of_le_one_left (d.hb i).1 hL.2).trans (d.hb i).2⟩⟩
  have he : (fun i => e.b i/L) = d.b := by
    ext i
    exact mul_div_cancel_left₀ _ hp.ne'
  have ht : L*e.t = d.t := mul_div_cancel₀ _ hp.ne'
  change objective e.t e.b = _
  rw [← path_scale e hp, he, ht]

end Fibers.BendVary.Gradient
