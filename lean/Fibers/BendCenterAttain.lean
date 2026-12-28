-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterShape

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

namespace Data
variable (d : Data n) (η : Vec n)

def center (x : ℝ) : Vec n := fun i => η i * (d.z x - d.z (-x))

theorem center_odd : d.Odd (d.center η) := by
  intro x _
  ext i
  simp [center]
  ring

theorem center_form : d.Form (d.center η) 0 η := by
  intro x hx i
  have h : d.z (-x) = 0 := max_eq_right (by linarith [hx.1,d.ht])
  simp [center,h]

theorem center_symm : Symmetric (d.K (d.center η)) := by
  intro v
  have e (i) : (d.center η) (-v 0) i = - (d.center η) (v 0) i := by
    simp [center]
    ring
  simp only [memK, Pi.neg_apply, abs_neg, e, neg_sub_neg, abs_sub_comm]

theorem z_abs (x : ℝ) : d.z |x| = d.z x + d.z (-x) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, show d.z (-x) = 0 from max_eq_right (by linarith [d.ht]), add_zero]
  · rw [abs_of_nonpos hx, show d.z x = 0 from max_eq_right (by linarith [d.ht]), zero_add]

theorem z_blend {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (x y : ℝ) :
    d.z (u*x+v*y) ≤ u*d.z x+v*d.z y := by
  apply max_le
  · have ht := congrArg (fun r => r*d.t) hs
    change (u+v)*d.t = 1*d.t at ht
    linarith only [ht, mul_le_mul_of_nonneg_left (show x-d.t ≤ d.z x from le_max_left ..) hu,
      mul_le_mul_of_nonneg_left (show y-d.t ≤ d.z y from le_max_left ..) hv]
  · exact add_nonneg (mul_nonneg hu (le_max_right ..)) (mul_nonneg hv (le_max_right ..))

theorem center_convex (hη : ∀ i, |η i| ≤ d.b i) : Convex ℝ (d.K (d.center η)) := by
  intro x hx y hy u v hu hv hs
  rw [memK] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rw [abs_le]
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx.1
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy.1
    constructor
    · simpa only [← add_mul, hs, one_mul] using
        add_le_add (mul_le_mul_of_nonneg_left hx₁ hu) (mul_le_mul_of_nonneg_left hy₁ hv)
    · simpa only [← add_mul, hs, one_mul] using
        add_le_add (mul_le_mul_of_nonneg_left hx₂ hu) (mul_le_mul_of_nonneg_left hy₂ hv)
  intro i
  have hX := hx.2 i
  have hY := hy.2 i
  simp only [w, center, z_abs, abs_le] at hX hY ⊢
  have h₁ := d.z_blend hu hv hs (x 0) (y 0)
  have h₂ := d.z_blend hu hv hs (-x 0) (-y 0)
  rw [show u*(-x 0)+v*(-y 0) = -(u*x 0+v*y 0) by ring] at h₂
  have hm := sub_nonneg.mpr (abs_le.mp (hη i)).2
  have hp : 0 ≤ d.b i + η i := by linarith [(abs_le.mp (hη i)).1]
  constructor
  · linarith only [hs, mul_le_mul_of_nonneg_left hX.1 hu, mul_le_mul_of_nonneg_left hY.1 hv,
      mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hm]
  · linarith only [hs, mul_le_mul_of_nonneg_left hX.2 hu, mul_le_mul_of_nonneg_left hY.2 hv,
      mul_le_mul_of_nonneg_left h₁ hm, mul_le_mul_of_nonneg_left h₂ hp]

@[fun_prop] theorem center_cont (i : Fin n) : Continuous (fun x => d.center η x i) := by
  unfold center
  fun_prop

theorem center_compact (hη : ∀ i, |η i| ≤ d.b i) :
    IsCompact (d.K (d.center η)) := by
  have hc : IsClosed (d.K (d.center η)) := by
    have e : d.K (d.center η) = {v : Vec (n+1) | |v 0| ≤ d.t+1} ∩
        ⋂ i : Fin n, {v : Vec (n+1) | |v i.succ - d.center η (v 0) i| ≤ d.w i |v 0|} := by
      ext v
      simp [memK]
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le (by unfold center; fun_prop) (by fun_prop))
  apply (isCompact_Icc (a := fun _ : Fin (n+1) => -(d.t+1))
    (b := fun _ => d.t+1)).of_isClosed_subset hc
  intro v hv
  rw [memK] at hv
  have h (j : Fin (n+1)) : |v j| ≤ d.t+1 := by
    cases j using Fin.cases with
    | zero => exact hv.1
    | succ i =>
      have hm : |d.center η (v 0) i| ≤ d.b i * d.z |v 0| := by
        rw [center, abs_mul, z_abs]
        apply mul_le_mul (hη i) _ (abs_nonneg _) (d.hb i).1
        rw [abs_le]
        constructor <;> linarith [show 0 ≤ d.z (v 0) from le_max_right ..,
          show 0 ≤ d.z (-v 0) from le_max_right ..]
      have e := hv.2 i
      unfold w at e
      linarith [abs_sub_abs_le_abs_sub (v i.succ) (d.center η (v 0) i),d.ht]
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

theorem center_body (hη : ∀ i, |η i| ≤ d.b i) : Body (d.K (d.center η)) := by
  refine ⟨d.center_compact η hη, d.center_convex η hη, 0, ?_⟩
  let s := {v : Vec (n+1) | |v 0| < d.t+1} ∩
    ⋂ i : Fin n, {v : Vec (n+1) | |v i.succ - d.center η (v 0) i| < d.w i |v 0|}
  have hs : IsOpen s := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt (by unfold center; fun_prop) (by fun_prop))
  have hsub : s ⊆ d.K (d.center η) := by
    intro v hv
    exact d.memK.mpr ⟨hv.1.le, fun i => (show _ < _ from mem_iInter.mp hv.2 i).le⟩
  apply interior_maximal hsub hs
  simp [s, center, w, z, max_eq_right (neg_nonpos.mpr d.ht), d.end_pos]

end Data

end Fibers.BendCenter
