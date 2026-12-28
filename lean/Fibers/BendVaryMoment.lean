-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterReduce

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

variable (d : Data n)

theorem z_mem {x : ℝ} (hx : x ∈ Icc 0 (d.t+1)) : d.z x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [hx.2]) zero_le_one⟩

theorem z_tail {v : ℝ} (hv : 0 ≤ v) : d.z (d.t+v) = v := by simp [Data.z, max_eq_left hv]

theorem positive_tail {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < d.h (d.t+v) := by
  rw [Data.h, z_tail d hv.1.le]
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((mul_le_of_le_one_left hv.1.le (d.hb i).2).trans_lt hv.2)

theorem avg_strict {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (d.t+1)))
    (hg : ContinuousOn g (Icc 0 (d.t+1)))
    (hle : ∀ x ∈ Icc 0 (d.t+1), f x ≤ g x)
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hlt : f (d.t+v) < g (d.t+v)) :
    d.avg f < d.avg g := by
  apply (div_lt_div_iff_of_pos_right d.p_pos).mpr
  apply sub_pos.mp
  have h₁ : ContinuousOn (fun x => g x * d.h x) (Icc 0 (d.t+1)) :=
    hg.mul d.cont_h.continuousOn
  have h₂ : ContinuousOn (fun x => f x * d.h x) (Icc 0 (d.t+1)) :=
    hf.mul d.cont_h.continuousOn
  unfold Data.raw
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable_of_Icc d.end_pos.le)
    (h₂.intervalIntegrable_of_Icc d.end_pos.le)]
  apply intervalIntegral.integral_pos d.end_pos (h₁.sub h₂)
  · intro x hx
    have hm : x ∈ Icc 0 (d.t+1) := ⟨hx.1.le,hx.2⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hle x hm) (d.h₀_nonneg (z_mem d hm)))
  · exact ⟨d.t+v, ⟨add_nonneg d.ht hv.1.le, add_le_add_right hv.2.le _⟩,
      sub_pos.mpr (mul_lt_mul_of_pos_right hlt (positive_tail d hv))⟩

theorem S_pos : 0 < d.S := by
  have h : d.avg (fun _ => 0) = 0 := by simp [Data.avg, Data.raw]
  rw [← h]
  exact avg_strict d continuousOn_const d.cont_z.continuousOn (fun x hx => (z_mem d hx).1)
    (v := 1/2) (by constructor <;> norm_num) (by rw [z_tail d (by norm_num)]; norm_num)

theorem T_lt_S : d.T < d.S := by
  apply avg_strict d (f := fun x => d.z x ^ 2) (g := d.z)
    (by fun_prop) d.cont_z.continuousOn _ (v := 1/2) (by constructor <;> norm_num)
  · rw [z_tail d (by norm_num)]; norm_num
  intro x hx
  obtain ⟨h₁,h₂⟩ := z_mem d hx
  exact pow_le_of_le_one h₁ h₂ (by decide)

private theorem h_anti : AntitoneOn d.h₀ (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  apply Finset.prod_le_prod₀
  · intro i _
    exact sub_nonneg.mpr ((mul_le_of_le_one_left hy.1 (d.hb i).2).trans hy.2)
  · intro i _
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (d.hb i).1) _

/-- Compare the decreasing tail density with its midpoint height. -/
theorem S_half : d.S ≤ 1/2 := by
  have ha : 0 ≤ ∫ z in (0:ℝ)..1, (1/2:ℝ)*d.h₀ z - z*d.h₀ z +
      d.h₀ (1/2)*z - d.h₀ (1/2)/2 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro z hz
    have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    rcases le_total z (1/2) with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (h_anti d hz hm h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (h_anti d hm hz h))]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const] at ha
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul, one_mul] at ha
  change 0 ≤ 1/2*d.P - d.S₀ + d.h₀ (1/2)*(1/2) - d.h₀ (1/2)/2 at ha
  have hs : d.p*d.S = d.S₀ := by
    rw [Data.S, d.p_avg]
    simpa [Data.S₀] using d.raw_z (fun _ => 1) continuous_const
  apply (mul_le_mul_iff_right₀ d.p_pos).mp
  rw [hs, d.p_eq]
  linarith only [ha, d.ht]

theorem variance_pos : 0 < d.T - d.S^2 := by
  have he (x : ℝ) : (d.z x-d.S)^2 =
      (d.z x^2 + (-(2*d.S))*d.z x) + d.S^2 * 1 := by ring
  have hp : d.avg (fun _ => 0) < d.avg (fun x => (d.z x-d.S)^2) := by
    apply avg_strict d continuousOn_const (by fun_prop) (fun _ _ => sq_nonneg _)
      (v := 3/4) (by constructor <;> norm_num)
    rw [z_tail d (by norm_num)]
    exact pow_pos (by linarith [S_half d]) _
  have hz : d.avg (fun _ => 0) = 0 := by simp [Data.avg, Data.raw]
  have h1 : d.avg (fun _ => 1) = 1 := div_self d.p_pos.ne'
  simp only [hz, he] at hp
  rw [d.avg_add _ _ (by fun_prop) (by fun_prop), d.avg_add _ _ (by fun_prop) (by fun_prop),
    d.avg_scale, d.avg_scale, h1] at hp
  change 0 < d.T + -(2*d.S)*d.S + d.S^2*1 at hp
  linarith only [hp]

theorem quadratic_pos (z : ℝ) : 0 < z^2 - 2*d.S*z + d.T := by
  nlinarith only [sq_nonneg (z-d.S), variance_pos d]

end Fibers.BendVary
