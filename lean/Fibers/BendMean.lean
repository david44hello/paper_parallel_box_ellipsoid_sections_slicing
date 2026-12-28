-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendFunction

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Fibers.BendVary
open BendCenter

variable {n : ℕ} (d : Data n)

theorem B_nonneg : 0 ≤ d.B d.b := by
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (d.A_pos i).le

theorem denom_pos : 0 < 1+3*d.r*d.B d.b :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (by norm_num) d.r_nonneg) (B_nonneg d))

theorem beta_nonneg : 0 ≤ beta d :=
  div_nonneg (mul_nonneg (by norm_num) d.r_nonneg) (denom_pos d).le

theorem alpha_nonneg : 0 ≤ alpha d :=
  div_nonneg (mul_nonneg (by norm_num) (B_nonneg d)) (denom_pos d).le

theorem diagWeight_pos (i : Fin n) : 0 < diagWeight d i := by
  have hA := d.A_pos i
  have hb : d.b i ^ 2 / d.A i ≤ d.B d.b :=
    Finset.single_le_sum (f := fun j => d.b j ^ 2 / d.A j)
      (fun j _ => div_nonneg (sq_nonneg _) (d.A_pos j).le) (Finset.mem_univ i)
  have hu : beta d * d.B d.b < 1 := by
    unfold beta
    rw [div_mul_eq_mul_div,div_lt_one (denom_pos d)]
    linarith
  have ht := (mul_le_mul_of_nonneg_left hb (beta_nonneg d)).trans_lt hu
  unfold diagWeight
  apply sub_pos.mpr
  rw [sq (d.A i), ← div_div, div_lt_div_iff_of_pos_right hA]
  simpa only [mul_div_assoc] using ht

theorem avg_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    d.avg (fun x => f x + g x) = d.avg f + d.avg g := by
  unfold Data.avg Data.raw
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (f := fun x => f x * d.h x) (g := fun x => g x * d.h x)
    ((hf.mul d.cont_h).intervalIntegrable _ _)
    ((hg.mul d.cont_h).intervalIntegrable _ _), add_div]

theorem avg_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    d.avg (fun x => f x - g x) = d.avg f - d.avg g := by
  unfold Data.avg Data.raw
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun x => f x * d.h x) (g := fun x => g x * d.h x)
    ((hf.mul d.cont_h).intervalIntegrable _ _)
    ((hg.mul d.cont_h).intervalIntegrable _ _), sub_div]

theorem avg_mul (c : ℝ) (f : ℝ → ℝ) :
    d.avg (fun x => c * f x) = c * d.avg f := by
  unfold Data.avg Data.raw
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_const (c : ℝ) : d.avg (fun _ => c) = c := by
  have he := avg_mul d c (fun _ => 1)
  simp only [mul_one] at he
  rw [he, Data.avg, show d.raw (fun _ => 1) = d.p from rfl, div_self d.p_pos.ne',mul_one]

theorem avg_sum (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    d.avg (fun x => ∑ i, f i x) = ∑ i, d.avg (f i) := by
  unfold Data.avg Data.raw
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i (x : ℝ) => f i x * d.h x)
    (fun i _ => ((hf i).mul d.cont_h).intervalIntegrable _ _), Finset.sum_div]

theorem avg_residual :
    d.avg (fun x => (d.z x - d.U/d.Q*x)^2) = d.r := by
  have he (x : ℝ) : (d.z x - d.U/d.Q*x)^2 =
      d.z x^2 - 2*(d.U/d.Q)*(x*d.z x) + (d.U/d.Q)^2*x^2 := by ring
  simp_rw [he]
  rw [avg_add _ _ _ (by fun_prop) (by fun_prop),
      avg_sub _ _ _ (by fun_prop) (by fun_prop),avg_mul,avg_mul]
  change d.T - 2 * (d.U / d.Q) * d.U + (d.U/d.Q)^2*d.Q = _
  rw [Data.r]
  field_simp [d.Q_pos.ne']
  ring

theorem avg_diagonal :
    d.avg (fun x => ∑ i, diagWeight d i * (d.w i x)^2) = n - beta d * d.B d.b := by
  rw [avg_sum d (fun i x => diagWeight d i * (d.w i x)^2) (fun i => by fun_prop)]
  simp_rw [avg_mul]
  have he (i : Fin n) : diagWeight d i * d.A i = 1 - beta d * (d.b i ^ 2 / d.A i) := by
    unfold diagWeight
    field_simp [(d.A_pos i).ne']
  change (∑ i, diagWeight d i * d.A i) = _
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Data.B]

theorem D_avg : d.avg (D d) = -2 := by
  unfold D
  have he (x : ℝ) : x^2/d.Q = (d.Q)⁻¹*x^2 := by ring
  simp_rw [he]
  rw [avg_sub _ _ _ (by fun_prop) (by fun_prop),
    avg_add _ _ _ (by fun_prop) (by fun_prop),
    avg_add _ _ _ (by fun_prop) (by fun_prop), avg_const, avg_diagonal,
    avg_mul, avg_mul,avg_residual]
  change d.Q⁻¹*d.Q + alpha d * d.r + ((n : ℝ)-beta d*d.B d.b) - (n+3:ℝ) = _
  rw [inv_mul_cancel₀ d.Q_pos.ne']
  unfold alpha beta
  ring

end Fibers.BendVary
