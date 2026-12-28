-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientLog

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

def dens (b : Vec n) (z : ℝ) := ∏ i, (1-b i*z)
def tail (b : Vec n) (L : ℝ) (f : ℝ → ℝ) := ∫ z in (0:ℝ)..L, f z * dens b z

/-- Physical coordinates. The plateau ends at t, the full tail has length L. -/
def path (t : ℝ) (b : Vec n) (L : ℝ) :=
  value (t + tail b L (fun _ => 1))
    (t^3/3 + tail b L (fun z => (t+z)^2))
    (tail b L (fun z => (t+z)*z)) (tail b L (fun z => z^2))
    (fun i => t + tail b L (fun z => (1-b i*z)^2)) b

variable (d : Data n)

theorem base_p : d.t + tail d.b 1 (fun _ => 1) = d.p := by
  simp [d.p_eq, Data.P, tail, dens, Data.h₀]

theorem base_j : d.t^3/3 + tail d.b 1 (fun z => (d.t+z)^2) = d.p*d.Q := by
  rw [Data.Q, d.p_avg, d.raw_split _ (by fun_prop), integral_pow]
  change d.t^3/3 + tail d.b 1 _ = _ + tail d.b 1 (fun z => (d.t+z)^2)
  congr 1
  push_cast
  ring

theorem base_u : tail d.b 1 (fun z => (d.t+z)*z) = d.p*d.U := by
  rw [Data.U, d.p_avg, d.raw_z (fun x => x) continuous_id]
  rfl

theorem base_l : tail d.b 1 (fun z => z^2) = d.p*d.T := d.p_T.symm

theorem base_c (i) : d.t + tail d.b 1 (fun z => (1-d.b i*z)^2) = d.p*d.A i :=
  (d.p_A i).symm

theorem value_scale {L : ℝ} (hL : 0 < L) :
    value (L*d.p) (L^3*(d.p*d.Q)) (L^3*(d.p*d.U)) (L^3*(d.p*d.T))
      (fun i => L*(d.p*d.A i)) (fun i => d.b i/L) = Real.log (d.R d.b) := by
  have hp := d.p_pos
  have hq := d.Q_pos
  have hf := factor_pos d
  have hz : Z (L^3*(d.p*d.Q)) (L^3*(d.p*d.U)) (L^3*(d.p*d.T)) = L^3*(d.p*d.r) := by
    rw [← Z_eq]
    unfold Z
    field_simp
  have hb : B₁ (fun i => L*(d.p*d.A i)) (fun i => d.b i/L) =
      B₁ (fun i => d.p*d.A i) d.b / L^3 := by
    rw [B₁, B₁, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have := d.A_pos i
    field_simp
  have he : 1+3*(L^3*(d.p*d.r))*(B₁ (fun i => d.p*d.A i) d.b / L^3) =
      1+3*d.r*d.B d.b := by
    rw [B₁_eq]
    field_simp
  have hc (i) : Real.log (L*(d.p*d.A i)) = Real.log L + (Real.log d.p + Real.log (d.A i)) := by
    have := d.A_pos i
    rw [Real.log_mul hL.ne' (by positivity), Real.log_mul hp.ne' this.ne']
  have ha : 0 < ∏ i, d.A i := Finset.prod_pos fun i _ => d.A_pos i
  rw [value, hz, hb, he, Data.R, Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hf.ne', Real.log_div (by positivity) (by positivity),
    Real.log_prod (fun i _ => (d.A_pos i).ne')]
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.log_mul (show (3:ℝ) ≠ 0 by norm_num) hq.ne',
    Real.log_mul hL.ne' hp.ne', Real.log_mul (pow_ne_zero 3 hL.ne') (mul_pos hp hq).ne',
    Real.log_mul hp.ne' hq.ne', Real.log_pow]
  push_cast
  ring

theorem tail_scale {L : ℝ} (hL : 0 < L) (f g : ℝ → ℝ) (c : ℝ)
    (he : ∀ z, f (L*z) = c*g z) :
    tail (fun i => d.b i/L) L f = L*c*tail d.b 1 g := by
  have hd (z : ℝ) : dens (fun i => d.b i/L) (L*z) = dens d.b z := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp
    field_simp
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun z => f z * dens (fun i => d.b i/L) z) hL.ne'
  simp only [he,hd,mul_zero,mul_one,smul_eq_mul,mul_assoc,intervalIntegral.integral_const_mul] at h
  unfold tail
  rw [mul_assoc, h, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

theorem path_scale {L : ℝ} (hL : 0 < L) :
    path (L*d.t) (fun i => d.b i/L) L = objective d.t d.b := by
  rw [objective_eq, ← value_scale d hL, path]
  congr 1
  · rw [tail_scale d hL _ (fun _ => 1) 1 (by intro; ring), ← base_p d]
    ring
  · rw [tail_scale d hL _ (fun z => (d.t+z)^2) (L^2) (by intro; ring), ← base_j d]
    ring
  · rw [tail_scale d hL _ (fun z => (d.t+z)*z) (L^2) (by intro; ring), ← base_u d]
    ring
  · rw [tail_scale d hL _ (fun z => z^2) (L^2) (by intro; ring), ← base_l d]
    ring
  · ext i
    rw [tail_scale d hL _ (fun z => (1-d.b i*z)^2) 1 (by intro; field_simp), ← base_c d i]
    ring

theorem path_one : path d.t d.b 1 = objective d.t d.b := by
  simpa using path_scale d (L := 1) one_pos

end Fibers.BendVary.Gradient
