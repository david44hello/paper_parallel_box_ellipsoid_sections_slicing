-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterIntegral
public import Fibers.BendCenterMatrix

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

open LogConcaveEntropy278

theorem mean_zero {K : Set (Vec n)} (hs : Symmetric K) : Affine.mean (uniform K) = 0 := by
  ext i
  have h (v : Vec n) : uniform K (-v) = uniform K v := by
    simp [uniform, Set.indicator, ← hs v]
  have he := integral_neg_eq_self (fun v : Vec n => v i * uniform K v) volume
  simp only [Pi.neg_apply, h, neg_mul, integral_neg] at he
  change (∫ v : Vec n, v i * uniform K v) = 0
  linarith

def splitFin : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (_|i) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

namespace Data
variable (d : Data n) {m : ℝ → Vec n}

theorem cov_eq_avg (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    (i j : Fin (n+1)) (F : ℝ → ℝ)
    (hf : ∀ x ∈ Icc 0 (d.t+1), boxInt (m x) (fun k => d.w k x)
      (fun y => (Fin.cons x y : Vec (n+1)) i * (Fin.cons x y : Vec (n+1)) j) = boxVol (fun k => d.w k x) * F x) :
    Affine.cov (uniform (d.K m)) i j = d.avg F := by
  have h := d.slicing hk hs (fun v => v i * v j) (by fun_prop) (by simp) F hf
  have e (v : Vec (n+1)) : v i * v j * uniform (d.K m) v =
      (d.K m).indicator (fun v => v i * v j) v * (volume.real (d.K m))⁻¹ := by
    by_cases hv : v ∈ d.K m <;> simp [uniform,hv]
  simp only [Affine.cov, Matrix.of_apply, mean_zero hs, sub_zero, e, integral_mul_const,
    h, d.volume_eq hk hs, avg]
  have := d.p_pos
  field_simp

theorem avg_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    d.avg (fun x => f x + g x) = d.avg f + d.avg g := by
  unfold avg raw
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), add_div]

theorem avg_scale (c : ℝ) (f : ℝ → ℝ) :
    d.avg (fun x => c * f x) = c * d.avg f := by
  unfold avg raw
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem cov_base (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m)) :
    Affine.cov (uniform (d.K m)) 0 0 = d.Q := by
  apply d.cov_eq_avg hk hs _ _ (fun x => x^2)
  intro x hx
  simp only [Fin.cons_zero, sq]
  have h := box_one (m x) (fun i => d.w i x) (fun i => d.w_nonneg i hx.2)
  rw [← h]
  unfold boxInt
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ box (m x) (fun i => d.w i x) <;> simp [hy]

variable {a η : Vec n}

theorem cov_cross (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    (hf : d.Form m a η) (i : Fin n) :
    Affine.cov (uniform (d.K m)) 0 i.succ = d.cross a η i := by
  have e : d.avg (fun x => a i * x^2 + η i * (x * d.z x)) = d.cross a η i := by
    rw [avg_add _ _ _ (by fun_prop) (by fun_prop), avg_scale, avg_scale]
    rfl
  rw [← e]
  apply d.cov_eq_avg hk hs
  intro x hx
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h := box_linear (m x) (fun j => d.w j x) (fun j => d.w_nonneg j hx.2) i
  calc
    _ = x * boxInt (m x) (fun j => d.w j x) (fun y => y i) := by
      unfold boxInt
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ box (m x) (fun j => d.w j x) <;> simp [hy]
    _ = _ := by rw [h,hf x hx]; ring

theorem cov_lower (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    (hf : d.Form m a η) (i j : Fin n) :
    Affine.cov (uniform (d.K m)) i.succ j.succ = d.second a η i j := by
  let g := fun x : ℝ => (a i*a j)*x^2 + (a i*η j+a j*η i)*(x*d.z x) +
      (η i*η j)*(d.z x)^2 + ((if i=j then (1:ℝ)/3 else 0) * (d.w i x)^2)
  have e : d.avg g = d.second a η i j := by
    unfold g
    rw [avg_add _ _ _ (by fun_prop) (by fun_prop),
      avg_add _ _ _ (by fun_prop) (by fun_prop), avg_add _ _ _ (by fun_prop) (by fun_prop),
      avg_scale, avg_scale, avg_scale, avg_scale]
    unfold second Q U T A
    split <;> ring
  rw [← e]
  apply d.cov_eq_avg hk hs
  intro x hx
  simp only [Fin.cons_succ]
  rw [box_quadratic _ _ (fun k => d.w_nonneg k hx.2), hf x hx, hf x hx]
  unfold g
  split <;> ring

theorem covariance (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    (hf : d.Form m a η) :
    (Affine.cov (uniform (d.K m))).submatrix splitFin splitFin = d.blocks a η := by
  ext i j
  rcases i with _ | i <;> rcases j with _ | j
  · exact d.cov_base hk hs
  · exact d.cov_cross hk hs hf j
  · change Affine.cov _ i.succ 0 = d.cross a η i
    rw [← d.cov_cross hk hs hf i]
    simp only [Affine.cov, Matrix.of_apply]
    congr 1
    ext v
    rw [mul_comm ((v - _) i.succ)]
  · exact d.cov_lower hk hs hf i j

end Data

end Fibers.BendCenter
