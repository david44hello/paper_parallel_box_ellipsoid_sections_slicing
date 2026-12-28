-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.ClockAverage

@[expose] public section
noncomputable section

open Real Set MeasureTheory
open scoped Matrix
namespace Fibers.Profile
open Clock
variable {d : ℕ} {p : Profile d} {b : ℝ}

theorem avg_eqOn {f g : ℝ → ℝ} (h : EqOn f g p.L.axis) : p.avg 0 f = p.avg 0 g := by
  unfold avg
  congr 1
  exact setIntegral_congr_fun (measurableSet_axis p.L) fun x hx => congrArg _ (h hx)

theorem avg_const (reg : p.Regular) (c : ℝ) : p.avg 0 (fun _ => c) = c := by
  rw [avg, integral_mul_const]
  exact mul_div_cancel_left₀ c (mass_pos reg reg.interval).ne'

theorem avg_congruence (reg : p.Regular) (C : Mat d) (i j : Fin d) :
    (Cᵀ * p.A 0 * C) i j = p.avg 0 (fun x => (Cᵀ * p.M x * C) i j) := by
  let u := fun k l (x : ℝ) => C l i * (p.h x * p.M x l k) * C k j
  have hi (k l) : IntegrableOn (u k l) p.L.axis :=
    ((integrableOn_h_mul_entry reg l k).const_mul _).mul_const _
  have hsum (k) : IntegrableOn (fun x => ∑ l, u k l x) p.L.axis :=
    integrable_finsetSum _ fun l _ => hi k l
  have he (x : ℝ) : p.h x * (Cᵀ * p.M x * C) i j = ∑ k, ∑ l, u k l x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold u
    ring
  unfold avg
  simp_rw [he]
  change _ = (∫ x in p.L.axis, ∑ k, ∑ l, u k l x) / p.mass 0
  rw [integral_finsetSum _ fun k _ => hsum k, Finset.sum_div, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l, Finset.sum_div, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [A, Matrix.of_apply, Matrix.transpose_apply, u, avg,
    integral_mul_const, integral_const_mul, Length.axis]
  ring

theorem det_of_D_zero (reg : p.Regular) {x : ℝ} (hx : x ∈ p.L.axis) (hD : p.D x = 0) :
    p.h x ^ 2 * Real.exp (2*p.V x) = (p.M x).det := by
  have he := congrArg Real.exp (sub_eq_zero.mp hD)
  rw [Real.exp_add, show 2 * Real.log (p.h x) = Real.log (p.h x) + Real.log (p.h x) by ring,
    Real.exp_add, Real.exp_log (reg.hpos x hx), Real.exp_log (reg.matrix x hx).det_pos] at he
  simpa only [sq] using he

theorem flat_value (reg : p.Regular) (hL : p.L = .finite b)
    (hv : ∀ x ∈ p.L.axis, p.V x = p.V 0)
    (hD : ∀ x ∈ p.L.axis, p.D x = 0)
    (hc : ∀ x ∈ p.L.axis, p.M x = p.M 0) : p.lhs = p.rhs := by
  have hb := reg.interval
  rw [Length.valid, hL] at hb
  have hb' : 0 < b := hb.2
  have h0 := det_of_D_zero reg reg.interval (hD 0 reg.interval)
  have hh : EqOn p.h (fun _ => p.h 0) p.L.axis := by
    intro x hx
    have ht := det_of_D_zero reg hx (hD x hx)
    rw [hv x hx, hc x hx, ← h0] at ht
    exact (sq_eq_sq₀ (reg.hpos x hx).le (reg.hpos 0 reg.interval).le).mp
      (mul_right_cancel₀ (Real.exp_pos _).ne' ht)
  have hA : p.A 0 = p.M 0 := by
    ext i j
    exact (avg_eqOn (p := p) (f := fun t => p.M t i j)
      (g := fun _ => p.M 0 i j) (fun t ht => congrArg (fun B : Mat d => B i j) (hc t ht))).trans (avg_const reg _)
  have hV : p.avg 0 p.V = p.V 0 :=
    (avg_eqOn (p := p) (g := fun _ => p.V 0) (fun t ht => hv t ht)).trans (avg_const reg _)
  have hp : p.mass 0 = b * p.h 0 := by
    change (∫ t in p.L.axis, p.h t) = _
    rw [setIntegral_congr_fun (measurableSet_axis p.L) hh, hL]
    simp [Length.axis, Length.tail, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal hb'.le]
  have hq : p.avg 0 (fun t => t^2) = b^2/3 := by
    rw [avg,hp]
    have hE : EqOn (fun t => p.h t * t^2) (fun t => p.h 0 * t^2) (p.L.tail 0) :=
      fun t ht => congrArg (fun x => x * t^2) (hh ht)
    change (∫ t in p.L.axis, p.h t * t^2) / _ = _
    rw [setIntegral_congr_fun (measurableSet_axis p.L) hE, hL]
    change (∫ t in Ico 0 b, p.h 0 * t^2) / _ = _
    rw [integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb'.le,
      integral_pow]
    norm_num
    field_simp [(reg.hpos 0 reg.interval).ne',hb'.ne']
  rw [lhs, rhs, hV, hA, ← h0, hp, hq]
  ring

end Fibers.Profile
