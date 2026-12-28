-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Reverse

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped Matrix
namespace Fibers.Profile
open Clock
variable {d : ℕ} {p : Profile d} {b : ℝ}

private theorem taper_integral (hb : 0 < b) (k : ℕ) :
    (∫ x in Ico (0:ℝ) b, (1-x/b)^k) = b / ((k:ℝ)+1) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le]
  have he : ∀ x : ℝ, 1-x/b = (b-x)/b := by intro x; field_simp
  simp_rw [he,div_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x => x^k),
    integral_pow, sub_self, sub_zero, zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
  field_simp

private theorem taper_second (hb : 0 < b) :
    (∫ x in Ico (0:ℝ) b, (1-x/b) * x^2) = b^3/12 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le]
  have he : ∀ x : ℝ, (1-x/b)*x^2 = x^2 - x^3/b := by intro x; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div,
    integral_pow, integral_pow]
  norm_num
  field_simp
  ring

private theorem taper_law (reg : p.Regular) (hL : p.L = .finite b)
    (hh : ∀ x ∈ p.L.axis, p.h x = p.h 0 * (1-x/b)) :
    p.mass 0 = p.h 0 * b / 2 ∧ p.avg 0 (fun t => t^2) = b^2 / 6 ∧
      p.avg 0 (fun t => (1-t/b)^2) = 1/2 := by
  have hb : 0 < b := (show (0:ℝ) ∈ Ico 0 b by
    simpa [Length.valid,hL,Length.axis,Length.tail] using reg.interval).2
  have h0 := reg.hpos 0 reg.interval
  have hl : p.L.axis = Ico 0 b := by rw [hL]; rfl
  have hp : p.mass 0 = p.h 0 * b/2 := by
    change (∫ x in p.L.axis, p.h x) = _
    rw [setIntegral_congr_fun (measurableSet_axis _) (show EqOn p.h
      (fun x => p.h 0 * (1-x/b)) p.L.axis from fun x hx => hh x hx),
      hl, integral_const_mul]
    have he := taper_integral hb 1
    norm_num at he
    rw [he]
    ring
  refine ⟨hp,?_,?_⟩
  · have he : EqOn (fun x => p.h x * x^2) (fun x => p.h 0 * ((1-x/b)*x^2)) p.L.axis := by
      intro x hx
      dsimp only
      rw [hh x hx, mul_assoc]
    change (∫ t in p.L.axis, p.h t * t^2) / p.mass 0 = _
    rw [setIntegral_congr_fun (measurableSet_axis _) he, hl, integral_const_mul,
      taper_second hb, hp]
    field_simp
    ring
  · have he : EqOn (fun x => p.h x * (1-x/b)^2) (fun x => p.h 0 * (1-x/b)^3) p.L.axis := by
      intro x hx
      dsimp only
      rw [hh x hx]
      ring
    change (∫ t in p.L.axis, p.h t * (1-t/b)^2) / p.mass 0 = _
    rw [setIntegral_congr_fun (measurableSet_axis _) he, hl, integral_const_mul,
      taper_integral hb 3, hp]
    norm_num
    field_simp
    ring

theorem taper_value (reg : p.Regular) (hL : p.L = .finite b)
    (hv : ∀ x ∈ p.L.axis, p.V x = p.V 0)
    (hD : ∀ x ∈ p.L.axis, p.D x = 0)
    (C : Mat d) (i : Fin d) (hC : C.det ≠ 0)
    (hc : ∀ x ∈ p.L.axis, Cᵀ * p.M x * C =
      Matrix.diagonal (fun j => if j = i then (1-x/b)^2 else 1)) :
    p.lhs = p.rhs := by
  have hb : 0 < b := (show (0:ℝ) ∈ Ico 0 b by
    simpa [Length.valid,hL,Length.axis,Length.tail] using reg.interval).2
  have h0 := det_of_D_zero reg reg.interval (hD 0 reg.interval)
  have hdet (x) (hx : x ∈ p.L.axis) : C.det * (p.M x).det * C.det = (1-x/b)^2 := by
    have he := congrArg Matrix.det (hc x hx)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at he
    exact he.trans (Fintype.prod_ite_eq' i (fun _ : Fin d => (1-x/b)^2))
  have hdet0 := hdet 0 reg.interval
  simp only [zero_div, sub_zero, one_pow] at hdet0
  have hh (x) (hx : x ∈ p.L.axis) : p.h x = p.h 0 * (1-x/b) := by
    have hxb : x < b := (show x ∈ Ico 0 b by simpa [hL,Length.axis,Length.tail] using hx).2
    have hpos := sub_pos.mpr ((div_lt_one hb).mpr hxb)
    apply (sq_eq_sq₀ (reg.hpos _ hx).le (mul_pos (reg.hpos 0 reg.interval) hpos).le).mp
    apply mul_right_cancel₀ (Real.exp_pos (2*p.V 0)).ne'
    have he := det_of_D_zero reg hx (hD x hx)
    rw [hv x hx] at he
    rw [he, mul_pow, mul_right_comm, h0]
    apply mul_left_cancel₀ hC
    apply mul_right_cancel₀ hC
    rw [hdet x hx]
    linear_combination -((1-x/b)^2) * hdet0
  obtain ⟨hp,hq,hw⟩ := taper_law reg hL hh
  have hA : Cᵀ * p.A 0 * C = Matrix.diagonal (fun j => if j = i then (1:ℝ)/2 else 1) := by
    ext j k
    rw [avg_congruence reg]
    by_cases hj : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq]
      by_cases hi : j = i
      · rw [ite_eq_left hi, ← hw]
        apply avg_eqOn
        intro x hx
        simp only [hc x hx, Matrix.diagonal_apply_eq, hi, ↓reduceIte]
      · rw [ite_eq_right hi, ← avg_const reg 1]
        apply avg_eqOn
        intro x hx
        simp only [hc x hx, Matrix.diagonal_apply_eq, ite_eq_right hi]
    · rw [Matrix.diagonal_apply_ne _ hj]
      refine Eq.trans ?_ (avg_const reg 0)
      apply avg_eqOn
      intro x hx
      simp only [hc x hx, Matrix.diagonal_apply_ne _ hj]
  have hA' : (p.A 0).det = (p.M 0).det / 2 := by
    have he := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fintype.prod_ite_eq' i (fun _ : Fin d => (1:ℝ)/2)] at he
    apply mul_left_cancel₀ hC
    apply mul_right_cancel₀ hC
    linarith only [he,hdet0]
  have hV : p.avg 0 p.V = p.V 0 :=
    (avg_eqOn (p := p) (g := fun _ => p.V 0) (fun t ht => hv t ht)).trans (avg_const reg _)
  rw [lhs, rhs, hq, hV, hp, hA', ← h0]
  ring

theorem value_of_rigid (reg : p.Regular) (hr : p.Rigid) : p.lhs = p.rhs := by
  obtain ⟨b,hL,hv,hd,hM⟩ := hr
  rcases hM with hc | ⟨C,i,hC,hc⟩
  · exact flat_value reg hL hv hd hc
  · exact taper_value reg hL hv hd C i hC hc
end Fibers.Profile
