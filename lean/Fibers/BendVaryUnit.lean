-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterExplicit
public import Fibers.BendUnit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

private theorem power_integral (m : ℕ) :
    (∫ z in (0:ℝ)..1, (1-z)^m) = 1 / ((m:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^m), integral_pow]
  simp

theorem unit_moments (d : Data n) (hb : ∀ i, d.b i = 1) :
    d.P = BendUnit.P n ∧ d.S₀ = d.P / (n+2:ℝ) ∧
    d.T₀ = 2*d.P / ((n+2:ℝ)*(n+3:ℝ)) ∧
    ∀ i, d.C i = 1 / (n+3:ℝ) := by
  have hh (z) : d.h₀ z = (1-z)^n := by simp [Data.h₀, hb]
  have hp : d.P = 1 / (n+1:ℝ) := by simp only [Data.P, hh, power_integral]
  have hc (i) : d.C i = 1 / (n+3:ℝ) := by
    have e (z : ℝ) : (1-d.b i*z)^2 * d.h₀ z = (1-z)^(n+2) := by
      rw [hb, one_mul, hh, pow_add, mul_comm]
    simp only [Data.C, e, power_integral]
    push_cast
    ring
  have hs : d.S₀ = d.P / (n+2:ℝ) := by
    have e (z : ℝ) : z*d.h₀ z = (1-z)^n - (1-z)^(n+1) := by
      rw [hh, pow_succ]; ring
    simp only [Data.S₀, e, hp]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), power_integral, power_integral]
    push_cast
    field_simp
    ring
  refine ⟨hp, hs, ?_, hc⟩
  have e (z : ℝ) : z^2*d.h₀ z = z*d.h₀ z - ((1-z)^(n+1) - (1-z)^(n+2)) := by
    rw [hh, pow_succ _ (n+1), pow_succ]; ring
  simp only [Data.T₀, e]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), power_integral, power_integral]
  change d.S₀ - _ = _
  rw [hs, hp]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem H_identity (n : ℕ) (v : ℝ) :
    BendUnit.H n v =
      3 * ((1-v)^3/3 + (1-v)^2*v + 2*(1-v)*(v^2*(n+1:ℝ)/(n+2:ℝ)) +
          2*v^3*(n+1:ℝ)^2/((n+2:ℝ)*(n+3:ℝ))) * (1-BendUnit.d n*v) +
      9 * (1-v)^2 * ((v+(1-v)/3)*(2*v/((n+2:ℝ)*(n+3:ℝ))) -
          (v/(n+2:ℝ))^2) * n := by
  unfold BendUnit.H BendUnit.B₀ BendUnit.d
  field_simp
  ring

/-- Equation (bendexplicit) agrees with the scalar function of the unit-slope proof. -/
theorem unit_R_eq (d : Data n) (hn : 1 ≤ n) (hb : ∀ i, d.b i = 1) :
    d.R d.b = BendUnit.R n (BendUnit.vOfT n d.t) := by
  obtain ⟨hp, hs, ht, hc⟩ := unit_moments d hb
  let v := BendUnit.vOfT n d.t
  let a := 1 - BendUnit.d n * v
  have hv : d.p*v = d.P := by
    unfold v BendUnit.vOfT
    rw [← hp, ← d.p_eq, mul_div_cancel₀ _ d.p_pos.ne']
  have hx : d.t = d.p*(1-v) := by rw [mul_sub, mul_one, hv, d.p_eq]; ring
  have ha (i) : d.t + d.C i = d.p*a := by
    unfold a
    rw [mul_sub, mul_one, mul_left_comm d.p, hv, d.p_eq, hc, hp]
    unfold BendUnit.d BendUnit.P
    field_simp
    ring
  have hprod : d.prodC = (d.p*a)^(n-1)*(d.p*a) := by
    simp only [Data.prodC, ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_succ, Nat.sub_add_cancel hn]
  have hsum : d.sumC = n * (d.p*a)^(n-1) := by
    simp [Data.sumC, hb, ha]
  have hj : d.J = d.p^3 * ((1-v)^3/3 + (1-v)^2*v + 2*(1-v)*(v^2*(n+1:ℝ)/(n+2:ℝ)) +
      2*v^3*(n+1:ℝ)^2/((n+2:ℝ)*(n+3:ℝ))) := by
    have he : d.p*v*(n+1:ℝ) = 1 := by rw [hv, hp, BendUnit.P]; field_simp
    have hs' : d.S₀ = (d.p*v)^2*(n+1:ℝ)/(n+2:ℝ) := by
      rw [hs, ← hv, sq, mul_assoc, he, mul_one]
    have ht' : d.T₀ = 2*(d.p*v)^3*(n+1:ℝ)^2/((n+2:ℝ)*(n+3:ℝ)) := by
      rw [ht, ← hv, show 2*(d.p*v)^3*(n+1:ℝ)^2 = 2*(d.p*v)*(d.p*v*(n+1:ℝ))^2 by ring,
        he, one_pow, mul_one]
    rw [Data.J, hx, hs', ht', ← hv]
    ring
  have hδ : d.delta = d.p^4 * ((1-v)^2 * ((v+(1-v)/3)*(2*v/((n+2:ℝ)*(n+3:ℝ))) -
      (v/(n+2:ℝ))^2)) := by
    rw [Data.delta, hx, hs, ht, ← hv]
    ring
  apply mul_left_cancel₀ (pow_ne_zero (n+3) d.p_pos.ne')
  have h := d.bendexplicit
  rw [← d.p_eq] at h
  rw [h, hprod, hsum, hj, hδ, BendUnit.R, H_identity, mul_pow]
  have he : d.p^(n+3) = d.p^(n-1)*d.p^4 := by rw [← pow_add, show n-1+4 = n+3 by omega]
  rw [he]
  change _ = _ * (a^(n-1) * (_ * a + _))
  ring

theorem unit_R_lt (d : Data n) (hn : 2 ≤ n) (hb : ∀ i, d.b i = 1) : d.R d.b < 1 := by
  rw [unit_R_eq d (by omega) hb]
  exact BendUnit.unit_slope hn d.ht

end Fibers.BendVary
