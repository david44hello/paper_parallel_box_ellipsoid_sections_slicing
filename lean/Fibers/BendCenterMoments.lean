-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

structure Data (n : ℕ) where
  t : ℝ
  b : Vec n
  ht : 0 ≤ t
  hb : ∀ i, b i ∈ Icc (0:ℝ) 1

namespace Data
variable (d : Data n)

def z (x : ℝ) := max (x-d.t) 0
def w (i : Fin n) (x : ℝ) := 1 - d.b i * d.z x
def h₀ (v : ℝ) := ∏ i, (1 - d.b i * v)
def h (x : ℝ) := d.h₀ (d.z x)
def raw (f : ℝ → ℝ) := ∫ x in (0:ℝ)..d.t+1, f x * d.h x
def p := d.raw (fun _ => 1)
def avg (f : ℝ → ℝ) := d.raw f / d.p
def Q := d.avg (fun x => x^2)
def S := d.avg d.z
def T := d.avg (fun x => d.z x ^ 2)
def U := d.avg (fun x => x * d.z x)
def r := d.T - d.U^2 / d.Q
def A (i : Fin n) := d.avg (fun x => d.w i x ^ 2)
def B (η : Vec n) := ∑ i, η i ^ 2 / d.A i
def R (η : Vec n) := 3 * d.Q / d.p^2 * (1 + 3 * d.r * d.B η) * ∏ i, d.A i

def P := ∫ v in (0:ℝ)..1, d.h₀ v
def S₀ := ∫ v in (0:ℝ)..1, v * d.h₀ v
def T₀ := ∫ v in (0:ℝ)..1, v^2 * d.h₀ v
def C (i : Fin n) := ∫ v in (0:ℝ)..1, (1 - d.b i * v)^2 * d.h₀ v
def J := d.t^3/3 + d.t^2 * d.P + 2*d.t*d.S₀ + d.T₀

theorem end_pos : 0 < d.t+1 := by linarith [d.ht]
@[fun_prop] theorem cont_z : Continuous d.z := by unfold z; fun_prop
@[fun_prop] theorem cont_w (i : Fin n) : Continuous (d.w i) := by unfold w; fun_prop
@[fun_prop] theorem cont_h₀ : Continuous d.h₀ := by unfold h₀; fun_prop
@[fun_prop] theorem cont_h : Continuous d.h := d.cont_h₀.comp d.cont_z

theorem w_nonneg (i : Fin n) {x : ℝ} (hx : x ≤ d.t+1) : 0 ≤ d.w i x := by
  unfold w
  apply sub_nonneg.mpr
  exact (mul_le_of_le_one_left (le_max_right _ _) (d.hb i).2).trans
    (max_le (by linarith) zero_le_one)

theorem h₀_nonneg {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ d.h₀ v :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((mul_le_of_le_one_left hv.1 (d.hb i).2).trans hv.2)

theorem h₀_half : 0 < d.h₀ (1/2) := by
  apply Finset.prod_pos
  intro i _
  linarith [(d.hb i).2]

theorem raw_split (f : ℝ → ℝ) (hf : Continuous f) :
    d.raw f = (∫ x in (0:ℝ)..d.t, f x) + ∫ v in (0:ℝ)..1, f (d.t+v) * d.h₀ v := by
  have hc : Continuous (fun x => f x * d.h x) := by fun_prop
  unfold raw
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d.t) (hc.intervalIntegrable _ _)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.ht]
    intro x hx
    simp [h, h₀, z, max_eq_right (sub_nonpos.mpr hx.2)]
  · have e := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1)
      (fun x => f x * d.h x) d.t
    rw [add_zero] at e
    rw [← e]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro v hv
    simp [h, z, max_eq_left hv.1]

theorem p_eq : d.p = d.t + d.P := by
  unfold p P
  rw [d.raw_split _ continuous_const]
  simp

theorem P_pos : 0 < d.P :=
  intervalIntegral.integral_pos zero_lt_one d.cont_h₀.continuousOn
    (fun _ hv => d.h₀_nonneg ⟨hv.1.le, hv.2⟩) ⟨1/2, by constructor <;> norm_num, d.h₀_half⟩

theorem p_pos : 0 < d.p := d.p_eq.symm ▸ add_pos_of_nonneg_of_pos d.ht d.P_pos

theorem p_avg (f : ℝ → ℝ) : d.p * d.avg f = d.raw f :=
  mul_div_cancel₀ _ d.p_pos.ne'

theorem p_Q : d.p * d.Q = d.J := by
  rw [Q, p_avg, raw_split _ _ (by fun_prop), integral_pow]
  have e (v : ℝ) : (d.t+v)^2 * d.h₀ v =
      d.t^2 * d.h₀ v + 2*d.t * (v * d.h₀ v) + v^2 * d.h₀ v := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold J P S₀ T₀
  push_cast
  ring

theorem p_A (i : Fin n) : d.p * d.A i = d.t + d.C i := by
  rw [A, p_avg, raw_split _ _ (by fun_prop)]
  congr 1
  · calc
      _ = ∫ _ in (0:ℝ)..d.t, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le d.ht]
        intro x hx
        simp [w, z, max_eq_right (sub_nonpos.mpr hx.2)]
      _ = _ := by simp
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro v hv
    simp [w, z, max_eq_left hv.1]

theorem raw_z (f : ℝ → ℝ) (hf : Continuous f) :
    d.raw (fun x => f x * d.z x) = ∫ v in (0:ℝ)..1, f (d.t+v) * v * d.h₀ v := by
  rw [raw_split _ (fun x => f x * d.z x) (by fun_prop)]
  have e : (∫ x in (0:ℝ)..d.t, f x * d.z x) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := d.t) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.ht]
    intro x hx
    simp [z, max_eq_right (sub_nonpos.mpr hx.2)]
  rw [e, zero_add]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro v hv
  simp [z, max_eq_left hv.1]

theorem p_T : d.p * d.T = d.T₀ := by
  unfold T T₀
  rw [p_avg]
  simp_rw [sq]
  rw [raw_z _ _ d.cont_z]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro v hv
  simp [z, max_eq_left hv.1]

theorem p_U : d.p * d.U = d.t*d.S₀ + d.T₀ := by
  rw [U, p_avg, raw_z _ (fun x => x) continuous_id]
  have e (v : ℝ) : (d.t+v)*v*d.h₀ v = d.t*(v*d.h₀ v) + v^2*d.h₀ v := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  rfl

theorem T₀_pos : 0 < d.T₀ := by
  apply intervalIntegral.integral_pos zero_lt_one (by apply Continuous.continuousOn; fun_prop)
  · intro v hv
    exact mul_nonneg (sq_nonneg _) (d.h₀_nonneg ⟨hv.1.le, hv.2⟩)
  · exact ⟨1/2, by constructor <;> norm_num, mul_pos (by norm_num) d.h₀_half⟩

theorem C_pos (i : Fin n) : 0 < d.C i := by
  apply intervalIntegral.integral_pos zero_lt_one (by apply Continuous.continuousOn; fun_prop)
  · intro v hv
    exact mul_nonneg (sq_nonneg _) (d.h₀_nonneg ⟨hv.1.le, hv.2⟩)
  · exact ⟨1/2, by constructor <;> norm_num,
      mul_pos (pow_pos (by linarith [(d.hb i).2]) _) d.h₀_half⟩

theorem A_pos (i : Fin n) : 0 < d.A i :=
  pos_of_mul_pos_right ((d.p_A i).symm ▸ add_pos_of_nonneg_of_pos d.ht (d.C_pos i) :
    0 < d.p * d.A i) d.p_pos.le

theorem Q_pos : 0 < d.Q := by
  have hs : 0 ≤ d.S₀ :=
    intervalIntegral.integral_nonneg zero_le_one fun v hv => mul_nonneg hv.1 (d.h₀_nonneg hv)
  have hj : 0 < d.J := by
    have := d.T₀_pos
    have := d.P_pos
    have := d.ht
    unfold J
    positivity
  rw [← d.p_Q] at hj
  exact pos_of_mul_pos_right hj d.p_pos.le

theorem var_nonneg : 0 ≤ d.P * d.T₀ - d.S₀^2 := by
  have h : 0 ≤ ∫ v in (0:ℝ)..1,
      d.P^2 * (v^2 * d.h₀ v) - (2*d.P*d.S₀) * (v*d.h₀ v) + d.S₀^2 * d.h₀ v := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro v hv
    convert mul_nonneg (sq_nonneg (d.P*v-d.S₀)) (d.h₀_nonneg hv) using 1
    ring
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
  change 0 ≤ d.P^2 * d.T₀ - 2*d.P*d.S₀*d.S₀ + d.S₀^2*d.P at h
  apply nonneg_of_mul_nonneg_right _ d.P_pos
  linarith only [h]

def delta := d.t^2 * ((d.P + d.t/3)*d.T₀ - d.S₀^2)

theorem r_eq : d.r = d.delta / (d.p^2 * d.Q) := by
  apply (eq_div_iff (mul_pos (pow_pos d.p_pos 2) d.Q_pos).ne').mpr
  calc
    _ = (d.p*d.Q)*(d.p*d.T) - (d.p*d.U)^2 := by
      unfold r
      have := d.Q_pos
      field_simp
    _ = d.delta := by rw [p_Q, p_T, p_U]; unfold J delta; ring

theorem r_pos (ht : 0 < d.t) : 0 < d.r := by
  rw [r_eq]
  apply div_pos _ (mul_pos (pow_pos d.p_pos _) d.Q_pos)
  apply mul_pos (pow_pos ht _)
  linarith only [d.var_nonneg, mul_pos ht d.T₀_pos]

theorem r_nonneg : 0 ≤ d.r := by
  rcases d.ht.eq_or_lt with ht | ht
  · simp [r_eq, delta, ← ht]
  · exact (d.r_pos ht).le

end Data

end Fibers.BendCenter
