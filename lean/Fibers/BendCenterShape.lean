-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterMoments

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

namespace Data
variable (d : Data n) {m : ℝ → Vec n}

def K (m : ℝ → Vec n) := commonBend d.t d.b m
def Odd (m : ℝ → Vec n) := ∀ x ∈ Icc (-(d.t+1)) (d.t+1), m (-x) = -m x
def Form (m : ℝ → Vec n) (a η : Vec n) :=
  ∀ x ∈ Icc 0 (d.t+1), ∀ i, m x i = a i*x + η i*d.z x

theorem memK {v : Vec (n+1)} :
    v ∈ d.K m ↔ |v 0| ≤ d.t+1 ∧ ∀ i, |v i.succ - m (v 0) i| ≤ d.w i |v 0| := Iff.rfl

theorem mem_cons {x : ℝ} {y : Vec n} :
    Fin.cons x y ∈ d.K m ↔ |x| ≤ d.t+1 ∧ ∀ i, |y i - m x i| ≤ d.w i |x| := by
  simp [memK]

theorem blend (hc : Convex ℝ (d.K m)) {x y : ℝ} (hx : x ∈ Icc 0 (d.t+1))
    (hy : y ∈ Icc 0 (d.t+1)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (i : Fin n) :
    |m (u*x+v*y) i - (u*m x i+v*m y i)| ≤
      d.w i (u*x+v*y) - (u*d.w i x + v*d.w i y) := by
  have h (q : ℝ) (hq : |q| = 1) (z : ℝ) (hz : z ∈ Icc 0 (d.t+1)) :
      Fin.cons z (fun j => m z j + q * d.w j z) ∈ d.K m := by
    rw [mem_cons, abs_of_nonneg hz.1]
    exact ⟨hz.2, fun j => by rw [add_sub_cancel_left, abs_mul, hq, one_mul,
      abs_of_nonneg (d.w_nonneg j hz.2)]⟩
  have aux (q : ℝ) (hq : |q| = 1) :=
    (d.memK.mp (hc (h q hq x hx) (h q hq y hy) hu hv hs)).2 i
  have hp := aux 1 (by simp)
  have hm := aux (-1) (by simp)
  have hz := add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
    abs_of_nonneg hz, abs_le] at hp hm
  rw [abs_le]
  constructor <;> linarith

theorem form_exists (hc : Convex ℝ (d.K m)) (ho : d.Odd m) :
    ∃ a η : Vec n, d.Form m a η ∧ ∀ i, |η i| ≤ d.b i := by
  have ht := d.ht
  have h1 := d.end_pos
  have hzero (i : Fin n) : m 0 i = 0 := by
    have h := congrFun (ho 0 ⟨by linarith, h1.le⟩) i
    simp only [neg_zero, Pi.neg_apply] at h
    linarith
  let a : Vec n := fun i => if d.t = 0 then m (d.t+1) i else m d.t i / d.t
  let η : Vec n := fun i => m (d.t+1) i - (d.t+1)*a i
  have ha (i) : m d.t i = a i*d.t := by
    unfold a
    split
    · next h => rw [h, hzero, mul_zero]
    · next h => rw [div_mul_cancel₀ _ h]
  have z0 : d.z 0 = 0 := max_eq_right (by linarith)
  have zt : d.z d.t = 0 := by simp [z]
  have ze : d.z (d.t+1) = 1 := by simp [z]
  have h0 : (0:ℝ) ∈ Icc 0 (d.t+1) := ⟨le_rfl,h1.le⟩
  have hT : d.t ∈ Icc 0 (d.t+1) := ⟨ht,by linarith⟩
  have hE : d.t+1 ∈ Icc 0 (d.t+1) := ⟨h1.le, le_rfl⟩
  refine ⟨a, η, ?_, ?_⟩
  · intro x hx i
    rcases le_total x d.t with hx' | hx'
    · have hz : d.z x = 0 := max_eq_right (sub_nonpos.mpr hx')
      rw [hz, mul_zero, add_zero]
      by_cases h : d.t = 0
      · rw [show x = 0 by linarith [hx.1], hzero, mul_zero]
      let v := x / d.t
      have hv : 0 ≤ v := div_nonneg hx.1 ht
      have he : v*d.t = x := div_mul_cancel₀ x h
      have hv' : v ≤ 1 := (div_le_one (ht.lt_of_ne (Ne.symm h))).mpr hx'
      have hh := d.blend hc h0 hT (sub_nonneg.mpr hv') hv (sub_add_cancel _ _) i
      rw [mul_zero, zero_add, he, hzero, ha, w, w, w, hz, z0, zt] at hh
      rw [abs_le] at hh
      have e : m x i = v * (a i * d.t) := by linarith
      rw [e, mul_left_comm, he]
    · let v := x-d.t
      have hv : 0 ≤ v := sub_nonneg.mpr hx'
      have hv' : v ≤ 1 := by unfold v; linarith [hx.2]
      have he : (1-v)*d.t+v*(d.t+1) = x := by unfold v; ring
      have hh := d.blend hc hT hE (sub_nonneg.mpr hv') hv (sub_add_cancel _ _) i
      rw [he, ha, w, w, w, zt, ze, show d.z x = v from max_eq_left hv, abs_le] at hh
      rw [show d.z x = v from max_eq_left hv]
      unfold η v
      unfold v at hh
      linarith
  · intro i
    by_cases h : d.t = 0
    · simp [η, a, h, (d.hb i).1]
    let v := d.t / (d.t+1)
    have hv : 0 < v := div_pos (ht.lt_of_ne (Ne.symm h)) h1
    have hv' : v ≤ 1 := (div_le_one h1).mpr (by linarith)
    have he : v*(d.t+1) = d.t := div_mul_cancel₀ _ h1.ne'
    have hh := d.blend hc h0 hE (sub_nonneg.mpr hv') hv.le (sub_add_cancel _ _) i
    rw [mul_zero, zero_add, he, hzero, ha, w, w, w, zt, z0, ze, abs_le] at hh
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [← abs_of_pos hv, ← abs_mul, abs_of_pos hv, abs_le]
    unfold η
    have e := congrArg (fun z => z*a i) he
    change v*(d.t+1)*a i = d.t*a i at e
    constructor <;> linarith

end Data

end Fibers.BendCenter
