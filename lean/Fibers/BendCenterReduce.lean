-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

namespace Data
variable (d : Data n)

theorem A_eq (i : Fin n) : d.A i = 1 - 2 * d.b i * d.S + d.b i ^ 2 * d.T := by
  have e : (fun x => d.w i x ^ 2) = fun x =>
      ((1:ℝ) + (-(2*d.b i)) * d.z x) + d.b i ^ 2 * d.z x ^ 2 := by
    ext x
    unfold w
    ring
  have h1 : d.avg (fun _ => 1) = 1 := div_self d.p_pos.ne'
  rw [A, e, avg_add _ _ _ (by fun_prop) (by fun_prop),
      avg_add _ _ _ (by fun_prop) (by fun_prop), h1, avg_scale, avg_scale, S, T]
  ring

theorem R_eq_iff {η : Vec n} (h : ∀ i, |η i| ≤ d.b i) :
    d.R η = d.R d.b ↔ d.t = 0 ∨ ∀ i, |η i| = d.b i := by
  constructor
  · intro e
    by_cases ht : d.t = 0
    · exact Or.inl ht
    right
    intro i
    exact (h i).eq_or_lt.resolve_right (fun hi =>
      (d.R_lt η (lt_of_le_of_ne d.ht (Ne.symm ht)) h hi).ne e)
  · rintro (ht | he)
    · have hr : d.r = 0 := by simp [r_eq, delta, ht]
      simp [R, hr]
    have hB : d.B η = d.B d.b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← he i, sq_abs]
    rw [R, R, hB]

def dropWidth (D : Data (n+1)) (i : Fin (n+1)) : Data n :=
  ⟨D.t, fun j => D.b (i.succAbove j), D.ht, fun _ => D.hb _⟩

theorem R_omit (D : Data (n+1)) (i : Fin (n+1)) (hi : D.b i = 0) :
    D.R D.b = (D.dropWidth i).R (D.dropWidth i).b := by
  have hh : D.h₀ = (D.dropWidth i).h₀ := by
    ext z
    rw [h₀, Fin.prod_univ_succAbove _ i, hi, zero_mul, sub_zero, one_mul]
    rfl
  have hr : D.raw = (D.dropWidth i).raw := by unfold raw h; rw [hh]; rfl
  have hp : D.p = (D.dropWidth i).p := by rw [p, hr]; rfl
  have ha : D.avg = (D.dropWidth i).avg := by unfold avg; rw [hp,hr]
  have hA (j : Fin n) : D.A (i.succAbove j) = (D.dropWidth i).A j := by rw [A, ha]; rfl
  have hB : D.B D.b = (D.dropWidth i).B (D.dropWidth i).b := by
    rw [B, Fin.sum_univ_succAbove _ i, hi, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add]
    simp_rw [hA]
    rfl
  have hc : D.A i = 1 := by simp [A_eq, hi]
  rw [R, hB, Fin.prod_univ_succAbove _ i, hc, one_mul]
  simp_rw [hA]
  unfold r Q T U
  rw [ha, hp]
  rfl

end Data

end Fibers.BendCenter
