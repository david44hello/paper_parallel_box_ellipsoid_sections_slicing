-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterMoments
public import Fibers.BendCert

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

namespace Data
variable (d : Data n)

def prodC := ∏ i, (d.t + d.C i)
def sumC := ∑ i, d.b i ^ 2 * ∏ j ∈ Finset.univ.erase i, (d.t + d.C j)
theorem prodC_eq : d.prodC = d.p^n * ∏ i, d.A i := by
  unfold prodC
  simp_rw [← d.p_A, Finset.prod_mul_distrib]
  simp

theorem sumC_eq : d.sumC * d.p = d.B d.b * d.prodC := by
  unfold sumC B prodC
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← d.p_A i]
  have := d.A_pos i
  field_simp

/-- Equation (bendexplicit). -/
theorem bendexplicit :
    (d.t+d.P)^(n+3) * d.R d.b = 3*d.J*d.prodC + 9*d.delta*d.sumC := by
  calc
    _ = 3 * (d.p*d.Q) * d.prodC +
        9 * d.delta * (d.B d.b * d.prodC / d.p) := by
      rw [← d.p_eq, prodC_eq, R, r_eq, pow_add]
      have := d.p_pos
      have := d.Q_pos
      field_simp
      ring
    _ = _ := by rw [p_Q, ← sumC_eq, mul_div_cancel_right₀ _ d.p_pos.ne']

open BendCert in
theorem last_case (hn : 2 ≤ n) (i : Fin n) (hi : d.b i ∈ Ioo (0:ℝ) 1)
    (hh : ∀ j, j ≠ i → d.b j = 1) : d.R d.b < 1 := by
  let s := Finset.univ.erase i
  have sc : s.card = n-1 := by simp [s]
  have hd (v : ℝ) : d.h₀ v = density n (d.b i) v := by
    rw [h₀, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), density]
    congr 1
    calc
      _ = ∏ _ ∈ s, (1-v) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [hh j (Finset.mem_erase.mp hj).1, one_mul]
      _ = _ := by rw [Finset.prod_const, sc]
  have hP : d.P = mass n (d.b i) := by simp [P, mass, hd]
  have hS : d.S₀ = momentOne n (d.b i) := by simp [S₀, momentOne, hd]
  have hT : d.T₀ = momentTwo n (d.b i) := by simp [T₀, momentTwo, hd]
  have hC (j : Fin n) : d.C j = widthMoment n (d.b i) (d.b j) := by
    simp [C, widthMoment, hd]
  let A := d.t + widthMoment n (d.b i) 1
  let D := d.t + d.C i
  have ep (r : Finset (Fin n)) (hr : r ⊆ s) :
      (∏ j ∈ r, (d.t + d.C j)) = A^r.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro j hj
    rw [hC j, hh j (Finset.mem_erase.mp (hr hj)).1]
  have pp : d.prodC = A^(n-1)*D := by
    rw [prodC, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ep s (by rfl), sc]
  have ss : d.sumC = ((n:ℝ)-1)*A^(n-2)*D + d.b i ^ 2 * A^(n-1) := by
    rw [sumC, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ep s (by rfl), sc]
    congr 1
    calc
      _ = ∑ _ ∈ s, A^(n-2)*D := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        rw [hh j hji, one_pow, one_mul, ← Finset.prod_erase_mul _ _
          (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩ :
            i ∈ (Finset.univ : Finset (Fin n)).erase j), Finset.erase_right_comm,
          ep (s.erase j) (Finset.erase_subset ..), Finset.card_erase_of_mem hj, sc]
        rfl
      _ = _ := by
        rw [Finset.sum_const, sc, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
  apply (mul_lt_mul_iff_right₀ (pow_pos (d.p_eq ▸ d.p_pos : 0 < d.t+d.P) (n+3))).mp
  rw [mul_one, bendexplicit, pp, ss]
  unfold D A J delta
  rw [hC, hP, hS, hT]
  simpa only [explicitNumerator, mul_assoc] using explicitNumerator_lt hn hi.1 hi.2 d.ht

end Data

end Fibers.BendCenter
