-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
@[expose] public section

namespace Fibers.BendCert
open Finset

def half : ℕ := 2^255
def radix : ℕ := 2^256

/-- Inspect 2^k digits in a balanced recursion. A negative entry alone would
cost more than the total possible number of nonzero entries in either check. -/
def score : ℕ → ℕ → ℕ
  | 0, z => if z < half then 20000 else if half < z then 1 else 0
  | k+1, z =>
    score k (z % radix^(2^k)) + score k (z / radix^(2^k))

/-- Add half the radix to every slot, including those with zero coefficient. -/
def bias (k : ℕ) := half * ((radix^(2^k) - 1) / (radix - 1))

/-- Charges 20000 for a negative coefficient, 1 for a positive one and 0 for zero. -/
def charge (c : ℤ) : ℕ := if c < 0 then 20000 else if 0 < c then 1 else 0

def digits (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * radix^i

theorem radix_eq : radix = 2 * half := by decide
theorem two_le_radix : 2 ≤ radix := by decide
theorem half_pos : 0 < half := by decide
theorem radix_pos : 0 < radix := by have := two_le_radix; omega

theorem digits_lt (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < radix) :
    digits n f < radix^n := by
  unfold digits
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < radix^n + f n * radix^n := Nat.add_lt_add_right ih _
      _ = radix^n * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hf n)

theorem digits_add (n m : ℕ) (f : ℕ → ℕ) :
    digits (n + m) f = digits n f + radix^n * digits m (fun i => f (n+i)) := by
  unfold digits
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem digits_mod (n m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < radix) :
    digits (n + m) f % radix^n = digits n f := by
  rw [digits_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digits_lt _ _ hf)]

theorem digits_div (n m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < radix) :
    digits (n + m) f / radix^n = digits m (fun i => f (n+i)) := by
  rw [digits_add, Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
    Nat.div_eq_of_lt (digits_lt _ _ hf), zero_add]

theorem digits_get {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) (hf : ∀ j, f j < radix) :
    digits n f / radix^i % radix = f i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (1 + m) := ⟨n - (i+1), by omega⟩
  rw [digits_div _ _ _ hf]
  have h := digits_mod 1 m (fun j => f (i+j)) (fun _ => hf _)
  simpa [digits] using h

theorem score_digits (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < radix) :
    score k (digits (2^k) f) = ∑ i ∈ range (2^k), score 0 (f i) := by
  induction k generalizing f with
  | zero => simp [digits]
  | succ k ih =>
    rw [pow_succ, mul_two, score, sum_range_add, digits_mod _ _ _ hf, digits_div _ _ _ hf,
      ih f hf, ih _ (fun _ => hf _)]

def shift (c : ℤ) := (c + (half : ℤ)).toNat

theorem shift_lt {c : ℤ} (h : |c| < (half : ℤ)) : shift c < radix := by
  have := abs_lt.mp h
  unfold shift
  rw [radix_eq]
  omega

theorem score_shift (c : ℤ) : score 0 (shift c) = charge c := by
  have := half_pos
  unfold shift charge
  rw [score]
  split_ifs <;> omega

theorem packed_eq_digits (k : ℕ) (f : ℕ → ℤ) (hf : ∀ i, |f i| < (half : ℤ)) :
    ((∑ i ∈ range (2^k), f i * (radix : ℤ)^i) + (bias k : ℤ)).toNat =
      digits (2^k) (fun i => shift (f i)) := by
  have h : (∑ i ∈ range (2^k), f i * (radix : ℤ)^i) + (bias k : ℤ) =
      (digits (2^k) (fun i => shift (f i)) : ℤ) := by
    unfold digits bias
    rw [← Nat.geomSum_eq two_le_radix]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hn := abs_lt.mp (hf i)
    unfold shift
    rw [Int.toNat_of_nonneg (by omega), add_mul]
  rw [h, Int.toNat_natCast]

end Fibers.BendCert
