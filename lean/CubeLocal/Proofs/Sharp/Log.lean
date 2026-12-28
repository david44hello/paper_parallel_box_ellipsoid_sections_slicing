-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.Exponents

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

/-- Explicit remainder for the logarithm on the relevant interval. -/
theorem log_remainder {x : ℝ} (hu : x ≤ 1 / 2) :
    -2 * x ^ 2 ≤ Real.log (1 - x) + x ∧ Real.log (1 - x) + x ≤ 0 := by
  have hp : 0 < 1 - x := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  have hb : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
  constructor
  · linarith
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem gap_remainder (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ ε) (hsmall : a ≤ 1 / 6)
    (hl : 3 * (1 - 2 * ε) * a ≤ b) (hh : b ≤ 3 * a) :
    |((n : ℝ) + 2) * Real.log (1 - a) - n * Real.log (1 - b) - (2 * n - 2) * a| ≤
      24 * n * ε * a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ b := le_trans (mul_nonneg (by linarith) ha.le) hl
  obtain ⟨ha₁, ha₂⟩ := log_remainder (x := a) (by linarith)
  obtain ⟨hb₁, hb₂⟩ := log_remainder (x := b) (by linarith)
  have hae : |Real.log (1 - a) + a| ≤ 2 * ε * a := by
    rw [abs_le]
    constructor <;> nlinarith
  have hbe : |Real.log (1 - b) + 3 * a| ≤ 18 * ε * a := by
    rw [abs_le]
    constructor <;> nlinarith [mul_self_le_mul_self hb hh]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [show ((n : ℝ) + 2) * Real.log (1 - a) - n * Real.log (1 - b) - (2 * n - 2) * a =
      (n + 2 : ℝ) * (Real.log (1 - a) + a) - n * (Real.log (1 - b) + 3 * a) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hae (by positivity))
    (mul_le_mul_of_nonneg_left hbe hn0)).trans ?_
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) (mul_nonneg he.le ha.le)]

theorem gap_identity (n : ℕ) {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    2 * Real.log (2 ^ n * (1 - a)) - n * Real.log 12 -
      Real.log (((1 - b) / (3 * (1 - a))) ^ n) =
    ((n : ℝ) + 2) * Real.log (1 - a) - n * Real.log (1 - b) := by
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  have ht : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [ht, Real.log_mul (by positivity) ha'.ne', Real.log_pow, Real.log_pow,
    Real.log_div hb'.ne' (by positivity), Real.log_mul (by norm_num) ha'.ne']
  ring

end Sharp
end CubeLocal
