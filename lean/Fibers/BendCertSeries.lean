-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCertPolynomial
@[expose] public section

namespace Fibers.BendCert
open Finset
noncomputable section

/-- The rational numerator. -/
def numerator (n b P s q y : ℝ) :=
  let l := 2 * s - q
  let mu := 2 * b * s - b^2 * q
  (y^3 + 3 * y^2 + 6 * s * y / P + 3 * q / P^2) * (1 + y - l) * (1 + y - mu) +
    3 * y^2 * ((3 + y) * q - 3 * s^2) * ((n - 1) * (1 + y - mu) + b^2 * (1 + y - l))

/-- The ratio R in the final slope case, before substituting the moments. -/
def ratio (n : ℕ) (b P s q y : ℝ) :=
  (1 - (2 * s - q) / (1 + y))^(n-2) / (1 + y)^5 * numerator n b P s q y

def bendNumerator (n u y : ℝ) :=
  numerator n (c n u / E₀ n u) (D₀ u / E₀ n u) (S₁ n u / W n u) (T₁ n u / W n u) y

set_option maxHeartbeats 2000000 in
theorem N₁_eq {n u : ℝ} (y : ℝ) (hd : D₀ u ≠ 0) (he : E₀ n u ≠ 0) (hw : W n u ≠ 0) :
    N₁ n u y = W n u ^ 3 * E₀ n u ^ 2 * D₀ u ^ 2 * bendNumerator n u y := by
  unfold N₁ F₂ F₁ J₁ ell bendNumerator numerator
  dsimp only
  field_simp
  ring

/-- The quotient of the rising product by i!, including r = 0. -/
def binCoeff (r i : ℕ) := (r+i-1).choose i

def truncation (h r : ℕ) (x : ℝ) :=
  ∑ i ∈ range (h+1), (binCoeff r i : ℝ) * x^i

/-- At r = 0 the series is the constant 1. For positive r, use the geometric
series with binomial coefficients and bound a finite sum by its full sum. -/
theorem truncation_le (h r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    truncation h r x ≤ 1 / (1-x)^r := by
  unfold truncation
  cases r with
  | zero =>
    rw [sum_range_succ']
    simp [binCoeff]
  | succ r =>
    have he (i : ℕ) : binCoeff (r+1) i = (i+r).choose r := by
      unfold binCoeff
      rw [show r+1+i-1 = i+r by omega, Nat.choose_symm_add]
    simp_rw [he]
    have hs := hasSum_choose_mul_geometric_of_norm_lt_one r
      (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx])
    exact (hs.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq hs.tsum_eq

theorem factorial_coeff {h n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ h) :
    (↑(h.factorial / i.factorial) : ℝ) * (∏ j ∈ range i, ((n : ℝ) - 2 + j)) =
      h.factorial * (binCoeff (n-2) i : ℝ) := by
  have hp : (∏ j ∈ range i, ((n : ℝ) - 2 + j)) =
      (↑((n-2).ascFactorial i) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    simp [Nat.cast_sub hn]
  rw [hp, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, ← mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]
  rfl

theorem sum_factor {h n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : A ≠ 0) (L : ℝ) :
    (∑ i ∈ range (h+1), (↑(h.factorial / i.factorial) : ℝ) *
      (∏ j ∈ range i, ((n : ℝ) - 2 + j)) * L^i * A^(h-i)) =
    h.factorial * A^h * truncation h (n-2) (L/A) := by
  unfold truncation
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hit : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [factorial_coeff hn hit, div_pow, ← pow_sub_mul_pow A hit]
  field_simp

/-- The exact positive multiplier relating the integer polynomial to the bracket. -/
def factor (h : ℕ) (n u y : ℝ) :=
  h.factorial * W n u ^ h * E₀ n u ^ 2 * D₀ u ^ 2 * (1+y)^(h-5)

theorem checkPoly_eq {h n : ℕ} (hn : 2 ≤ n) (hh : 5 ≤ h) {u y : ℝ}
    (hd : D₀ u ≠ 0) (he : E₀ (n : ℝ) u ≠ 0) (hw : W (n : ℝ) u ≠ 0)
    (hy : 1+y ≠ 0) :
    checkPoly h (n : ℝ) u y = factor h n u y *
      ((1+y)^5 * truncation h (n-2) (ell (n : ℝ) u / ((1+y) * W (n : ℝ) u)) - bendNumerator n u y) := by
  unfold checkPoly factor
  rw [sum_factor hn (mul_ne_zero hy hw), N₁_eq y hd he hw, mul_pow]
  have hw' := pow_sub_mul_pow (W (n : ℝ) u) (show 3 ≤ h by omega)
  have hy' := pow_sub_mul_pow (1+y) hh
  rw [← hy', ← hw']
  ring

theorem ell_bounds {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) :
    0 < ell n u ∧ ell n u < W n u := by
  unfold ell S₁ T₁ W D₀
  constructor
  · ring_nf
    positivity
  · rw [← sub_pos]
    ring_nf
    positivity

/-- The exact value of R after substituting b, P, s, q. -/
def bendRatio (n : ℕ) (u y : ℝ) :=
  ratio n (c (n : ℝ) u / E₀ (n : ℝ) u) (D₀ u / E₀ (n : ℝ) u)
    (S₁ (n : ℝ) u / W (n : ℝ) u) (T₁ (n : ℝ) u / W (n : ℝ) u) y

theorem ratio_of_check {h n : ℕ} (hn : 2 ≤ n) (hh : 5 ≤ h) {u y : ℝ}
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hp : 0 < checkPoly h (n : ℝ) u y) :
    bendRatio n u y < 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < D₀ u := by unfold D₀; positivity
  have he : 0 < E₀ (n : ℝ) u := by unfold E₀; positivity
  have hw : 0 < W (n : ℝ) u := by unfold W; positivity
  have hy' : 0 < 1 + y := by positivity
  have hf : 0 < factor h n u y := by
    unfold factor
    have : 0 < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
    positivity
  let x := ell (n : ℝ) u / ((1+y) * W (n : ℝ) u)
  obtain ⟨hl, hl'⟩ := ell_bounds hn' hu
  have hx : 0 ≤ x := (div_pos hl (mul_pos hy' hw)).le
  have hx' : x < 1 := by
    apply (div_lt_one (mul_pos hy' hw)).mpr
    exact hl'.trans_le (le_mul_of_one_le_left hw.le (by linarith))
  rw [checkPoly_eq hn hh hd.ne' he.ne' hw.ne' hy'.ne'] at hp
  have ht : bendNumerator n u y < (1+y)^5 * (1 / (1-x)^(n-2)) :=
    (sub_pos.mp (pos_of_mul_pos_right hp hf.le)).trans_le
      (mul_le_mul_of_nonneg_left (truncation_le h (n-2) hx hx') (by positivity))
  have hq : 0 < (1-x)^(n-2) := pow_pos (sub_pos.mpr hx') _
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ hq] at ht
  have hxval : (2 * (S₁ (n : ℝ) u / W (n : ℝ) u) - T₁ (n : ℝ) u / W (n : ℝ) u) /
      (1+y) = x := by
    unfold x ell
    field_simp
  unfold bendRatio ratio
  rw [hxval, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hy' 5), one_mul, mul_comm]
  exact ht

/-- Strictness for every integer n ≥ 2 on the stated domain, including y = 0. -/
theorem bendRatio_lt_one {n : ℕ} (hn : 2 ≤ n) {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    bendRatio n u y < 1 := by
  by_cases hn2 : n = 2
  · subst n
    exact ratio_of_check (h := 5) hn le_rfl hu.le hy (by simpa using checkPoly_five_pos hu hy)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n-3, by omega⟩
    apply ratio_of_check (h := 13) hn (by decide) hu.le hy
    simpa using checkPoly_thirteen_pos (Nat.cast_nonneg (α := ℝ) m) hu.le hy

end
end Fibers.BendCert
