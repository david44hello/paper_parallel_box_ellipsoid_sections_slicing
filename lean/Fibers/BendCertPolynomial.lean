-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCertPack
@[expose] public section

namespace Fibers.BendCert

def rising (a : E) : ℕ → E
  | 0 => 1
  | i+1 => rising a i * (a + E.num i)

def terms (f : ℕ → E) : ℕ → E
  | 0 => 0
  | k+1 => terms f k + f k

/-- Section 6, the integer polynomial after clearing denominators. -/
def cleared (h : ℕ) (n u y : E) : E :=
  let d := 1 + u
  let e := n + (n + 1) * u
  let w := (n + 1) * (n + 2) * (n + 3) * d
  let s := (n + 3) * (n + 2 + (n + 1) * u)
  let t := 2 * (n + 3 + (n + 1) * u)
  let c := (n + 1) * u
  let l := 2 * s - t
  let f₁ := (1 + y) * w - l
  let f₂ := (1 + y) * w * e^2 - 2 * c * s * e + c^2 * t
  let j := (y^3 + 3 * y^2) * w * d^2 + 6 * s * e * d * y + 3 * t * e^2
  let n₁ := j * f₁ * f₂ +
      3 * y^2 * ((3 + y) * t * w - 3 * s^2) * d^2 * ((n - 1) * f₂ + c^2 * f₁)
  e^2 * d^2 * terms (fun i =>
      E.num (h.factorial / i.factorial) * rising (n - 2) i * l^i *
        ((1 + y) * w)^(h-i)) (h+1) -
    E.num h.factorial * (1 + y)^(h-5) * w^(h-3) * n₁

def small := cleared 5 2 (.var 1) (.var 2)
def large := cleared 13 (.var 0 + 3) (.var 1) (.var 2)

-- The larger check uses 2^14 slots, with m-exponents below 42 and u-exponents
-- below 18. The smaller check has no m, so its first stride is one.
section Computation
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem small_fits : Fits small 1 7 := by constructor <;> decide +kernel
theorem large_fits : Fits large 42 14 := by constructor <;> decide +kernel

theorem small_score : score 7 (packed small 1 7) = 45 := by decide +kernel
theorem large_score : score 14 (packed large 42 14) = 9828 := by decide +kernel

theorem small_coefficients :
    small.poly.support.card = 45 ∧ (∀ d ∈ small.poly.support, 0 < small.poly.coeff d) ∧
    0 < small.poly.coeff (Finsupp.single 1 1) := by
  obtain ⟨hc, hp⟩ := small_fits.sound small_score (by decide)
  refine ⟨hc, hp, small_fits.coeff_pos ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · simp [index]
  · simp only [index, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    decide +kernel

theorem large_coefficients :
    large.poly.support.card = 9828 ∧ (∀ d ∈ large.poly.support, 0 < large.poly.coeff d) ∧
    0 < large.poly.coeff 0 := by
  obtain ⟨hc, hp⟩ := large_fits.sound large_score (by decide)
  refine ⟨hc, hp, large_fits.coeff_pos ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · simp [index]
  · simp only [index, zero_apply]
    decide +kernel

end Computation

open Finset MvPolynomial

section Formulas
variable {R : Type} [CommRing R]

def D₀ (u : R) := 1 + u
def E₀ (n u : R) := n + (n + 1) * u
def W (n u : R) := (n + 1) * (n + 2) * (n + 3) * D₀ u
def S₁ (n u : R) := (n + 3) * (n + 2 + (n + 1) * u)
def T₁ (n u : R) := 2 * (n + 3 + (n + 1) * u)
def c (n u : R) := (n + 1) * u
def ell (n u : R) := 2 * S₁ n u - T₁ n u
def F₁ (n u y : R) := (1 + y) * W n u - ell n u
def F₂ (n u y : R) :=
  (1 + y) * W n u * E₀ n u ^ 2 - 2 * c n u * S₁ n u * E₀ n u + c n u ^ 2 * T₁ n u
def J₁ (n u y : R) :=
  (y^3 + 3 * y^2) * W n u * D₀ u ^ 2 + 6 * S₁ n u * E₀ n u * D₀ u * y +
    3 * T₁ n u * E₀ n u ^ 2

/-- The cleared numerator. -/
def N₁ (n u y : R) :=
  J₁ n u y * F₁ n u y * F₂ n u y +
    3 * y^2 * ((3 + y) * T₁ n u * W n u - 3 * S₁ n u ^ 2) * D₀ u ^ 2 *
      ((n - 1) * F₂ n u y + c n u ^ 2 * F₁ n u y)

/-- The integer polynomial, interpreted in any commutative ring.
The factorial quotient is computed in the natural numbers. -/
def checkPoly (h : ℕ) (n u y : R) : R :=
  E₀ n u ^ 2 * D₀ u ^ 2 * (∑ i ∈ range (h+1),
      (↑(h.factorial / i.factorial) : R) * (∏ j ∈ range i, (n - 2 + j)) *
        ell n u ^ i * ((1 + y) * W n u)^(h-i)) -
    h.factorial * (1 + y)^(h-5) * W n u ^ (h-3) * N₁ n u y

variable (x : Fin 3 → R) (p q : E) (k : ℕ)
private theorem val_add : (p+q).value x = p.value x + q.value x := rfl
private theorem val_sub : (p-q).value x = p.value x - q.value x := rfl
private theorem val_mul : (p*q).value x = p.value x * q.value x := rfl
private theorem val_pow : (p^k).value x = p.value x ^ k := rfl
private theorem val_zero : (0 : E).value x = 0 := Nat.cast_zero
private theorem val_one : (1 : E).value x = 1 := Nat.cast_one
private theorem val_two : (2 : E).value x = 2 := Nat.cast_ofNat
private theorem val_three : (3 : E).value x = 3 := Nat.cast_ofNat
private theorem val_six : (6 : E).value x = 6 := Nat.cast_ofNat
private theorem val_num : (E.num k).value x = (k : R) := rfl

theorem value_rising : (rising p k).value x = ∏ j ∈ range k, (p.value x + j) := by
  induction k with
  | zero => simp [rising, val_one]
  | succ k ih => rw [rising, prod_range_succ, val_mul, val_add, val_num, ih]

theorem value_terms (f : ℕ → E) :
    (terms f k).value x = ∑ i ∈ range k, (f i).value x := by
  induction k with
  | zero => simp [terms, val_zero]
  | succ k ih => rw [terms, sum_range_succ, val_add, ih]

theorem value_cleared (h : ℕ) (n u y : E) :
    (cleared h n u y).value x = checkPoly h (n.value x) (u.value x) (y.value x) := by
  simp only [cleared, val_add, val_sub, val_mul, val_pow, value_terms, value_rising,
    val_num, val_one, val_two, val_three, val_six, checkPoly, N₁, J₁, F₁, F₂, ell, c,
    S₁, T₁, W, E₀, D₀]

theorem value_small : small.value x = checkPoly 5 2 (x 1) (x 2) := by
  rw [small, value_cleared]
  simp [E.value]

theorem value_large : large.value x = checkPoly 13 (x 0 + 3) (x 1) (x 2) := by
  rw [large, value_cleared]
  simp [E.value]

end Formulas

/-- Integer coefficients for n = 2. The only active variables are X 1 = u and X 2 = y. -/
theorem checkPoly_five :
    let P := checkPoly 5 (2 : Poly) (X 1) (X 2)
    P.support.card = 45 ∧ (∀ d ∈ P.support, 0 < P.coeff d) ∧
      0 < P.coeff (Finsupp.single 1 1) := by
  dsimp only
  rw [← value_small X]
  exact small_coefficients

/-- Integer coefficients for n = m + 3, with X 0 = m, X 1 = u and X 2 = y. -/
theorem checkPoly_thirteen :
    let P := checkPoly 13 (X 0 + 3 : Poly) (X 1) (X 2)
    P.support.card = 9828 ∧ (∀ d ∈ P.support, 0 < P.coeff d) ∧ 0 < P.coeff 0 := by
  dsimp only
  rw [← value_large X]
  exact large_coefficients

theorem E.value_pos {p : E} {x : Fin 3 → ℝ}
    (hp : ∀ d ∈ p.poly.support, 0 < p.poly.coeff d) (hx : ∀ i, 0 ≤ x i)
    {d : Mon} (hc : 0 < p.poly.coeff d) (hd : 0 < ∏ i, x i ^ d i) :
    0 < p.value x := by
  rw [← p.eval₂_poly]
  change 0 < eval₂ (Int.castRingHom ℝ) x p.poly
  rw [eval₂_eq']
  apply sum_pos'
  · intro e he
    exact mul_nonneg (by simpa using Int.cast_nonneg (R := ℝ) (hp e he).le)
      (prod_nonneg fun i _ => pow_nonneg (hx i) _)
  · exact ⟨d, mem_support_iff.mpr hc.ne',
      mul_pos (by simpa using (Int.cast_pos (R := ℝ)).mpr hc) hd⟩

theorem checkPoly_five_pos {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    0 < checkPoly 5 2 u y := by
  have h := E.value_pos (x := ![0,u,y]) small_coefficients.2.1
    (by intro i; fin_cases i <;> simp [hu.le, hy]) small_coefficients.2.2
    (by simp [Fin.prod_univ_three, hu])
  simpa [value_small] using h

theorem checkPoly_thirteen_pos {m u y : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    0 < checkPoly 13 (m + 3) u y := by
  have h := E.value_pos (x := ![m,u,y]) large_coefficients.2.1
    (by intro i; fin_cases i <;> simp [hm, hu, hy]) large_coefficients.2.2 (by simp)
  simpa [value_large] using h

end Fibers.BendCert
