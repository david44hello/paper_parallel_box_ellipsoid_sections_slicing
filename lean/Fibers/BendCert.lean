-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCertSeries
public import Fibers.BendCertMoments
@[expose] public section

/-!
# The last slope case of Section 6

* `checkPoly_five` and `checkPoly_thirteen` count the support in
  `MvPolynomial (Fin 3) ℤ` and prove strict positivity on the support. The variables
  are m, u and y, with m absent in the case h = 5.
* `Fits.sound` verifies the integer computation. Degree bounds make the exponent
  encoding injective. A coefficientwise majorant bounds each signed digit before
  shifting. The kernel splits the shifted integer and counts its positive entries.
* `N₁_eq` and `checkPoly_eq` clear the denominators. The negative binomial estimate
  then gives `bendRatio_lt_one` for the parameterization in u and y.
* `explicitRatio_lt_one` uses the integrals with density (1-z)^(n-1)(1-bz) to
  state the conclusion in b and t. The two kinds of products in (bendexplicit)
  are already collected by multiplicity in `explicitNumerator`.
-/

namespace Fibers.BendCert
noncomputable section

/-- Right side of (bendexplicit) with the products collected.
A and B denote the two values C(1) and C(b). -/
def explicitNumerator (n : ℕ) (b t P S T A B : ℝ) :=
  3 * (t^3 / 3 + t^2 * P + 2*t*S + T) * (t + A)^(n-1) * (t+B) +
  9 * t^2 * ((P+t/3)*T - S^2) *
    (((n:ℝ)-1) * (t+A)^(n-2) * (t+B) + b^2 * (t+A)^(n-1))

set_option maxHeartbeats 2000000 in
theorem explicitNumerator_eq {n : ℕ} (hn : 2 ≤ n) (b s q : ℝ) {P y : ℝ}
    (hP : 0 < P) (hy : 0 ≤ y) :
    explicitNumerator n b (y*P) P (s*P) (q*P)
      ((1 - (2*s-q))*P) ((1 - (2*b*s-b^2*q))*P) =
    (y*P+P)^(n+3) * ratio n b P s q y := by
  have h : 0 < 1 + y := by positivity
  have e : 1 - (2*s-q)/(1+y) = (1+y-(2*s-q))/(1+y) := by field_simp
  unfold explicitNumerator ratio numerator
  dsimp only
  rw [show y*P+(1-(2*s-q))*P = (1+y-(2*s-q))*P by ring,
    show y*P+P = (1+y)*P by ring, e, show n-1 = n-2+1 by omega,
    show n+3 = n-2+5 by omega, pow_succ _ (n-2), pow_add _ _ 5]
  simp only [mul_pow, div_pow]
  field_simp
  ring

/-- Evaluating (bendexplicit) for the last remaining slope pattern, without dividing
by any width or assuming positivity of any of the coefficients. -/
theorem explicitNumerator_lt {n : ℕ} (hn : 2 ≤ n) {b t : ℝ}
    (hb : 0 < b) (hb' : b < 1) (ht : 0 ≤ t) :
    explicitNumerator n b t (mass n b) (momentOne n b) (momentTwo n b)
      (widthMoment n b 1) (widthMoment n b b) < (t + mass n b)^(n+3) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨u, hu, rfl⟩ := slope_param hn' hb hb'
  let b := c (n : ℝ) u / E₀ (n : ℝ) u
  let P := D₀ u / E₀ (n : ℝ) u
  let s := S₁ (n : ℝ) u / W (n : ℝ) u
  let q := T₁ (n : ℝ) u / W (n : ℝ) u
  have hP : 0 < P := by unfold P D₀ E₀; positivity
  let y := t/P
  have hy : 0 ≤ y := div_nonneg ht hP.le
  have htp : y*P = t := div_mul_cancel₀ t hP.ne'
  obtain ⟨h0,h1,h2⟩ := moments_eq hn hu
  have hw (v : ℝ) : widthMoment n b v = (1 - (2*v*s-v^2*q))*P := by
    rw [widthMoment_eq, h0, h1, h2]
    unfold P s q
    ring
  have hw1 : widthMoment n b 1 = (1 - (2*s-q))*P := by simpa using hw 1
  change explicitNumerator n b t (mass n b) (momentOne n b) (momentTwo n b)
      (widthMoment n b 1) (widthMoment n b b) < (t + mass n b)^(n+3)
  rw [hw1, hw, h0, h1, h2, ← htp, explicitNumerator_eq hn b s q hP hy]
  exact mul_lt_of_lt_one_right (pow_pos (add_pos_of_nonneg_of_pos (mul_nonneg hy hP.le) hP) _)
    (bendRatio_lt_one hn hu hy)

theorem mass_pos {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    0 < mass n b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨u, hu, rfl⟩ := slope_param hn' hb hb'
  rw [(moments_eq hn hu).1]
  unfold D₀ E₀
  positivity

/-- The ratio from (bendexplicit) for one interior slope and n-1 unit slopes. -/
theorem explicitRatio_lt_one {n : ℕ} (hn : 2 ≤ n) {b t : ℝ}
    (hb : 0 < b) (hb' : b < 1) (ht : 0 ≤ t) :
    explicitNumerator n b t (mass n b) (momentOne n b) (momentTwo n b)
      (widthMoment n b 1) (widthMoment n b b) / (t + mass n b)^(n+3) < 1 :=
  (div_lt_one (pow_pos (add_pos_of_nonneg_of_pos ht (mass_pos hn hb hb')) _)).mpr
    (explicitNumerator_lt hn hb hb' ht)

end
end Fibers.BendCert
