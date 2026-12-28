-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Widths

@[expose] public section

/-! Diagonal radii in the example following Proposition 3.1. -/

noncomputable section
namespace Fibers.Tangent

open Matrix Set

variable {d m : ℕ} {L : Length} {V : ℝ → ℝ} {f : ℝ → Vec m} {dims : Fin m → ℕ}

/-- The diagonal profile, repeating each width according to its block dimension. -/
abbrev diagonalProfile (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec m) (dims : Fin m → ℕ)
    (e : Fin d ≃ Σ i, Fin (dims i)) := scaleProfile L V f dims e

theorem diagonal_sqrt_det (s : Scales L V f dims) (e : Fin d ≃ Σ i, Fin (dims i))
    {t : ℝ} (ht : t ∈ L.axis) :
    Real.sqrt ((diagonalProfile L V f dims e).M t).det = ∏ i, f t i ^ dims i := by
  change Real.sqrt (diagonal (fun j => f t (e j).1 ^ 2)).det = _
  rw [det_diagonal, Finset.prod_pow, Real.sqrt_sq]
  · rw [e.prod_comp (fun k => f t k.1), Fintype.prod_sigma]
    simp
  · exact Finset.prod_nonneg fun j _ => ((s.widths (e j).1).2.1 t ht).le

private def invSqSum (v w : Vec d) : ℝ := ∑ i, v i ^ 2 * (w i ^ 2)⁻¹

private def widthRadius (v w : Vec d) : ℝ := (Real.sqrt (invSqSum v w))⁻¹

private theorem radius_formula (s : Scales L V f dims) (e : Fin d ≃ Σ i, Fin (dims i))
    {t : ℝ} (ht : t ∈ L.axis) (v : Vec d) :
    (diagonalProfile L V f dims e).radius v t =
      widthRadius v (fun j => f t (e j).1) := by
  let w : Vec d := fun j => f t (e j).1 ^ 2
  have hw (j : Fin d) : w j ≠ 0 := pow_ne_zero 2 ((s.widths _).2.1 t ht).ne'
  have hi : (diagonal w)⁻¹ = diagonal (fun j => (w j)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hw _), diagonal_one]
  change (Real.sqrt (v ⬝ᵥ (diagonal w)⁻¹ *ᵥ v))⁻¹ = _
  rw [hi]
  simp only [widthRadius, invSqSum, dotProduct, mulVec_diagonal, w, sq,
    mul_assoc, mul_comm]

variable {v w y z : Vec d}

private theorem invSqSum_pos (hv : v ≠ 0) (hw : ∀ i, 0 < w i) :
    0 < invSqSum v w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, ?_⟩
  exact mul_pos (sq_pos_of_ne_zero hi) (inv_pos.mpr (pow_pos (hw i) 2))

private theorem invSqSum_anti (v : Vec d) (hw : ∀ i, 0 < w i) (hwy : ∀ i, w i ≤ y i) :
    invSqSum v y ≤ invSqSum v w := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact inv_anti₀ (pow_pos (hw i) 2) (pow_le_pow_left₀ (hw i).le (hwy i) 2)

private theorem invSqSum_div (v w : Vec d) (r : ℝ) :
    invSqSum v (fun i => w i / r) = r ^ 2 * invSqSum v w := by
  rw [invSqSum, invSqSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, inv_div, div_eq_mul_inv]
  ring

private theorem invSqSum_normalize (hv : v ≠ 0) (hw : ∀ i, 0 < w i) :
    invSqSum v (fun i => w i / widthRadius v w) = 1 := by
  have hp := invSqSum_pos hv hw
  rw [invSqSum_div, widthRadius, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- Coordinatewise Jensen for the convex inverse square. -/
private theorem invSqSum_combo (v : Vec d) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    invSqSum v (fun i => a * w i + b * y i) ≤ a * invSqSum v w + b * invSqSum v y := by
  have hc : ConvexOn ℝ (Ioi 0) (fun t : ℝ => (t ^ 2)⁻¹) := by
    simpa only [_root_.zpow_neg, zpow_ofNat] using (convexOn_zpow (𝕜 := ℝ) (-2))
  simp only [invSqSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hc.2 (show w i ∈ Ioi 0 from hw i) (show y i ∈ Ioi 0 from hy i) ha hb hab
  simp only [smul_eq_mul] at hi
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg (v i))).trans_eq (by ring)

/-- Normalize the two endpoint widths by their radii r and s. Their inverse
square sums are both one. Mixing with weights ar/q and bs/q, where q = ar + bs,
gives widths bounded above by z/q, so its inverse square sum is at most one. -/
private theorem widthRadius_combo (hv : v ≠ 0) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : ∀ i, a * w i + b * y i ≤ z i) :
    a * widthRadius v w + b * widthRadius v y ≤ widthRadius v z := by
  let r := widthRadius v w
  let s := widthRadius v y
  let q := a * r + b * s
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (invSqSum_pos hv hw))
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (invSqSum_pos hv hy))
  have hq : 0 < q := add_pos (mul_pos ha hr) (mul_pos hb hs)
  have hz' (i : Fin d) : 0 < z i :=
    (add_pos (mul_pos ha (hw i)) (mul_pos hb (hy i))).trans_le (hz i)
  have hab : a * r / q + b * s / q = 1 := by rw [← add_div]; exact div_self hq.ne'
  have hmix (i : Fin d) :
      a * r / q * (w i / r) + b * s / q * (y i / s) ≤ z i / q := by
    calc
      _ = (a * w i + b * y i) / q := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (hz i) hq.le
  have hsum : invSqSum v (fun i => z i / q) ≤ 1 := by
    have hj := invSqSum_combo (w := fun i => w i / r) (y := fun i => y i / s) v
      (fun i => div_pos (hw i) hr) (fun i => div_pos (hy i) hs)
      (by positivity) (by positivity) hab
    refine (invSqSum_anti v ?_ hmix).trans (hj.trans_eq ?_)
    · intro i
      have := hw i
      have := hy i
      positivity
    · rw [show invSqSum v (fun i => w i / r) = 1 from invSqSum_normalize hv hw,
        show invSqSum v (fun i => y i / s) = 1 from invSqSum_normalize hv hy, mul_one, mul_one]
      exact hab
  rw [invSqSum_div] at hsum
  change q ≤ (Real.sqrt (invSqSum v z))⁻¹
  rw [le_inv_comm₀ hq (Real.sqrt_pos.mpr (invSqSum_pos hv hz')), Real.sqrt_le_iff]
  refine ⟨(inv_pos.mpr hq).le, ?_⟩
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hq 2), mul_comm]
  exact hsum

/-- The diagonal profile of scaled independent factors satisfies all radial
hypotheses, without any additional regularity assumption. -/
theorem diagonal_radial (s : Scales L V f dims) (e : Fin d ≃ Σ i, Fin (dims i)) :
    (diagonalProfile L V f dims e).Radial := by
  have hp {t : ℝ} (ht : t ∈ L.axis) (j : Fin d) : 0 < f t (e j).1 :=
    (s.widths _).2.1 t ht
  refine ⟨?_, s.weight.1, s.weight.2, ?_, ?_⟩
  · intro t ht
    rw [diagonal_sqrt_det s e ht]
    rfl
  · intro v hv
    refine concaveOn_iff_forall_pos.mpr ⟨s.weight.1.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := s.weight.1.1 hx hy ha.le hb.le hab
    rw [radius_formula s e hx, radius_formula s e hy, radius_formula s e hz]
    exact widthRadius_combo hv (hp hx) (hp hy) ha hb
      (fun j => (s.widths (e j).1).2.2.1.2 hx hy ha.le hb.le hab)
  · intro v hv x hx y hy hxy
    rw [radius_formula s e hx, radius_formula s e hy]
    exact inv_anti₀ (Real.sqrt_pos.mpr (invSqSum_pos hv (hp hx)))
      (Real.sqrt_le_sqrt (invSqSum_anti v (hp hy)
        (fun j => (s.widths (e j).1).2.2.2 hx hy hxy)))

end Fibers.Tangent
