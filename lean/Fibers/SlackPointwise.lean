-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Moments
public import Fibers.SlackScalar

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Pointwise

variable {d : ℕ} {p : Fibers.Path d} {x : ℝ}

theorem prod_formula (reg : p.Regular) (hx : 0 ≤ x) :
    p.P x = exp (p.Dstar x) * ∏ i, (1 + p.δ x i) := by
  have hj : 0 < ∏ i, (1 + p.δ x i) :=
    Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (reg.increments x hx i).1
  unfold Path.P Path.ξ Path.Xi
  rw [show p.η x + p.Dstar x - (p.η x - log (∏ i, (1 + p.δ x i))) =
    p.Dstar x + log (∏ i, (1 + p.δ x i)) by ring, exp_add, exp_log hj]

theorem P_ge_one (reg : p.Regular) (hx : 0 ≤ x) : 1 ≤ p.P x := by
  rw [prod_formula reg hx]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (reg.gaps x hx).2)
    (Finset.one_le_prod₀ (fun i _ => le_add_of_nonneg_right (reg.increments x hx i).1))

theorem one_le_P (reg : p.Regular) (hx : 0 ≤ x) (i : Fin d) :
    1 + p.δ x i ≤ p.P x := by
  rw [prod_formula reg hx, ← Finset.mul_prod_erase Finset.univ (fun j => 1 + p.δ x j)
    (Finset.mem_univ i)]
  have hi : 0 ≤ 1 + p.δ x i := add_nonneg zero_le_one (reg.increments x hx i).1
  have ho : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + p.δ x j) :=
    Finset.one_le_prod₀ (fun j _ => le_add_of_nonneg_right (reg.increments x hx j).1)
  exact (le_mul_of_one_le_right hi ho).trans (le_mul_of_one_le_left
    (mul_nonneg hi (zero_le_one.trans ho)) (Real.one_le_exp (reg.gaps x hx).2))

theorem xi_ge (reg : p.Regular) (hx : 0 ≤ x) (i : Fin d) : p.δ x i ≤ p.ξ x :=
  (Finset.single_le_sum (fun j _ => (reg.increments x hx j).1) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right (reg.gaps x hx).2)

theorem xi_nonneg (reg : p.Regular) (hx : 0 ≤ x) : 0 ≤ p.ξ x :=
  add_nonneg (Finset.sum_nonneg fun i _ => (reg.increments x hx i).1) (reg.gaps x hx).2

theorem alpha_half (hm : p.Motion x) (i : Fin d) : p.α x i ≤ 1 / 2 := by
  have h := (Finset.single_le_sum (fun j _ => sq_nonneg (p.α x j)) (Finset.mem_univ i)).trans
    hm.slope
  nlinarith [sq_nonneg (p.a x - 1 / 2)]

/-- Write λ = σ/ξ. The dimension-free polynomial estimate controls
both ξ − λ and λ times the square of 1 − λ. -/
theorem coercive_path (reg : p.Regular) (hx : 0 ≤ x) (hm : p.Motion x) (hu : p.ξ x ≤ 2) :
    let l := p.σ x / p.ξ x
    (p.ξ x - l) + l * (1 - l) ^ 2 ≤ 10000000 * p.K x := by
  have hn := xi_nonneg reg hx
  have hs : 0 ≤ p.σ x := sigma_nonneg _
  have h0 := fun i => (reg.increments x hx i).1
  have h1 := fun i => (reg.increments x hx i).2
  have hd := (reg.gaps x hx).2
  have hs' : p.σ x ≤ p.ξ x := (sigma_le_eta h0 h1).trans (le_add_of_nonneg_right hd)
  have hs'' : p.σ x ≤ p.ξ x ^ 2 := sigma_le_xi_sq h0 hd
  let l := p.σ x / p.ξ x
  have hl : 0 ≤ l := div_nonneg hs hn
  have he : p.ξ x * l = p.σ x := by
    rcases hn.eq_or_lt with h | h
    · rw [← h, zero_mul]; linarith
    exact mul_div_cancel₀ _ h.ne'
  have hl₁ : l ≤ 1 := by
    rcases hn.eq_or_lt with h | h
    · simp [l, ← h]
    exact (div_le_iff₀ h).mpr (by linarith)
  have hlx : l ≤ p.ξ x := by
    rcases hn.eq_or_lt with h | h
    · simp [l, ← h]
    exact (div_le_iff₀ h).mpr (by nlinarith)
  obtain ⟨ha,hb⟩ := slope_bounds hm.slope
  have ht : (p.t x)^2 ≤ p.ξ x * l * (p.a x * (1 - p.a x)) := by
    rw [he]; exact cauchy_sq _ hm.slope
  have hh := coercive hn hu hl hl₁ hlx ha hb ht (Path.jensen reg hx)
  rw [he] at hh
  exact hh

theorem force_small (reg : p.Regular) (hx : 0 ≤ x) (hm : p.Motion x) (hu : p.ξ x ≤ 2)
    (hall : ∀ i, p.δ x i ≤ 9 / 10) : p.ξ x ≤ 1000000000 * p.K x := by
  have hn := xi_nonneg reg hx
  have hs : 0 ≤ p.σ x := sigma_nonneg _
  have hsum : p.σ x ≤ 9 / 10 * p.η x := by
    rw [Path.η, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hall i) (reg.increments x hx i).1
  let l := p.σ x / p.ξ x
  have hl : 0 ≤ l := div_nonneg hs hn
  have hl' : l ≤ 9 / 10 := by
    rcases hn.eq_or_lt with h | h
    · norm_num [l, ← h]
    apply (div_le_iff₀ h).mpr
    unfold Path.ξ
    linarith [ (reg.gaps x hx).2 ]
  have hlx : l ≤ p.ξ x := by
    rcases hn.eq_or_lt with h | h
    · simp [l, ← h]
    apply (div_le_iff₀ h).mpr
    exact (sigma_le_xi_sq (δ := p.δ x) (fun i => (reg.increments x hx i).1)
      (reg.gaps x hx).2).trans_eq (pow_two _)
  have hi : 1 / 100 ≤ (1 - l) ^ 2 := by nlinarith
  have hh := coercive_path reg hx hm hu
  change p.ξ x - l + l * (1 - l) ^ 2 ≤ _ at hh
  linarith only [hh, hlx, mul_le_mul_of_nonneg_left hi hl]

theorem dispersion (reg : p.Regular) (hx : 0 ≤ x) (hm : p.Motion x) (hu : p.ξ x ≤ 2)
    {j : Fin d} (hj : 1 / 2 ≤ p.δ x j) :
    p.ξ x - p.δ x j ≤ 20000000 * p.K x := by
  let l := p.σ x / p.ξ x
  have hxj := xi_ge reg hx j
  have hp : 0 < p.ξ x := by linarith
  have hl : 0 ≤ l := div_nonneg (sigma_nonneg _) hp.le
  have he : p.ξ x * l = p.σ x := mul_div_cancel₀ _ hp.ne'
  have h0 := fun i => (reg.increments x hx i).1
  have hsum : p.σ x ≤ p.δ x j ^ 2 + (p.ξ x - p.δ x j) ^ 2 := by
    rw [Path.σ, Path.ξ, Path.η, ← Finset.add_sum_erase Finset.univ (fun i => p.δ x i ^ 2)
      (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ (p.δ x) (Finset.mem_univ j)]
    apply add_le_add le_rfl
    apply (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase j) (fun i _ => h0 i)).trans
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => h0 i))
      (by linarith only [(reg.gaps x hx).2]) 2
  have hbound : p.ξ x * (p.ξ x - l) ≥ p.ξ x - p.δ x j := by
    linarith only [he, hsum, mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hxj)]
  have hnl := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hxj).trans hbound) hp
  have hh := coercive_path reg hx hm hu
  change p.ξ x - l + l * (1 - l) ^ 2 ≤ _ at hh
  linarith only [hh, hbound, mul_nonneg hl (sq_nonneg (1-l)),
    mul_le_mul_of_nonneg_right hu hnl]

private theorem one_width {u r : ℝ} (hu : 1 / 2 ≤ u) (hr : r ≤ 1 / 2) :
    (1 - u)^2 + (1 - 2*r) ≤ 4 * (6 - 4*u + 2*u^2 + (1 - 3*u)*r - 6/(1+u)) := by
  have hp : 0 < 1 + u := by linarith
  have he : 6 - 4*u + 2*u^2 + (1 - 3*u)*r - 6/(1+u) =
      (1-u)^2 * ((2*u+1/2)/(1+u)) + (3*u-1)*(1/2-r) := by field_simp; ring
  have ht : 1 / 4 ≤ (2*u+1/2)/(1+u) := (le_div_iff₀ hp).mpr (by linarith)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (1-u)),
    mul_le_mul_of_nonneg_right (show 1/2 ≤ 3*u-1 by linarith) (sub_nonneg.mpr hr)]

theorem force_large (reg : p.Regular) (hx : 0 ≤ x) (hm : p.Motion x) (hu : p.ξ x ≤ 2)
    {j : Fin d} (hj : 1 / 2 ≤ p.δ x j) (haj : p.α x j ≤ p.a x) :
    p.ξ x - p.δ x j + (1 - p.δ x j) ^ 2 + (1 - 2 * p.α x j) ≤ 1000000000 * p.K x := by
  have h0 := fun i => (reg.increments x hx i).1
  have h1 := (reg.increments x hx j).2
  have hxj := xi_ge reg hx j
  have hs : p.δ x j ^ 2 ≤ p.σ x := Finset.single_le_sum
    (fun i _ => sq_nonneg (p.δ x i)) (Finset.mem_univ j)
  have ht : p.t x ≤ p.δ x j * p.α x j + (p.ξ x - p.δ x j) / 2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ.erase j)
      (fun i _ => mul_le_mul_of_nonneg_left (alpha_half hm i) (h0 i))
    rw [← Finset.sum_mul] at hh
    rw [Path.t, ← Finset.add_sum_erase Finset.univ (fun i => p.δ x i * p.α x i)
      (Finset.mem_univ j), Path.ξ, Path.η, ← Finset.add_sum_erase Finset.univ (p.δ x)
      (Finset.mem_univ j)]
    linarith only [hh, (reg.gaps x hx).2]
  have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
    (add_pos_of_pos_of_nonneg zero_lt_one (h0 j)) (one_le_P reg hx j)
  have he := one_width hj (alpha_half hm j)
  have hv := dispersion reg hx hm hu hj
  have hn := (Path.forcing_sign reg hx hm hu).1
  have ha := (slope_bounds hm.slope).2
  unfold Path.K slack at *
  linarith only [he, hv, hn, hd, ht, hs,
    pow_le_pow_left₀ (h0 j) hxj 2,
    mul_nonneg (sub_nonneg.mpr hxj) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr haj)]

end Fibers.Slack
