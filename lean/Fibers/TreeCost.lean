-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

namespace Fibers

private lemma sum_gap_finset_bound {ι : Type} (s : Finset ι) (F : ι → ℝ)
    (hF : ∀ i, 1 ≤ F i) :
    1 + ∑ i ∈ s, (F i - 1) ≤ ∏ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hsum : 0 ≤ ∑ i ∈ s, (F i - 1) :=
        Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hF i))
      have hFa : 0 ≤ F a := le_trans (by norm_num) (hF a)
      have hstep := mul_le_mul_of_nonneg_left ih hFa
      have hcross := mul_nonneg (sub_nonneg.mpr (hF a)) hsum
      nlinarith

theorem sum_gap {ι : Type} [Fintype ι] (F G : ι → ℝ) (total : ℝ)
    (hF : ∀ i, 1 ≤ F i)
    (h : Real.exp (-total) * (∏ i, F i) =
      (∏ i, Real.exp (-G i)) * (1 + ∑ i, (F i - 1))) :
    (∑ i, G i) ≤ total := by
  classical
  have hbound : 1 + ∑ i, (F i - 1) ≤ ∏ i, F i :=
    sum_gap_finset_bound Finset.univ F hF
  have hsum : 0 ≤ ∑ i, (F i - 1) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hF i))
  have hspos : 0 < 1 + ∑ i, (F i - 1) := by
    linarith
  have hmul :=
    mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos (-total)))
  rw [h] at hmul
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hmul
  have he : Real.exp (-total) ≤ Real.exp (-(∑ i, G i)) := by
    by_contra hnot
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hnot) hspos
    exact (not_lt_of_ge hmul) hlt
  have hn : -total ≤ -(∑ i, G i) := Real.exp_le_exp.mp he
  linarith

end Fibers
