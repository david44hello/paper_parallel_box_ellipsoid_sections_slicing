-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarMoments

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- The scalar part of the gap after projecting to the chosen slice. -/
def sliceGap (b : ℝ) (g : ℝ → ℝ) :=
  2 * log (s b g) - log (3 * square (B b g) id) - log (square (B b g) g)

theorem drop_other (P : HalfProfile L V f) (j : Fin d) :
    -log (3 * square (Stability.base L V f) id) - log (square (Stability.base L V f) (f j)) ≤
      centeredGap (Stability.base L V f) V f := by
  let μ := Stability.base L V f
  have hv (i : Fin d) : 1 ≤ v μ f i := le_add_of_nonneg_right (delta_bounds P i).1
  have hq : 0 < 3 * square μ id := mul_pos (by norm_num) (P.square_id j)
  have hr : 0 < square μ (f j) := lt_of_lt_of_le (by norm_num) (original_f P j)
  have he := P.profile.V_nonneg j
  rw [HalfProfile.base_eq] at he
  have hs : v μ f j ≤ exp (2 * ∫ x, V x ∂μ) * ∏ i, v μ f i := by
    have hp : 1 ≤ ∏ i ∈ Finset.univ.erase j, v μ f i :=
      Finset.one_le_prod₀ (fun i _ => hv i)
    rw [← Finset.mul_prod_erase Finset.univ (v μ f) (Finset.mem_univ j)]
    have hn : 0 ≤ v μ f j := zero_le_one.trans (hv j)
    exact (le_mul_of_one_le_right hn hp).trans
      (le_mul_of_one_le_left (mul_nonneg hn (zero_le_one.trans hp))
        (one_le_exp (mul_nonneg (by norm_num) he)))
  have hve : v μ f j = 1 / square μ (f j) := by unfold v delta; ring
  rw [hve] at hs
  calc
    _ = log (1 / square μ (f j) / (3 * square μ id)) := by
      rw [log_div (by positivity) hq.ne', log_div one_ne_zero hr.ne',log_one]
      change -log (3 * square μ id) - log (square μ (f j)) = _
      ring
    _ ≤ _ := log_le_log (by positivity) (div_le_div_of_nonneg_right hs hq.le)

theorem centered_nonneg (P : HalfProfile L V f) (j : Fin d) :
    0 ≤ centeredGap (Stability.base L V f) V f := by
  obtain ⟨i,hi⟩ := Slack.max_exists (Nat.zero_lt_of_lt j.isLt) (Stability.base L V f) f
  have hh := Slack.stabinitial P i hi
  have ht := Δ_nonneg P i
  unfold Δ at ht
  apply nonneg_of_mul_nonneg_right _ Slack.constant_pos
  refine le_trans ?_ hh
  unfold initial
  split
  · linarith only [ht, (delta_bounds P i).1]
  exact add_nonneg ht (sq_nonneg _)

private theorem log_change {x y K E : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ K * y)
    (he : 0 ≤ E) (h : |y - x| ≤ E) : log x - log y ≤ K * E := by
  rw [← log_div hx.ne' hy.ne']
  apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hk he]

/-- Even if the slice has tiny mass, its natural length b cancels from the gap. -/
theorem sliceGap_le (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    sliceGap b (f j) ≤ 30 := by
  have hs := s_pos P j hb
  have hu := (s_bounds P j hb).2
  have hq := slice_id P j hb
  have hr := slice_f P j hb
  have hq' : 0 < 3 * square (B b (f j)) id := by nlinarith [hb.1]
  have hr' : 0 < square (B b (f j)) (f j) := by linarith
  have ha : s b (f j) ^ 2 / (3 * square (B b (f j)) id) ≤ 16 := by
    rw [div_le_iff₀ hq']
    linarith only [pow_le_pow_left₀ hs.le hu 2,hq]
  have ht : 1 / square (B b (f j)) (f j) ≤ 16 := by
    rw [div_le_iff₀ hr']; linarith
  have h1 := log_le_sub_one_of_pos (div_pos (pow_pos hs 2) hq')
  have h2 := log_le_sub_one_of_pos (div_pos zero_lt_one hr')
  rw [log_div (by positivity) hq'.ne', log_pow] at h1
  rw [log_div one_ne_zero hr'.ne',log_one] at h2
  push_cast at h1
  unfold sliceGap
  linarith only [h1,h2,ha,ht]

variable {j : Fin d}

theorem near_mass (P : HalfProfile L V f) (C : Cut L V f j b)
    (hD : Δ L V f j < 1 / 16) : 7 / 8 ≤ s b (f j) ∧ s b (f j) ≤ b :=
  ⟨by linarith only [hD,(abs_le.mp (mass_error P C)).1],(s_bounds P j C.mem).2⟩

/-- Comparison with the original centered gap, valid on both sides of Δ = 1/16. -/
theorem gap_bound (P : HalfProfile L V f) (C : Cut L V f j b)
    (hj : 3 / 4 ≤ delta (Stability.base L V f) (f j)) :
    sliceGap b (f j) ≤ centeredGap (Stability.base L V f) V f + 3300 * Δ L V f j := by
  by_cases hD : Δ L V f j < 1 / 16
  · have h0 := Δ_nonneg P j
    have hL : L ≤ 5 := (dominant_length_sharp P j hj).trans (by norm_num)
    have hb := (near_mass P C hD).1.trans (near_mass P C hD).2
    have hq : 1 ≤ 64 * square (B b (f j)) id := by
      linarith only [slice_id P j C.mem, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/8) hb 2]
    have hr := slice_f P j C.mem
    have he : |square (B b (f j)) id - square (Stability.base L V f) id| ≤ 50 * Δ L V f j := by
      apply (id_error P C).trans
      apply mul_le_mul_of_nonneg_right _ h0
      linarith only [pow_le_pow_left₀ P.len.le hL 2]
    have h1 := log_change (P.square_id j) (by linarith only [hq]) hq
      (mul_nonneg (by norm_num) h0) he
    have h2 := log_change (K := 16)
      (show 0 < square (Stability.base L V f) (f j) by linarith only [original_f P j])
      (show 0 < square (B b (f j)) (f j) by linarith only [hr])
      (by linarith only [hr]) (mul_nonneg (by norm_num) h0) (f_error P C)
    have h3 := drop_other P j
    rw [log_mul (by norm_num) (P.square_id j).ne'] at h3
    rw [sliceGap,log_mul (by norm_num) (by linarith only [hq])]
    linarith only [h0,h1,h2,h3,log_le_sub_one_of_pos (s_pos P j C.mem),
      (abs_le.mp (mass_error P C)).2]
  linarith only [not_lt.mp hD,sliceGap_le P j C.mem,centered_nonneg P j]

end Fibers.TVScalar
