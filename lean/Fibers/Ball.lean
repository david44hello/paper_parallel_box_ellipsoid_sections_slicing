-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Ball

open MeasureTheory

-- Proposition 4.4, final strict positivity assertion.
-- The uniform entropy and covariance formulas are substituted explicitly.

noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))

theorem volume_unitBall_eq (d : ℕ) (hd : 0 < d) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
      unitBallVolume d := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall (Fin d), ENNReal.ofReal_one,
    one_pow, one_mul, Fintype.card_fin]
  exact ENNReal.toReal_ofReal (unitBallVolume_pos d).le

theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  simp [unitBallVolume, Real.Gamma_one]

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hh : (1 : ℝ) / 2 ≠ 0 := by norm_num
  unfold unitBallVolume
  rw [Nat.cast_one, pow_one, Real.Gamma_add_one hh, Real.Gamma_one_half_eq]
  apply (div_eq_iff (mul_ne_zero hh hs.ne')).2
  ring

theorem unitBallVolume_add_two (d : ℕ) :
    unitBallVolume (d + 2) =
      (2 * Real.pi / ((d : ℝ) + 2)) * unitBallVolume d := by
  have hc : ((d + 2 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 := by
    push_cast
    ring
  have hx : 0 < (d : ℝ) / 2 + 1 := by positivity
  have hy : 0 < (d : ℝ) + 2 := by positivity
  have hπ :
      Real.pi / ((d : ℝ) / 2 + 1) =
        2 * Real.pi / ((d : ℝ) + 2) := by
    apply (div_eq_div_iff hx.ne' hy.ne').2
    ring
  unfold unitBallVolume
  rw [hc, Real.Gamma_add_one hx.ne', pow_add,
    Real.sq_sqrt Real.pi_pos.le,
    mul_comm (Real.sqrt Real.pi ^ d) Real.pi,
    ← div_mul_div_comm, hπ]

-- A quadratic strengthening of Bernoulli's inequality for n = d + 2.

theorem sq_le_one_add_pow (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1 + ((d : ℝ) + 2) * x / 2) ^ 2 ≤ (1 + x) ^ (d + 2) := by
  induction d with
  | zero =>
      rw [Nat.cast_zero, Nat.zero_add]
      exact le_of_eq (by ring)
  | succ d ih =>
      rw [Nat.cast_succ, Nat.succ_add, pow_succ (1 + x) (d + 2)]
      refine le_trans ?_
        (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by positivity))
      have he :
          (1 + ((d : ℝ) + 2) * x / 2) ^ 2 * (1 + x) =
            (1 + ((d : ℝ) + 1 + 2) * x / 2) ^ 2 +
              (2 * (d : ℝ) + 3 + ((d : ℝ) + 2) ^ 2 * x) * x ^ 2 / 4 := by
        ring
      rw [he]
      exact le_add_of_nonneg_right (by positivity)

theorem four_le_one_add_div_pow (d : ℕ) :
    (4 : ℝ) ≤ (1 + 2 / ((d : ℝ) + 2)) ^ (d + 2) := by
  have hd : 0 < (d : ℝ) + 2 := by positivity
  have hc : ((d : ℝ) + 2) * (2 / ((d : ℝ) + 2)) = 2 := by
    field_simp
  calc
    (4 : ℝ) =
        (1 + ((d : ℝ) + 2) * (2 / ((d : ℝ) + 2)) / 2) ^ 2 := by
          rw [hc]
          norm_num
    _ ≤ (1 + 2 / ((d : ℝ) + 2)) ^ (d + 2) :=
      sq_le_one_add_pow d _ (by positivity)

-- This factor is the exponential of the entropy gap.

noncomputable def gapFactor (d : ℕ) : ℝ :=
  unitBallVolume d ^ 2 * (((d : ℝ) + 2) / 12) ^ d

theorem gapFactor_pos (d : ℕ) : 0 < gapFactor d := by
  unfold gapFactor
  exact mul_pos (pow_pos (unitBallVolume_pos d) 2)
    (pow_pos (by positivity) d)

theorem gapFactor_zero : gapFactor 0 = 1 := by
  norm_num [gapFactor, unitBallVolume_zero]

theorem gapFactor_one : gapFactor 1 = 1 := by
  norm_num [gapFactor, unitBallVolume_one]

theorem gapFactor_add_two (d : ℕ) :
    gapFactor (d + 2) =
      gapFactor d *
        ((Real.pi / 6) ^ 2 *
          (1 + 2 / ((d : ℝ) + 2)) ^ (d + 2)) := by
  have hd : 0 < (d : ℝ) + 2 := by positivity
  have hscale :
      (((d + 2 : ℕ) : ℝ) + 2) / 12 =
        (((d : ℝ) + 2) / 12) * (1 + 2 / ((d : ℝ) + 2)) := by
    push_cast
    field_simp
  have hcancel :
      (2 * Real.pi / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / 12) =
        Real.pi / 6 := by
    field_simp
    ring
  unfold gapFactor
  rw [unitBallVolume_add_two, hscale, mul_pow _ _ (d + 2),
    pow_add _ d 2, ← hcancel]
  ring

theorem gapFactor_multiplier_gt_one (d : ℕ) :
    1 < (Real.pi / 6) ^ 2 *
      (1 + 2 / ((d : ℝ) + 2)) ^ (d + 2) := by
  have hπ : 1 < (Real.pi / 6) ^ 2 * 4 := by
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  exact hπ.trans_le
    (mul_le_mul_of_nonneg_left (four_le_one_add_div_pow d)
      (sq_nonneg (Real.pi / 6)))

theorem gapFactor_lt_add_two (d : ℕ) :
    gapFactor d < gapFactor (d + 2) := by
  rw [gapFactor_add_two]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (gapFactor_multiplier_gt_one d)
      (gapFactor_pos d)

theorem one_le_gapFactor : ∀ d : ℕ, 1 ≤ gapFactor d
  | 0 => le_of_eq gapFactor_zero.symm
  | 1 => le_of_eq gapFactor_one.symm
  | d + 2 => (one_le_gapFactor d).trans (gapFactor_lt_add_two d).le

theorem one_lt_gapFactor {d : ℕ} (hd : 2 ≤ d) :
    1 < gapFactor d := by
  have h := (one_le_gapFactor (d - 2)).trans_lt
    (gapFactor_lt_add_two (d - 2))
  rwa [Nat.sub_add_cancel hd] at h

theorem unitBallVolume_sq_strict {d : ℕ} (hd : 2 ≤ d) :
    (12 / ((d : ℝ) + 2)) ^ d < unitBallVolume d ^ 2 := by
  have h := one_lt_gapFactor hd
  unfold gapFactor at h
  have hp : 0 < (((d : ℝ) + 2) / 12) ^ d := by positivity
  have hi :
      (12 / ((d : ℝ) + 2)) ^ d =
        1 / (((d : ℝ) + 2) / 12) ^ d := by
    rw [one_div, ← inv_pow, inv_div]
  rw [hi]
  exact (div_lt_iff₀ hp).2 h

-- The covariance is ((d + 2)⁻¹) times the identity.

theorem unitBall_cov_det (d : ℕ) :
    Matrix.det
      (((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        ((d : ℝ) + 2)⁻¹ ^ d := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

noncomputable def ballGap (d : ℕ) : ℝ :=
  2 * Real.log (unitBallVolume d) -
    (d : ℝ) * Real.log 12 -
    Real.log (((d : ℝ) + 2)⁻¹ ^ d)

theorem ballGap_eq_log_gapFactor (d : ℕ) :
    ballGap d = Real.log (gapFactor d) := by
  have hv : unitBallVolume d ^ 2 ≠ 0 :=
    pow_ne_zero 2 (unitBallVolume_pos d).ne'
  have hs : (((d : ℝ) + 2) / 12) ^ d ≠ 0 := by positivity
  have hd : (d : ℝ) + 2 ≠ 0 := by positivity
  have ht : (12 : ℝ) ≠ 0 := by norm_num
  unfold ballGap gapFactor
  rw [Real.log_mul hv hs, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_inv, Real.log_div hd ht]
  push_cast
  ring

theorem ballGap_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ballGap d := by
  rw [ballGap_eq_log_gapFactor]
  exact Real.log_pos (one_lt_gapFactor hd)

theorem uniformBall_gap_eq (d : ℕ) (hd : 0 < d) :
    2 * Real.log
        ((volume (Metric.closedBall
          (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) -
      (d : ℝ) * Real.log 12 -
      Real.log (Matrix.det
        (((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ballGap d := by
  rw [volume_unitBall_eq d hd, unitBall_cov_det]
  rfl

theorem uniformBall_gap_pos {d : ℕ} (hd : 2 ≤ d) :
    0 <
      2 * Real.log
          ((volume (Metric.closedBall
            (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) -
        (d : ℝ) * Real.log 12 -
        Real.log (Matrix.det
          (((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [uniformBall_gap_eq d (by omega)]
  exact ballGap_pos hd

theorem gap_pos_of_uniformBall_formulas
    {d : ℕ} (hd : 2 ≤ d)
    {H : ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hH : H = Real.log
      ((volume (Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal))
    (hC : C = ((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    0 < 2 * H - (d : ℝ) * Real.log 12 - Real.log C.det := by
  rw [hH, hC]
  exact uniformBall_gap_pos hd

theorem prop44_strict {d : ℕ} (hd : 2 ≤ d)
    {G : ℝ} (hG : ballGap d ≤ G) : 0 < G :=
  (ballGap_pos hd).trans_le hG

end Fibers.Ball
