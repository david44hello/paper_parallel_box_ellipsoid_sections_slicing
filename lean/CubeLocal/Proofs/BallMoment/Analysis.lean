-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

theorem V_measurable (hf : EvenLaw f) : Measurable (V f) :=
  (w_measurable hf).log.neg

theorem eq_mul_w (hf : EvenLaw f) (x : Space n) : f x = w f x * f 0 :=
  (div_mul_cancel₀ _ (peak_pos hf).ne').symm

/-- Log concavity at half scale supplies an integrable bound for both the
entropy term and a quadratic moment in the potential. -/
theorem potential_bound (hf : EvenLaw f) (x : Space n) :
    (2 + V f x)^2 * w f x ≤ 16 * w f ((1 / 2 : ℝ) • x) := by
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [show w f x = 0 by simp [w, ← hx], mul_zero]
    exact mul_nonneg (by norm_num) (w_nonneg hf _)
  have hV := V_nonneg hf x
  have hb : 2 + V f x ≤ 4 * Real.exp (V f x / 4) := by
    linarith [Real.add_one_le_exp (V f x / 4)]
  calc
    _ ≤ (4 * Real.exp (V f x / 4)) ^ 2 * w f x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (w_nonneg hf x)
    _ = 16 * w f x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (w_pos hf hx), ← exp_neg_V hf hx, Real.log_exp,
        mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (w_smul hf x (by norm_num) (by norm_num)) (by norm_num)

theorem potential_sq_integrable (hf : EvenLaw f) :
    Integrable (fun x => (2 + V f x)^2 * w f x) := by
  have hm := V_measurable hf
  have hw := w_measurable hf
  refine (((w_integrable hf).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul 16).mono'
    ((((measurable_const.add hm).pow_const (2 : ℕ)).mul hw).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (w_nonneg hf _))]
  exact potential_bound hf x

theorem Vw_integrable (hf : EvenLaw f) : Integrable (fun x => V f x * w f x) := by
  have hm := V_measurable hf
  have hw := w_measurable hf
  refine (potential_sq_integrable hf).mono' (hm.mul hw).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hv := V_nonneg hf x
  rw [Real.norm_of_nonneg (mul_nonneg hv (w_nonneg hf x))]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (V f x)]) (w_nonneg hf x)

theorem Vf_integrable (hf : EvenLaw f) : Integrable (fun x => V f x * f x) := by
  refine ((Vw_integrable hf).mul_const (f 0)).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc]
  rw [← eq_mul_w hf]

theorem Vw_mass (f : Density n) :
    (∫ x, V f x * w f x) = (∫ x, V f x * f x) * Z f := by
  simp_rw [w_eq, ← mul_assoc]
  rw [integral_mul_const]

theorem entropy_identity (hf : EvenLaw f) :
    entropy f = Real.log (Z f) + ∫ x, V f x * f x := by
  have heq : ∀ x, f x * Real.log (f x) = f x * Real.log (f 0) - V f x * f x := by
    intro x
    rcases (hf.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [V, w, Real.log_div hx.ne' (peak_pos hf).ne']
    ring
  unfold entropy
  simp_rw [heq]
  rw [integral_sub (hf.integrable.mul_const _) (Vf_integrable hf),
    integral_mul_const, hf.mass, Z, one_div, Real.log_inv]
  ring

/-- A point of positive density reaches the unit level after contraction by
1/(2+V). The bound on the unit level then controls its norm. -/
theorem norm_bound (hf : EvenLaw f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 0 < f x → ‖x‖ ≤ C * (2 + V f x) := by
  obtain ⟨R, hR⟩ := (bounded_superlevel hf (mul_pos (Real.exp_pos (-1)) (peak_pos hf))).exists_norm_le
  refine ⟨|R| + 1, by positivity, fun x hx => ?_⟩
  have hv := V_nonneg hf x
  let t := (2 + V f x)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hle : Real.exp (-1) ≤ w f (t • x) := by
    refine le_trans ?_ (w_smul hf x ht ht')
    rw [Real.rpow_def_of_pos (w_pos hf hx), Real.exp_le_exp]
    change -1 ≤ Real.log (w f x) * (2 + V f x)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    unfold V
    linarith
  have hb := hR (t • x) ((le_div_iff₀ (peak_pos hf)).mp hle)
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm, ← div_eq_mul_inv] at hb
  exact (div_le_iff₀ (by positivity : 0 < 2 + V f x)).mp
    (hb.trans ((le_abs_self R).trans (by linarith)))

theorem norm_sq_integrable (hf : EvenLaw f) :
    Integrable (fun x => ‖x‖ ^ 2 * w f x) := by
  obtain ⟨C, hC, hbound⟩ := norm_bound hf
  have hw := w_measurable hf
  refine ((potential_sq_integrable hf).const_mul (C^2)).mono'
    (((measurable_id.norm.pow_const (2 : ℕ)).mul hw).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (w_nonneg hf _)), ← mul_assoc, ← mul_pow]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [w, ← hx]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) _) (w_nonneg hf _)

theorem mixed_integrable (hf : EvenLaw f) (i j : Fin n) :
    Integrable (fun x => x i * x j * w f x) := by
  have hw := w_measurable hf
  refine (norm_sq_integrable hf).mono'
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul hw).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (w_nonneg hf x), sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
    (w_nonneg hf x)

end BallMoment
end CubeLocal
