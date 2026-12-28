-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Moments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

open scoped Matrix

/-- Integrability of the entries in the shared covariance matrix. -/
theorem cov_integrable (hf : EvenLaw f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) := by
  refine ((mixed_integrable hf i j).mul_const (f 0)).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, ← eq_mul_w hf]

theorem quadratic_form (hf : EvenLaw f) (v : Space n) :
    Integrable (fun x => (v ⬝ᵥ x)^2 * f x) ∧
      (∫ x, (v ⬝ᵥ x)^2 * f x) = v ⬝ᵥ (cov f *ᵥ v) := by
  let g := fun i j (x : Space n) => v i * (x i * x j * f x) * v j
  have hi : ∀ i j, Integrable (g i j) :=
    fun i j => ((cov_integrable hf i j).const_mul (v i)).mul_const (v j)
  have hi' : ∀ i, Integrable (fun x => ∑ j, g i j x) :=
    fun i => integrable_finsetSum _ fun j _ => hi i j
  have heq : ∀ x, (v ⬝ᵥ x)^2 * f x = ∑ i, ∑ j, g i j x := by
    intro x
    rw [sq, dotProduct, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    ring
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  simp only [dotProduct, Matrix.mulVec, cov, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  simp only [g, integral_mul_const, integral_const_mul]
  simp only [mul_assoc]

/-- A nonzero linear functional vanishes only on a Haar-null hyperplane. -/
theorem dot_ne_zero_ae {v : Space n} (hv : v ≠ 0) : ∀ᵐ x ∂volume, v ⬝ᵥ x ≠ 0 := by
  let A : Space n →ₗ[ℝ] ℝ :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => dotProduct_smul _ _ _ }
  have hk : LinearMap.ker A ≠ ⊤ := by
    intro h
    have hv' : v ∈ LinearMap.ker A := h.symm ▸ Submodule.mem_top
    exact hv (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hv'))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_submodule volume _ hk

theorem cov_posDef (hf : EvenLaw f) : (cov f).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    simp [cov, mul_comm]
  intro v hv
  rw [show star v = v by ext; simp, ← (quadratic_form hf v).2]
  have hnn : 0 ≤ (fun x => (v ⬝ᵥ x)^2 * f x) :=
    fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x)
  refine lt_of_le_of_ne' (integral_nonneg hnn) fun h => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn (quadratic_form hf v).1).mp h
  have hf0 : f =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hae, dot_ne_zero_ae hv] with x hx hx'
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hx')
  have hm := hf.mass
  rw [integral_congr_ae hf0, integral_zero] at hm
  exact zero_ne_one hm

theorem det_pos (hf : EvenLaw f) : 0 < (cov f).det := (cov_posDef hf).det_pos

theorem cov_unif_entry (hf : EvenLaw f) (i j : Fin n) :
    cov (unif (L f)) i j = (∫ x in L f, x i * x j) * (vol (L f))⁻¹ := by
  have heq : ∀ x : Space n, x i * x j * unif (L f) x =
      (L f).indicator (fun y => y i * y j * (vol (L f))⁻¹) x := by
    intro x
    by_cases hx : x ∈ L f <;> simp [unif, hx]
  simp only [cov, Matrix.of_apply, heq, integral_indicator (measurableSet hf), integral_mul_const]

/-- Covariance identity from Lemma 5.1. -/
theorem covariance (hn : 0 < n) (hf : EvenLaw f) :
    cov f = (vol (L f) / Z f) • cov (unif (L f)) := by
  have hv := (body hn hf).vol_pos
  have hz := Z_pos hf
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, cov_unif_entry hf, second_moment hf]
  simp only [cov, Matrix.of_apply, w_eq, ← mul_assoc, integral_mul_const]
  field_simp

theorem log_det (hn : 0 < n) (hf : EvenLaw f) :
    Real.log (cov f).det =
      (n : ℝ) * Real.log (vol (L f) / Z f) + Real.log (cov (unif (L f))).det := by
  have hr := div_pos (body hn hf).vol_pos (Z_pos hf)
  rw [covariance hn hf, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (pow_ne_zero n hr.ne') (det_pos (body hn hf).evenLaw).ne', Real.log_pow]

theorem gap_identity (hn : 0 < n) (hf : EvenLaw f) :
    gap f = gap (unif (L f)) + 2 * (∫ x, V f x * f x) -
      ((n : ℝ) + 2) * Real.log (vol (L f) / Z f) := by
  unfold gap
  rw [log_det hn hf, entropy_identity hf, (body hn hf).entropy,
    Real.log_div (body hn hf).vol_pos.ne' (Z_pos hf).ne']
  ring

end BallMoment
end CubeLocal
