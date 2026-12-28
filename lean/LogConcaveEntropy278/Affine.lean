-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Definitions

@[expose] public section
noncomputable section

open MeasureTheory

namespace LogConcaveEntropy278
namespace Affine

/-! # Affine changes of variables for probability densities

The map is `x ↦ A x + b`. Entropy requires only the assumptions in `Law`.
For covariance we use finite second moments and subtract the actual mean.
-/

variable {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (b : Vec n) {f : Vec n → ℝ}

/-- Matrix of the linear part in the standard basis. -/
def mat : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (A : Vec n →ₗ[ℝ] Vec n)

@[simp]
theorem mat_refl (n : ℕ) : mat (LinearEquiv.refl ℝ (Vec n)) = 1 :=
  LinearMap.toMatrix'_id

@[simp]
theorem mat_det : (mat A).det = (A : Vec n →ₗ[ℝ] Vec n).det :=
  LinearMap.det_toMatrix' (A : Vec n →ₗ[ℝ] Vec n)

theorem mat_apply (x : Vec n) (i : Fin n) :
    A x i = ∑ k, mat A i k * x k := by
  have h : (mat A).mulVecLin = (A : Vec n →ₗ[ℝ] Vec n) :=
    LinearMap.mulVecLin_toMatrix' (A : Vec n →ₗ[ℝ] Vec n)
  have hx : (mat A).mulVec x = A x := congrArg (fun L : Vec n →ₗ[ℝ] Vec n => L x) h
  rw [← hx]
  simp [Matrix.mulVec, dotProduct]

theorem det_ne_zero : (A : Vec n →ₗ[ℝ] Vec n).det ≠ 0 :=
  A.isUnit_det'.ne_zero

theorem abs_det_ne_zero : |(A : Vec n →ₗ[ℝ] Vec n).det| ≠ 0 :=
  (abs_pos.mpr (det_ne_zero A)).ne'

/-- Inverse change of variables, as a measurable equivalence. -/
def inverse : Vec n ≃ᵐ Vec n :=
  (MeasurableEquiv.addRight (-b)).trans
    A.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem inverse_apply (y : Vec n) : inverse A b y = A.symm (y - b) := by
  rw [sub_eq_add_neg]
  rfl

theorem map_inverse_volume :
    Measure.map (inverse A b) volume =
      ENNReal.ofReal |(A : Vec n →ₗ[ℝ] Vec n).det| • volume := by
  have he : ⇑(inverse A b) = (A.symm : Vec n →ₗ[ℝ] Vec n) ∘ (fun y => y + -b) := rfl
  have hm : Measurable (A.symm : Vec n →ₗ[ℝ] Vec n) :=
    A.symm.toContinuousLinearEquiv.continuous.measurable
  rw [he, ← Measure.map_map hm (measurePreserving_add_right volume (-b)).measurable,
    (measurePreserving_add_right volume (-b)).map_eq,
    Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_ne_zero A.symm),
    A.det_coe_symm, inv_inv]

/-- Density of the image under `x ↦ A x + b`. -/
def transform (f : Vec n → ℝ) : Vec n → ℝ :=
  fun y => f (A.symm (y - b)) / |(A : Vec n →ₗ[ℝ] Vec n).det|

/-- The identity linear part gives the usual translated density. -/
@[simp]
theorem transform_refl (f : Vec n → ℝ) :
    transform (LinearEquiv.refl ℝ (Vec n)) b f = fun y => f (y - b) := by
  funext y
  simp [transform]

theorem integral_transform (f : Vec n → ℝ) :
    (∫ y, transform A b f y) = ∫ x, f x := by
  simp only [transform, ← inverse_apply]
  rw [integral_div, ← integral_map_equiv (inverse A b), map_inverse_volume,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    mul_div_cancel_left₀ _ (abs_det_ne_zero A)]

theorem integrable_transform_iff (f : Vec n → ℝ) :
    Integrable (transform A b f) ↔ Integrable f := by
  change Integrable (fun y => f (A.symm (y - b)) * |(A : Vec n →ₗ[ℝ] Vec n).det|⁻¹) ↔ _
  rw [integrable_mul_const_iff (inv_ne_zero (abs_det_ne_zero A)).isUnit]
  simp only [← inverse_apply]
  change Integrable (f ∘ inverse A b) ↔ _
  rw [← integrable_map_equiv, map_inverse_volume]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr (abs_pos.mpr (det_ne_zero A))).ne'
    ENNReal.ofReal_ne_top

/-- Pulling a test function back through the affine map commutes with weighting the density. -/
theorem mul_transform (f g : Vec n → ℝ) :
    (fun y => g y * transform A b f y) = transform A b (fun x => g (A x + b) * f x) := by
  funext y
  simp only [transform, A.apply_symm_apply, sub_add_cancel, mul_div_assoc]

theorem integral_mul_transform (f g : Vec n → ℝ) :
    (∫ y, g y * transform A b f y) = ∫ x, g (A x + b) * f x := by
  rw [mul_transform, integral_transform]

theorem integrable_mul_transform_iff (f g : Vec n → ℝ) :
    Integrable (fun y => g y * transform A b f y) ↔
      Integrable (fun x => g (A x + b) * f x) := by
  rw [mul_transform, integrable_transform_iff]

/-- This identity also holds at zeros of the original density. -/
theorem mul_log_transform (f : Vec n → ℝ) :
    (fun y => transform A b f y * Real.log (transform A b f y)) =
      transform A b (fun x =>
        f x * Real.log (f x) - f x * Real.log |(A : Vec n →ₗ[ℝ] Vec n).det|) := by
  funext y
  simp only [transform]
  by_cases h : f (A.symm (y - b)) = 0
  · rw [h]
    simp
  · rw [Real.log_div h (abs_det_ne_zero A)]
    ring

theorem law_transform (hf : Law volume f) : Law volume (transform A b f) where
  nonneg y := div_nonneg (hf.nonneg _) (abs_nonneg _)
  integrable := (integrable_transform_iff A b f).mpr hf.integrable
  mass := (integral_transform A b f).trans hf.mass
  logInt := by
    rw [mul_log_transform, integrable_transform_iff]
    exact hf.logInt.sub (hf.integrable.mul_const _)

/-- Differential entropy shifts by the logarithm of the absolute Jacobian. -/
theorem entropy_transform (hf : Law volume f) :
    entropy volume (transform A b f) =
      entropy volume f + Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| := by
  unfold entropy
  rw [mul_log_transform, integral_transform, integral_sub hf.logInt (hf.integrable.mul_const _),
    integral_mul_const, hf.mass]
  ring

theorem setIntegral_transform (f : Vec n → ℝ) {s : Set (Vec n)} (hs : MeasurableSet s) :
    (∫ y in s, transform A b f y) = ∫ x in (fun x => A x + b) ⁻¹' s, f x := by
  have hm : Measurable (fun x => A x + b) :=
    A.toContinuousLinearEquiv.continuous.measurable.add_const b
  have he : s.indicator (transform A b f) =
      transform A b (((fun x => A x + b) ⁻¹' s).indicator f) := by
    funext y
    have hy : A.symm (y - b) ∈ (fun x => A x + b) ⁻¹' s ↔ y ∈ s := by
      rw [Set.mem_preimage, A.apply_symm_apply, sub_add_cancel]
    by_cases h : y ∈ s
    · rw [Set.indicator_of_mem h, transform, transform, Set.indicator_of_mem (hy.mpr h)]
    · rw [Set.indicator_of_notMem h, transform, Set.indicator_of_notMem (mt hy.mp h), zero_div]
  rw [← integral_indicator hs, ← integral_indicator (hm hs), he, integral_transform]

/-- The transformed density represents the pushforward measure. -/
theorem map_withDensity (hf : Law volume f) :
    Measure.map (fun x => A x + b) (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      volume.withDensity (fun y => ENNReal.ofReal (transform A b f y)) := by
  have hm : Measurable (fun x => A x + b) :=
    A.toContinuousLinearEquiv.continuous.measurable.add_const b
  have hg := law_transform A b hf
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Filter.Eventually.of_forall hf.nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn
      (Filter.Eventually.of_forall hg.nonneg),
    setIntegral_transform A b f hs]

/-! ## Centered moments -/

theorem integrable_coord (hf : Law volume f) (hm : FiniteSecondMoments f) (i : Fin n) :
    Integrable (fun x => x i * f x) := by
  refine ((hm i).add hf.integrable).mono'
    ((continuous_apply i).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  have h : |x i| ≤ x i ^ 2 + 1 := by
    nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i), abs_nonneg (x i)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (hf.nonneg x)

theorem integrable_coord_mul (hf : Law volume f) (hm : FiniteSecondMoments f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) := by
  have hc : Continuous (fun x : Vec n => x i * x j) := by fun_prop
  refine ((hm i).add (hm j)).mono'
    (hc.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  have h : |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
    have h' := two_mul_le_add_sq |x i| |x j|
    rw [sq_abs, sq_abs] at h'
    nlinarith [mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right h (hf.nonneg x)

theorem integrable_shifted_mul (hf : Law volume f) (hm : FiniteSecondMoments f)
    (c : Vec n) (i j : Fin n) :
    Integrable (fun x => (x - c) i * (x - c) j * f x) := by
  have h := (((integrable_coord_mul hf hm i j).sub
    ((integrable_coord hf hm i).const_mul (c j))).sub
    ((integrable_coord hf hm j).const_mul (c i))).add (hf.integrable.const_mul (c i * c j))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The full affine map acts on the mean. -/
theorem mean_transform (hf : Law volume f) (hm : FiniteSecondMoments f) :
    mean (transform A b f) = A (mean f) + b := by
  funext i
  change (∫ y, y i * transform A b f y) = A (mean f) i + b i
  rw [integral_mul_transform A b f (fun y => y i), mat_apply]
  have he : (fun x => (A x + b) i * f x) =
      fun x => (∑ k, mat A i k * (x k * f x)) + b i * f x := by
    funext x
    simp only [Pi.add_apply, mat_apply, add_mul, Finset.sum_mul, mul_assoc]
  have hi := fun k (_ : k ∈ Finset.univ) => (integrable_coord hf hm k).const_mul (mat A i k)
  rw [he, integral_add (integrable_finsetSum _ hi) (hf.integrable.const_mul _),
    integral_finsetSum _ hi, integral_const_mul, hf.mass, mul_one]
  simp only [integral_const_mul, mean]

/-- Centering cancels the entire translation. -/
theorem centered_transform (hf : Law volume f) (hm : FiniteSecondMoments f) (x : Vec n) :
    A x + b - mean (transform A b f) = A (x - mean f) := by
  rw [mean_transform A b hf hm, add_sub_add_right_eq_sub, map_sub]

private theorem weighted_product (f : Vec n → ℝ) (c : Vec n) (i j : Fin n) :
    (fun x => A (x - c) i * A (x - c) j * f x) =
      fun x => ∑ k, ∑ l, (mat A i k * mat A j l) * ((x - c) k * (x - c) l * f x) := by
  funext x
  simp_rw [mat_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Affine images retain finite second moments. -/
theorem finiteSecondMoments_transform (hf : Law volume f) (hm : FiniteSecondMoments f) :
    FiniteSecondMoments (transform A b f) := by
  intro i
  rw [integrable_mul_transform_iff A b f (fun y => y i ^ 2)]
  have he : ∀ x, A x + b = A (x - A.symm (-b)) := by
    intro x
    rw [map_sub, A.apply_symm_apply, sub_neg_eq_add]
  simp_rw [he, sq]
  rw [weighted_product]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_shifted_mul hf hm _ k l).const_mul _

/-- Centered covariance transforms by congruence with the linear part. -/
theorem cov_transform (hf : Law volume f) (hm : FiniteSecondMoments f) :
    cov (transform A b f) = mat A * cov f * (mat A).transpose := by
  ext i j
  simp only [cov, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_mul_transform A b f (fun y =>
    (y - mean (transform A b f)) i * (y - mean (transform A b f)) j)]
  simp_rw [centered_transform A b hf hm]
  have hi := integrable_shifted_mul hf hm (mean f)
  rw [weighted_product, integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (hi k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hi _ l).const_mul _, integral_const_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem det_cov_transform (hf : Law volume f) (hm : FiniteSecondMoments f) :
    (cov (transform A b f)).det = (A : Vec n →ₗ[ℝ] Vec n).det ^ 2 * (cov f).det := by
  rw [cov_transform A b hf hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mat_det]
  ring

/-- The entropy gap is invariant under every invertible affine change of variables. -/
theorem gap_transform (hf : Law volume f) (hm : FiniteSecondMoments f)
    (hd : (cov f).det ≠ 0) :
    gap (entropy volume (transform A b f)) (cov (transform A b f)) =
      gap (entropy volume f) (cov f) := by
  unfold gap
  rw [entropy_transform A b hf, det_cov_transform A b hf hm,
    Real.log_mul (pow_ne_zero 2 (det_ne_zero A)) hd, Real.log_pow, Real.log_abs]
  ring

end Affine
end LogConcaveEntropy278
