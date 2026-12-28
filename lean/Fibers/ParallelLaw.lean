-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import LogConcaveEntropy278.Box
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open LogConcaveEntropy278

variable {d : ℕ}

/-- Normalized density on the unit cube, used also for the singleton blocks. -/
def rho (d : ℕ) : Vec d → ℝ := (cube d).indicator (fun _ => ((2:ℝ)^d)⁻¹)

theorem rho_mass (d : ℕ) : (∫ x, rho d x) = 1 := by
  change (∫ x, (Cube.box d 1).indicator (fun _ => ((2:ℝ)^d)⁻¹) x) = 1
  rw [Cube.box_mass, max_eq_left zero_le_one, mul_one, mul_inv_cancel₀ (by positivity)]

theorem rho_log (d : ℕ) :
    (fun x => rho d x * Real.log (rho d x)) = fun x => rho d x * Real.log ((2:ℝ)^d)⁻¹ := by
  funext x
  by_cases hx : x ∈ cube d <;> simp [rho, hx]

theorem rho_law (d : ℕ) : Law volume (rho d) := by
  have hi : Integrable (rho d) := Integrable.of_integral_ne_zero (by rw [rho_mass]; norm_num)
  refine ⟨indicator_nonneg (fun _ _ => by positivity), hi, rho_mass d, ?_⟩
  rw [rho_log]
  exact hi.mul_const _

theorem rho_mean (d : ℕ) : Affine.mean (rho d) = 0 := by
  funext i
  exact Cube.box_first 1 ((2:ℝ)^d)⁻¹ i

theorem rho_second (i j : Fin d) :
    (∫ x, x i * x j * rho d x) = if i = j then (1:ℝ)/3 else 0 := by
  change (∫ x, x i * x j * (Cube.box d 1).indicator (fun _ => ((2:ℝ)^d)⁻¹) x) = _
  rw [Cube.box_second, max_eq_left zero_le_one, mul_one, mul_inv_cancel₀ (by positivity),
    mul_one, one_pow]

theorem rho_cov (d : ℕ) : Affine.cov (rho d) = Matrix.diagonal (fun _ => (1:ℝ)/3) := by
  ext i j
  rw [Affine.cov, Matrix.of_apply, Matrix.diagonal_apply, rho_mean]
  simpa only [sub_zero] using rho_second i j

theorem rho_finite (d : ℕ) : FiniteLaw (rho d) := by
  refine ⟨rho_law d, ?_, ?_⟩
  · intro i
    apply Integrable.of_integral_ne_zero
    simp_rw [sq]
    rw [rho_second, ite_eq_left rfl]
    norm_num
  · rw [rho_cov]
    exact Matrix.PosDef.diagonal fun _ => by norm_num

theorem rho_gap (d : ℕ) : G (rho d) = 0 := by
  have he : entropy volume (rho d) = d * Real.log 2 := by
    rw [entropy, rho_log, integral_mul_const, rho_mass, one_mul, Real.log_inv, Real.log_pow,
      neg_neg]
  have hl : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [G, he, rho_cov, gap, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, hl]
  ring

theorem finite_transform (T : Vec d ≃ₗ[ℝ] Vec d) {f : Vec d → ℝ} (h : FiniteLaw f) :
    FiniteLaw (Affine.transform T 0 f) ∧ G (Affine.transform T 0 f) = G f := by
  obtain ⟨hf, hm, hd⟩ := h
  refine ⟨⟨Affine.law_transform T 0 hf, Affine.finiteSecondMoments_transform T 0 hf hm, ?_⟩,
    Affine.gap_transform T 0 hf hm hd.det_pos.ne'⟩
  rw [Affine.cov_transform T 0 hf hm]
  have hu : IsUnit (Affine.mat T) := by
    rw [Matrix.isUnit_iff_isUnit_det, Affine.mat_det]
    exact (Affine.det_ne_zero T).isUnit
  simpa using hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

theorem finite_congr {f g : Vec d → ℝ} (hf : FiniteLaw f) (hg : ∀ x, 0 ≤ g x)
    (he : g =ᵐ[volume] f) : FiniteLaw g ∧ G g = G f := by
  have hl : (fun x => g x * Real.log (g x)) =ᵐ[volume] fun x => f x * Real.log (f x) :=
    he.mono fun _ hx => by simp only [hx]
  have hm : Affine.mean g = Affine.mean f := by
    funext i
    exact integral_congr_ae (he.mono fun x hx => by change x i * g x = x i * f x; rw [hx])
  have hc : Affine.cov g = Affine.cov f := by
    ext i j
    rw [Affine.cov, Affine.cov, Matrix.of_apply, Matrix.of_apply, hm]
    exact integral_congr_ae (he.mono fun _ hx => by simp only [hx])
  refine ⟨⟨⟨hg, hf.1.integrable.congr he.symm, (integral_congr_ae he).trans hf.1.mass,
    hf.1.logInt.congr hl.symm⟩, ?_, hc.symm ▸ hf.2.2⟩, ?_⟩
  · intro i
    exact (hf.2.1 i).congr (he.symm.mono fun _ hx => by simp only [hx])
  · rw [G, G, entropy, entropy, hc, integral_congr_ae hl]

/-- Normalize after the affine change of variables. Both the Jacobian and an
arbitrary nonzero scalar in the raw density cancel, even at a zero integral. -/
theorem normalize_affine {w g : Vec d → ℝ} (T : Vec d ≃ₗ[ℝ] Vec d)
    {r : ℝ} (hr : r ≠ 0) (he : ∀ᵐ y, w y = r * g (T.symm y)) :
    Fibers.normalize w =ᵐ[volume] Affine.transform T 0 (Fibers.normalize g) := by
  let D := |(T : Vec d →ₗ[ℝ] Vec d).det|
  have hD : D ≠ 0 := Affine.abs_det_ne_zero T
  have hm : w =ᵐ[volume] fun y => (r * D) * Affine.transform T 0 g y := by
    filter_upwards [he] with y hy
    rw [hy, Affine.transform, sub_zero]
    change _ = r * D * (g (T.symm y) / D)
    field_simp
  have hi : (∫ y, w y) = (r * D) * (∫ y, g y) := by
    rw [integral_congr_ae hm, integral_const_mul, Affine.integral_transform]
  filter_upwards [he] with y hy
  rw [Fibers.normalize, hi, hy, Affine.transform, sub_zero, Fibers.normalize]
  change r * g (T.symm y) / (r * D * _) = _ / D
  rw [mul_assoc, mul_div_mul_left _ _ hr, mul_comm D, div_mul_eq_div_div]

theorem transfer {w g : Vec d → ℝ} (T : Vec d ≃ₗ[ℝ] Vec d)
    {r : ℝ} (hr : r ≠ 0) (he : ∀ᵐ y, w y = r * g (T.symm y))
    (hw : ∀ x, 0 ≤ w x) (hg : FiniteLaw (Fibers.normalize g)) :
    FiniteLaw (Fibers.normalize w) ∧ G (Fibers.normalize w) = G (Fibers.normalize g) := by
  obtain ⟨ht, ht'⟩ := finite_transform T hg
  obtain ⟨hf, hf'⟩ := finite_congr ht
    (fun x => div_nonneg (hw x) (integral_nonneg hw)) (normalize_affine T hr he)
  exact ⟨hf, hf'.trans ht'⟩

theorem rho_normalize (d : ℕ) : Fibers.normalize (rho d) = rho d := by
  funext y
  rw [Fibers.normalize, rho_mass, div_one]

end Fibers.Parallel
