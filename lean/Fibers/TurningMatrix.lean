-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.EllipsoidGeometry

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix MatrixOrder
namespace Fibers.Turning
open Ellipsoid

def A : Mat 2 := !![2,0;0,1]
def B : Mat 2 := !![2,1;1,2]
def M (t : ℝ) : Mat 2 := 1 - (1/8:ℝ) • (t • A + t^2 • B)
def q (t : ℝ) (u : Vec 2) := u ⬝ᵥ (M t *ᵥ u)

theorem zero : M 0 = 1 := by simp [M]

theorem form (t : ℝ) (u : Vec 2) :
    q t u = u ⬝ᵥ u - (t*(2*(u 0)^2 + (u 1)^2) +
      t^2*((u 0)^2 + (u 1)^2 + (u 0 + u 1)^2))/8 := by
  simp [q,M,A,B,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Matrix.one_apply]
  ring

theorem lower (u : Vec 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (3/8:ℝ) * (u ⬝ᵥ u) ≤ q t u := by
  rw [form]
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h₁ := mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ 2*(u 0)^2 + (u 1)^2)
  have h₂ := mul_le_mul_of_nonneg_right ht2
    (by positivity : 0 ≤ (u 0)^2 + (u 1)^2 + (u 0 + u 1)^2)
  simp only [dotProduct,Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 - u 1),sq_nonneg (u 1)]

theorem antitone (u : Vec 2) : AntitoneOn (fun t => q t u) (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  simp only [form]
  gcongr

theorem concave (u : Vec 2) : ConcaveOn ℝ univ (fun x : ℝ => q |x| u) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hs : (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)),
      congrArg (fun c => c*(a*x^2+b*y^2)) hab]
  have ht : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  simp only [smul_eq_mul,form,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(u 0)^2 + (u 1)^2),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (u 0)^2 + (u 1)^2 + (u 0 + u 1)^2),
    congrArg (fun c => c*(u ⬝ᵥ u)) hab]

theorem symmetric (t : ℝ) : (M t).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M,A,B]

theorem positive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (M t).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (symmetric t) fun u hu => ?_
  have h : 0 < u ⬝ᵥ u := (dot_nn u).lt_of_ne fun e => hu (dotProduct_self_eq_zero.mp e.symm)
  rw [star_trivial]
  exact (mul_pos (by norm_num : (0:ℝ) < 3/8) h).trans_le (lower u ht)

theorem frame {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∃ P : Frame 2, shape P = M t := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (positive ht).posSemidef.nonneg
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hS
  have hd := (positive ht).det_pos
  rw [hS,det_mul,det_transpose] at hd
  have hu : IsUnit S :=
    (isUnit_iff_isUnit_det _).mpr (left_ne_zero_of_mul hd.ne').isUnit
  have hi : Function.Injective S.mulVecLin := Matrix.mulVec_injective_of_isUnit hu
  let P := LinearEquiv.ofBijective S.mulVecLin ⟨hi,LinearMap.surjective_of_injective hi⟩
  have hm : LogConcaveEntropy278.Affine.mat P = S := by
    change LinearMap.toMatrix' S.mulVecLin = _
    exact Matrix.toMatrix'_mulVecLin S
  exact ⟨P,by rw [shape,hm,hS]⟩

theorem noncommute : A * B ≠ B * A := by
  intro he
  have h := congrArg (fun C : Mat 2 => C 0 1) he
  norm_num [A,B,mul_apply,Fin.sum_univ_two] at h

theorem not_simultaneous : ¬ ∃ C : Mat 2, C.det ≠ 0 ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ f : Vec 2, Cᵀ * M t * C = diagonal f := by
  rintro ⟨C,hC,h⟩
  obtain ⟨u,hu⟩ := h 0 (by norm_num)
  obtain ⟨v,hv⟩ := h 1 (by norm_num)
  obtain ⟨w,hw⟩ := h (1/2) (by norm_num)
  rw [zero,mul_one] at hu
  have h₁ := Matrix.mul_nonsing_inv C hC.isUnit
  have h₂ := Matrix.nonsing_inv_mul Cᵀ (by rw [det_transpose]; exact hC.isUnit)
  have h₃ : C * (Cᵀ * C)⁻¹ * Cᵀ = 1 := by
    rw [Matrix.mul_inv_rev,← Matrix.mul_assoc,h₁, Matrix.one_mul,h₂]
  have he : (Cᵀ * M 1 * C) * (Cᵀ * C)⁻¹ * (Cᵀ * M (1/2) * C) =
      (Cᵀ * M (1/2) * C) * (Cᵀ * C)⁻¹ * (Cᵀ * M 1 * C) := by
    rw [hu,hv,hw,Matrix.inv_diagonal]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have exchange (X Y : Mat 2) :
      (Cᵀ * X * C) * (Cᵀ * C)⁻¹ * (Cᵀ * Y * C) = Cᵀ * (X*Y) * C := by
    calc
      _ = Cᵀ * X * (C * (Cᵀ*C)⁻¹ * Cᵀ) * Y * C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₃,Matrix.mul_one,Matrix.mul_assoc Cᵀ X Y]
  rw [exchange,exchange] at he
  have hcomm := congrArg (fun X => (Cᵀ)⁻¹ * X * C⁻¹) he
  simp only [← Matrix.mul_assoc,h₂,Matrix.one_mul] at hcomm
  rw [Matrix.mul_assoc,Matrix.mul_assoc (M (1/2)*M 1),h₁] at hcomm
  have h01 := congrArg (fun X : Mat 2 => X 0 1) hcomm
  norm_num [M,A,B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] at h01

end Fibers.Turning
