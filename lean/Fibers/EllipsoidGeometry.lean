-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open LogConcaveEntropy278.Affine (mat)
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

abbrev Frame (n : ℕ) := Vec n ≃ₗ[ℝ] Vec n

/-- The matrix depends only on the image of the ball. The chosen frame need
not vary continuously with height. -/
def shape (A : Frame n) : Mat n := mat A * (mat A)ᵀ

def disk (A : Frame n) := A '' ball n

def supp (A : Frame n) (u : Vec n) := Real.sqrt (u ⬝ᵥ (shape A *ᵥ u))

theorem mat_vec (A : Frame n) (y : Vec n) : mat A *ᵥ y = A y :=
  funext fun i => (Affine.mat_apply A y i).symm

theorem mat_unit (A : Frame n) : IsUnit (mat A).det := by
  rw [Affine.mat_det]
  exact (Affine.det_ne_zero A).isUnit

theorem shape_pos (A : Frame n) : (shape A).PosDef := by
  have hu : IsUnit (mat A) := (Matrix.isUnit_iff_isUnit_det _).mpr (mat_unit A)
  simpa [shape] using (PosDef.one (n := Fin n) (R := ℝ)).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hu)

theorem sqrt_det (A : Frame n) :
    Real.sqrt (shape A).det = |(A : Vec n →ₗ[ℝ] Vec n).det| := by
  rw [shape, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs, Affine.mat_det]

theorem mem_ball (y : Vec n) : y ∈ ball n ↔ y ⬝ᵥ y ≤ 1 := by
  simp only [ball, mem_ofPred_eq, sq, dotProduct]

theorem in_disk (A : Frame n) (y : Vec n) : y ∈ disk A ↔ A.symm y ∈ ball n := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · exact fun hy => ⟨_,hy,A.apply_symm_apply y⟩

theorem neg_disk (A : Frame n) (y : Vec n) : -y ∈ disk A ↔ y ∈ disk A := by
  simp only [in_disk, map_neg, mem_ball, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem dot_nn (y : Vec n) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem disk_iff (A : Frame n) (y : Vec n) :
    y ∈ disk A ↔ y ⬝ᵥ ((shape A)⁻¹ *ᵥ y) ≤ 1 := by
  have h : (mat A)⁻¹ *ᵥ y = A.symm y := by
    apply A.injective
    rw [← mat_vec, mulVec_mulVec, mul_nonsing_inv _ (mat_unit A), one_mulVec,
      LinearEquiv.apply_symm_apply]
  rw [in_disk, mem_ball, shape, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h]

theorem supp_sq (A : Frame n) (u : Vec n) :
    supp A u ^ 2 = u ⬝ᵥ (shape A *ᵥ u) := by
  apply Real.sq_sqrt
  simpa using (shape_pos A).posSemidef.dotProduct_mulVec_nonneg u

theorem ball_max (u : Vec n) :
    IsGreatest ((fun y => u ⬝ᵥ y) '' ball n) (Real.sqrt (u ⬝ᵥ u)) := by
  by_cases hu : u = 0
  · subst u
    refine ⟨⟨0, by simp [mem_ball], by simp⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    simp
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.mpr ((dot_nn u).lt_of_ne
    (fun e => hu (dotProduct_self_eq_zero.mp e.symm)))
  have he : u ⬝ᵥ u = r^2 := (Real.sq_sqrt (dot_nn u)).symm
  change IsGreatest _ r
  refine ⟨⟨r⁻¹ • u, ?_, ?_⟩, ?_⟩
  · rw [mem_ball, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, he]
    field_simp
    exact le_rfl
  · change u ⬝ᵥ (r⁻¹ • u) = r
    rw [dotProduct_smul, smul_eq_mul, he]
    field_simp
  · rintro _ ⟨y, hy, rfl⟩
    have h := dot_nn (u - r • y)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm y u] at h
    simp only [smul_eq_mul, he] at h
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [h, mul_le_mul_of_nonneg_left ((mem_ball y).mp hy) (sq_nonneg r)]

theorem support (A : Frame n) (u : Vec n) :
    IsGreatest ((fun y => u ⬝ᵥ y) '' disk A) (supp A u) := by
  unfold supp shape disk
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, image_image]
  simp_rw [← mat_vec A, dotProduct_mulVec]
  exact ball_max _

/-- Work in coordinates before applying the linear shear. -/
def shear (v : Vec n) : Frame (n+1) where
  toFun z := Fin.cons (head z) (head z • v + rest z)
  invFun z := Fin.cons (head z) (rest z - head z • v)
  left_inv z := by
    funext i
    cases i using Fin.cases <;> simp [head, rest]
  right_inv z := by
    funext i
    cases i using Fin.cases <;> simp [head, rest]
  map_add' z w := by
    funext i
    cases i using Fin.cases <;> simp [head, rest, add_smul]
    ring
  map_smul' a z := by
    funext i
    cases i using Fin.cases <;> simp [head, rest]
    ring

theorem shear_head (v : Vec n) (z : Vec (n+1)) : head (shear v z) = head z := rfl

theorem shear_cons (v : Vec n) (x : ℝ) (y : Vec n) :
    shear v (Fin.cons x y) = Fin.cons x (x • v + y) := by
  have he : rest (Fin.cons x y) = y := funext fun i => by simp [rest]
  simp [shear, head, he]

theorem slice_neg (hs : Symmetric K) (x : ℝ) (y : Vec n) :
    y ∈ sectionAt K x ↔ -y ∈ sectionAt K (-x) := by
  have h : -(Fin.cons x y : Vec (n+1)) = Fin.cons (-x) (-y) := by
    funext i
    cases i using Fin.cases <;> simp
  simpa only [sectionAt, mem_ofPred_eq, h] using hs (Fin.cons x y)

theorem center_zero (hs : Symmetric K) (c : Vec n)
    (h : TranslateOf (ball n) (sectionAt K 0) c) : c = 0 := by
  obtain ⟨A,hA⟩ := h
  have he : sectionAt K 0 = (fun y => c + y) '' disk A := by
    rw [hA, disk, image_image]
  obtain ⟨⟨y,hy,hm⟩,hb⟩ := support A c
  have hz := (slice_neg hs 0 (c+y)).mp (by rw [he]; exact mem_image_of_mem _ hy)
  rw [neg_zero, he] at hz
  obtain ⟨z,hz,hcz⟩ := hz
  have ht := hb (mem_image_of_mem _ ((neg_disk A z).mpr hz))
  change c ⬝ᵥ -z ≤ supp A c at ht
  have hd := congrArg (fun w => c ⬝ᵥ w) hcz
  simp only [dotProduct_neg, dotProduct_add] at ht hd
  exact dotProduct_self_eq_zero.mp (by linarith [dot_nn c])

def Sliced (K : Set (Vec (n+1))) (b : ℝ) (A : ℝ → Frame n) : Prop :=
  ∀ x ∈ Ioo (-b) b, sectionAt K x = disk (A |x|)

/-- Symmetry at zero forces the affine intercept to vanish. After the shear,
one choice of frames on the positive half-axis represents both signs. -/
theorem straighten (hK : Axial K b V) {c v : Vec n}
    (h : ∀ x ∈ Ioo (-b) b, TranslateOf (ball n) (sectionAt K x) (c + x • v)) :
    ∃ A : ℝ → Frame n, Sliced (shear v ⁻¹' K) b A := by
  have h0 := h 0 ⟨neg_lt_zero.mpr hK.pos, hK.pos⟩
  rw [zero_smul, add_zero] at h0
  obtain rfl := center_zero hK.symmetric c h0
  let J := shear v ⁻¹' K
  have hs : Symmetric J := fun z => by
    change shear v z ∈ K ↔ shear v (-z) ∈ K
    rw [map_neg, ← hK.symmetric]
  have hp (x : ℝ) : ∃ A : Frame n, x ∈ Ico 0 b → sectionAt J x = disk A := by
    by_cases hx : x ∈ Ico 0 b
    · obtain ⟨A,hA⟩ := h x ⟨(neg_lt_zero.mpr hK.pos).trans_le hx.1,hx.2⟩
      refine ⟨A, fun _ => ?_⟩
      ext y
      change shear v (Fin.cons x y) ∈ K ↔ _
      rw [shear_cons]
      change x • v + y ∈ sectionAt K x ↔ _
      rw [hA, zero_add]
      simp [disk]
    · exact ⟨LinearEquiv.refl _ _, fun hh => (hx hh).elim⟩
  choose A ha using hp
  refine ⟨A, fun x hx => ?_⟩
  have he := ha |x| ⟨abs_nonneg x,abs_lt.mpr hx⟩
  change sectionAt J x = _
  rcases le_total 0 x with hpos | hneg
  · rw [abs_of_nonneg hpos] at he ⊢
    exact he
  · rw [abs_of_nonpos hneg] at he ⊢
    ext y
    rw [slice_neg hs, he, neg_disk]

end Fibers.Ellipsoid
