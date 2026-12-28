-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Clock
public import Fibers.Det
public import Fibers.Rays

@[expose] public section

/-! The normalized matrix tangent in Proposition 3.1. -/

noncomputable section
namespace Fibers.Tangent

open Matrix Filter Rays
open scoped Matrix.Norms.Operator Topology InnerProductSpace

variable {d : ℕ} {p : Profile d} {x u : ℝ} {C : Mat d}
variable {b : EuclideanSpace ℝ (Fin d)}

/-- The normalized path, with both the frame and the speed fixed at x. -/
def J (p : Profile d) (x : ℝ) (C : Mat d) (u : ℝ) : Mat d :=
  Cᵀ * p.M (x + p.z x * u) * C

/-- Minus one half the velocity of the normalized path at zero. -/
def B (p : Profile d) (x : ℝ) (C : Mat d) : Mat d :=
  (-1 / 2 : ℝ) • (Cᵀ * p.dotM x * C)

theorem J_zero (hC : Cᵀ * p.M x * C = 1) : J p x C 0 = 1 := by
  simpa only [J, mul_zero, add_zero] using hC

theorem J_posDef (reg : p.Regular) (hC : Cᵀ * p.M x * C = 1)
    (hy : x + p.z x * u ∈ p.L.axis) : (J p x C u).PosDef := by
  have hi : Function.Injective C.mulVec := by
    intro v w hvw
    have he := congrArg (Cᵀ * p.M x).mulVec hvw
    simpa only [mulVec_mulVec, hC, one_mulVec] using he
  simpa only [J, conjTranspose_eq_transpose_of_trivial] using
    (reg.matrix _ hy).conjTranspose_mul_mul_same hi

theorem B_isHermitian (reg : p.Regular) (hx : x ∈ p.L.axis) (hx₀ : 0 < x)
    (C : Mat d) : (B p x C).IsHermitian := by
  have hd : (p.dotM x).IsHermitian := by
    refine isHermitian_iff_isSymm.mpr (IsSymm.ext fun i j => ?_)
    have he : (fun t => p.M t j i) =ᶠ[𝓝 x] (fun t => p.M t i j) := by
      filter_upwards [Clock.axis_mem_nhds hx hx₀] with t ht
      exact (reg.matrix t ht).isHermitian.isSymm.apply i j
    exact congrArg (p.z x * ·) he.deriv_eq
  unfold B
  apply IsHermitian.smul _ (star_trivial _)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_mul C hd

theorem hasDerivAt_J (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x)
    (C : Mat d) : HasDerivAt (J p x C) (Cᵀ * p.dotM x * C) 0 := by
  have ha : HasDerivAt (fun u => x + p.z x * u) (p.z x) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (p.z x)).const_add x
  have hd : HasDerivAt (fun u => p.M (x + p.z x * u)) (p.dotM x) 0 := by
    refine Det.hasDerivAt_matrix_iff.mpr fun i j => ?_
    exact ((hM i j).hasDerivAt.comp_of_eq 0 ha (by simp)).congr_deriv (mul_comm _ _)
  exact (hd.const_mul Cᵀ).mul_const C

private theorem hasDerivAt_rayQ {F : ℝ → Mat d} {D : Mat d}
    (h : HasDerivAt F D 0) (b : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t => rayQ (F t) b) (rayQ D b) 0 := by
  unfold rayQ Matrix.mulVec dotProduct
  refine HasDerivAt.fun_sum fun i _ => ?_
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_sum fun j _ => (Det.hasDerivAt_entry h i j).mul_const (b.ofLp j)

private theorem rayQ_inv_zero (hC : Cᵀ * p.M x * C = 1) (hb : ‖b‖ = 1) :
    rayQ (J p x C 0)⁻¹ b = 1 := by
  rw [J_zero hC, inv_one, rayQ, one_mulVec]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hb, one_pow]
    using real_inner_self_eq_norm_sq b

/-- Differentiating the reciprocal square root gives the negative quadratic form of B. -/
theorem hasDerivAt_radius (hC : Cᵀ * p.M x * C = 1)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) (hb : ‖b‖ = 1) :
    HasDerivAt (fun t => (Real.sqrt (rayQ (J p x C t)⁻¹ b))⁻¹)
      (-rayQ (B p x C) b) 0 := by
  have hi := Det.hasDerivAt_inv (hasDerivAt_J hM C) (by rw [J_zero hC, det_one]; exact one_ne_zero)
  rw [J_zero hC, inv_one, one_mul, mul_one] at hi
  have hq := hasDerivAt_rayQ hi b
  have h₀ := rayQ_inv_zero hC hb
  refine ((hq.sqrt (by simp [h₀])).inv (by simp [h₀])).congr_deriv ?_
  rw [h₀, Real.sqrt_one]
  simp only [B, rayQ, neg_mulVec, dotProduct_neg,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The direction in the original coordinates is fixed along the entire path. -/
theorem radius_eq (p : Profile d) (x : ℝ) (C : Mat d) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    (Real.sqrt (rayQ (J p x C t)⁻¹ b))⁻¹ =
      p.radius (Cᵀ⁻¹ *ᵥ b.ofLp) (x + p.z x * t) := by
  rw [J, rayQ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv]
  rfl

/-- For a unit direction, monotonicity gives the sign of the velocity and
concavity controls every forward secant, including at the base point. -/
theorem ray_bounds (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx₀ : 0 < x) (hC : Cᵀ * p.M x * C = 1)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) (hb : ‖b‖ = 1) :
    0 ≤ rayQ (B p x C) b ∧
    ∀ u : ℝ, 0 ≤ u → x + p.z x * u ∈ p.L.axis →
      (Real.sqrt (rayQ (J p x C u)⁻¹ b))⁻¹ ≤ 1 - u * rayQ (B p x C) b := by
  let g : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun t => x + p.z x * t
      linear := p.z x • LinearMap.id
      map_vadd' := by
        intro a v
        change x + p.z x * (v + a) = p.z x * v + (x + p.z x * a)
        ring }
  let w := Cᵀ⁻¹ *ᵥ b.ofLp
  let r := p.radius w ∘ g
  have hg : g 0 = x := by change x + p.z x * 0 = x; ring
  have hr : (fun t => (Real.sqrt (rayQ (J p x C t)⁻¹ b))⁻¹) = r :=
    funext (radius_eq p x C b)
  have h₀ : r 0 = 1 := by
    simp only [← hr, rayQ_inv_zero hC hb, Real.sqrt_one, inv_one]
  have hw : w ≠ 0 := by
    intro he
    simp [r, he, Profile.radius] at h₀
  have hd := hasDerivAt_radius hC hM hb
  rw [hr] at hd
  constructor
  · have ha : AntitoneOn r (g ⁻¹' p.L.axis) := by
      intro s hs t ht hst
      exact rad.decreasing w hw hs ht
        (add_le_add_right (mul_le_mul_of_nonneg_left hst (Clock.z_pos reg hx).le) x)
    have hs : g ⁻¹' p.L.axis ∈ 𝓝 (0 : ℝ) := by
      have hc : Continuous g := by
        change Continuous (fun t => x + p.z x * t)
        fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hg.symm ▸ Clock.axis_mem_nhds hx hx₀)
    have hn := ha.derivWithin_nonpos (x := 0)
    rw [derivWithin_of_mem_nhds hs, hd.deriv] at hn
    exact neg_nonpos.mp hn
  · intro u hu hy
    rw [congrFun hr u]
    rcases hu.eq_or_lt with rfl | hu
    · simp [h₀]
    have hc : ConvexOn ℝ (g ⁻¹' p.L.axis) (-r) :=
      neg_convexOn_iff.mpr ((rad.concave w hw).comp_affineMap g)
    have hs := hc.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ g ⁻¹' p.L.axis by
      rwa [Set.mem_preimage, hg]) hy hu hd.neg
    rw [slope_def_field, sub_zero, le_div_iff₀ hu, Pi.neg_apply, Pi.neg_apply, h₀] at hs
    linarith

theorem B_posSemidef (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx₀ : 0 < x) (hC : Cᵀ * p.M x * C = 1)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) :
    (B p x C).PosSemidef := by
  have hB := B_isHermitian reg hx hx₀ C
  apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have hr := (ray_bounds reg rad hx hx₀ hC hM (hB.eigenvectorBasis.orthonormal.1 i)).1
  rw [Pi.zero_apply, hB.eigenvalues_eq i, star_trivial]
  exact hr

theorem radial_tangent (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx₀ : 0 < x) (hC : Cᵀ * p.M x * C = 1)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x)
    (hu : 0 ≤ u) (hy : x + p.z x * u ∈ p.L.axis) :
    RadialTangent (J p x C u) (B p x C) u :=
  fun _ hb => (ray_bounds reg rad hx hx₀ hC hM hb).2 u hu hy

/-- Proposition 3.1, matrix conclusions, with the original indexing of the
eigenvalues for both the product and its individual positive factors. -/
theorem radial (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx₀ : 0 < x) (hC : Cᵀ * p.M x * C = 1)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) :
    (B p x C).PosSemidef ∧
    ∀ u : ℝ, 0 ≤ u → x + p.z x * u ∈ p.L.axis →
      let vals := (B_isHermitian reg hx hx₀ C).eigenvalues
      (J p x C u).PosDef ∧
      RadialTangent (J p x C u) (B p x C) u ∧
      Real.sqrt (J p x C u).det ≤ ∏ i, (1 - u * vals i) ∧
      ∀ i, 0 < 1 - u * vals i := by
  refine ⟨B_posSemidef reg rad hx hx₀ hC hM, fun u hu hy => ?_⟩
  have hj := J_posDef reg hC hy
  have ht := radial_tangent reg rad hx hx₀ hC hM hu hy
  have hB := B_isHermitian reg hx hx₀ C
  refine ⟨hj, ht, radial_sqrt_det hj hB hu ht, fun i => ?_⟩
  exact (radial_eigenvalue hj hB hu ht
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)).1

end Fibers.Tangent
