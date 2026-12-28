-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Rays

open Matrix
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B J K : Matrix ι ι ℝ} {u : ℝ}

noncomputable def rayQ (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)

theorem rayQ_eq_inner (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    rayQ A x = ⟪A.toEuclideanLin x, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl

omit [DecidableEq ι] in
theorem rayQ_pos_of_unit (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    0 < rayQ A x := by
  have hx' : x.ofLp ≠ 0 := by
    intro he
    have hz : x = 0 := by
      ext i
      exact congrFun he i
    rw [hz, norm_zero] at hx
    exact zero_ne_one hx
  simpa only [rayQ, star_trivial] using hA.dotProduct_mulVec_pos hx'

theorem rayQ_sqrt_smul (A : Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ ι) :
    Real.sqrt (rayQ A (r • x)) = r * Real.sqrt (rayQ A x) := by
  have he : rayQ A (r • x) = r ^ 2 * rayQ A x := by
    rw [rayQ_eq_inner, rayQ_eq_inner, map_smul,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

-- The ordered eigenbasis uses precisely the indexing of eigenvalues₀.

noncomputable def rayBasis (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace

theorem rayBasis_apply (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) (i : Fin (Fintype.card ι)) :
    (rayBasis hA).repr (A.toEuclideanLin x) i =
      hA.eigenvalues₀ i * (rayBasis hA).repr x i := by
  exact
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
      finrank_euclideanSpace x i

theorem rayQ_spectral (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    rayQ A x =
      ∑ i, hA.eigenvalues₀ i * ((rayBasis hA).repr x i) ^ 2 := by
  rw [rayQ_eq_inner, ← (rayBasis hA).repr.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  unfold dotProduct
  refine Finset.sum_congr rfl ?_
  intro i _
  change (rayBasis hA).repr x i *
      (rayBasis hA).repr (A.toEuclideanLin x) i =
    hA.eigenvalues₀ i * ((rayBasis hA).repr x i) ^ 2
  rw [rayBasis_apply]
  ring

theorem rayBasis_sum_sq (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    ∑ i, ((rayBasis hA).repr x i) ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq,
    LinearIsometryEquiv.norm_map, hx, one_pow]

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

noncomputable def rayCoordinates (b : OrthonormalBasis (Fin n) ℝ E)
    (s : Finset (Fin n)) : E →ₗ[ℝ] (↥s → ℝ) where
  toFun x i := b.repr x i.val
  map_add' x y := by
    funext i
    change b.repr (x + y) i.val = b.repr x i.val + b.repr y i.val
    rw [map_add, PiLp.add_apply]
  map_smul' r x := by
    funext i
    change b.repr (r • x) i.val = r • b.repr x i.val
    rw [map_smul, PiLp.smul_apply]

end Coordinates

-- The kernel of the coordinates strictly after j has dimension at least j+1.

theorem ray_exists_lower_subspace (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
      j.val < Module.finrank ℝ S ∧
      ∀ x ∈ S, ‖x‖ = 1 → hA.eigenvalues₀ j ≤ rayQ A x := by
  let P := rayCoordinates (rayBasis hA) (Finset.Ioi j)
  refine ⟨LinearMap.ker P, ?_, ?_⟩
  · have hr :
        Module.finrank ℝ (LinearMap.range P) ≤
          Fintype.card ι - 1 - j.val := by
      calc
        _ ≤ Module.finrank ℝ (↥(Finset.Ioi j) → ℝ) :=
          (LinearMap.range P).finrank_le
        _ = _ := by
          rw [Module.finrank_pi, Fintype.card_coe, Fin.card_Ioi]
    have hd := P.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace] at hd
    have hj := j.isLt
    omega
  · intro x hx hx1
    have hz : P x = 0 := LinearMap.mem_ker.mp hx
    calc
      hA.eigenvalues₀ j =
          ∑ i, hA.eigenvalues₀ j * ((rayBasis hA).repr x i) ^ 2 := by
            rw [← Finset.mul_sum, rayBasis_sum_sq hA hx1, mul_one]
      _ ≤ ∑ i, hA.eigenvalues₀ i * ((rayBasis hA).repr x i) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases hij : j < i
        · have hi : (rayBasis hA).repr x i = 0 := by
            exact congrFun hz ⟨i, Finset.mem_Ioi.mpr hij⟩
          simp [hi]
        · exact mul_le_mul_of_nonneg_right
            (hA.eigenvalues₀_antitone (le_of_not_gt hij))
            (sq_nonneg _)
      _ = rayQ A x := (rayQ_spectral hA x).symm

-- Every subspace of dimension greater than j meets the orthogonal
-- complement of the first j eigenvectors in a nonzero vector.

theorem ray_exists_unit_upper (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι))
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (hS : j.val < Module.finrank ℝ S) :
    ∃ x ∈ S, ‖x‖ = 1 ∧ rayQ A x ≤ hA.eigenvalues₀ j := by
  let P := (rayCoordinates (rayBasis hA) (Finset.Iio j)).comp S.subtype
  have hd :
      Module.finrank ℝ (↥(Finset.Iio j) → ℝ) <
        Module.finrank ℝ S := by
    rw [Module.finrank_pi, Fintype.card_coe, Fin.card_Iio]
    exact hS
  have hk : LinearMap.ker P ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hd
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let y : S := NormedSpace.normalize z
  have hy : y ∈ LinearMap.ker P := by
    exact (LinearMap.ker P).smul_mem ‖z‖⁻¹ hz
  have hy0 : P y = 0 := LinearMap.mem_ker.mp hy
  have hy1 : ‖(y : EuclideanSpace ℝ ι)‖ = 1 := by
    change ‖NormedSpace.normalize z‖ = 1
    exact NormedSpace.norm_normalize hz0
  refine ⟨(y : EuclideanSpace ℝ ι), y.property, hy1, ?_⟩
  calc
    rayQ A (y : EuclideanSpace ℝ ι) =
        ∑ i, hA.eigenvalues₀ i *
          ((rayBasis hA).repr (y : EuclideanSpace ℝ ι) i) ^ 2 :=
      rayQ_spectral hA _
    _ ≤ ∑ i, hA.eigenvalues₀ j *
          ((rayBasis hA).repr (y : EuclideanSpace ℝ ι) i) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hij : i < j
      · have hi :
            (rayBasis hA).repr (y : EuclideanSpace ℝ ι) i = 0 := by
          exact congrFun hy0 ⟨i, Finset.mem_Iio.mpr hij⟩
        simp [hi]
      · exact mul_le_mul_of_nonneg_right
          (hA.eigenvalues₀_antitone (le_of_not_gt hij))
          (sq_nonneg _)
    _ = hA.eigenvalues₀ j := by
      rw [← Finset.mul_sum, rayBasis_sum_sq hA hy1, mul_one]

theorem ray_minmax (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι))
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (hS : j.val < Module.finrank ℝ S)
    {a : ℝ} (ha : ∀ x ∈ S, ‖x‖ = 1 → a ≤ rayQ A x) :
    a ≤ hA.eigenvalues₀ j := by
  obtain ⟨x, hx, hx1, hxA⟩ := ray_exists_unit_upper hA j S hS
  exact (ha x hx hx1).trans hxA

-- The unit-direction hypothesis used below also applies to a Gram matrix.

def UnitMinMax (K : Matrix ι ι ℝ)
    (c : Fin (Fintype.card ι) → ℝ) : Prop :=
  ∀ j, ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
    j.val < Module.finrank ℝ S ∧
    ∀ x ∈ S, ‖x‖ = 1 → 1 ≤ c j * Real.sqrt (rayQ K x)

variable {c : Fin (Fintype.card ι) → ℝ}

theorem UnitMinMax.norm_bound (h : UnitMinMax K c)
    (j : Fin (Fintype.card ι)) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
      j.val < Module.finrank ℝ S ∧
      ∀ x ∈ S, ‖x‖ ≤ c j * Real.sqrt (rayQ K x) := by
  obtain ⟨S, hS, hunit⟩ := h j
  refine ⟨S, hS, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp [rayQ_eq_inner]
  have hy : NormedSpace.normalize x ∈ S := by
    exact S.smul_mem ‖x‖⁻¹ hx
  have h1 := hunit _ hy (NormedSpace.norm_normalize hx0)
  have hs :
      Real.sqrt (rayQ K x) =
        ‖x‖ * Real.sqrt (rayQ K (NormedSpace.normalize x)) := by
    simpa only [NormedSpace.norm_smul_normalize] using
      rayQ_sqrt_smul K (norm_nonneg x) (NormedSpace.normalize x)
  calc
    ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
    _ ≤ ‖x‖ * (c j * Real.sqrt (rayQ K (NormedSpace.normalize x))) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
    _ = c j * Real.sqrt (rayQ K x) := by
      rw [hs, mul_left_comm]

theorem UnitMinMax.eigenvalue (h : UnitMinMax K c)
    (hK : K.IsHermitian) (j : Fin (Fintype.card ι)) :
    0 < c j ∧ (c j)⁻¹ ^ 2 ≤ hK.eigenvalues₀ j := by
  obtain ⟨S, hS, hunit⟩ := h j
  obtain ⟨x, hx, hx1, hxK⟩ := ray_exists_unit_upper hK j S hS
  have h1 := hunit x hx hx1
  have hc : 0 < c j := by
    by_contra! hc
    have hn : c j * Real.sqrt (rayQ K x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _)
    exact (not_le_of_gt zero_lt_one) (h1.trans hn)
  have hl : (c j)⁻¹ ≤ Real.sqrt (rayQ K x) :=
    (inv_le_iff_one_le_mul₀' hc).mpr h1
  have hp : 0 < rayQ K x :=
    Real.sqrt_pos.mp ((inv_pos.mpr hc).trans_le hl)
  refine ⟨hc, ?_⟩
  calc
    (c j)⁻¹ ^ 2 ≤ Real.sqrt (rayQ K x) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hl 2
    _ = rayQ K x := Real.sq_sqrt hp.le
    _ ≤ hK.eigenvalues₀ j := hxK

theorem ray_prod_eigenvalues (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∏ i, f (hA.eigenvalues i)) =
      ∏ j, f (hA.eigenvalues₀ j) := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  exact e.symm.prod_comp (fun j => f (hA.eigenvalues₀ j))

theorem ray_det_eq_prod_eigenvalues₀ (hA : A.IsHermitian) :
    A.det = ∏ j, hA.eigenvalues₀ j := by
  calc
    A.det = ∏ i, hA.eigenvalues i := hA.det_eq_prod_eigenvalues
    _ = ∏ j, hA.eigenvalues₀ j :=
      ray_prod_eigenvalues hA (fun t => t)

theorem UnitMinMax.det_bound (h : UnitMinMax K c)
    (hK : K.IsHermitian) :
    1 ≤ (∏ j, c j) * Real.sqrt K.det := by
  have he := h.eigenvalue hK
  have hn : ∀ j, 0 ≤ hK.eigenvalues₀ j := fun j =>
    (sq_nonneg ((c j)⁻¹)).trans (he j).2
  rw [ray_det_eq_prod_eigenvalues₀ hK,
    Real.sqrt_prod Finset.univ (fun j _ => hn j),
    ← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ ?_
  intro j _
  obtain ⟨hc, hj⟩ := he j
  have hs := Real.sqrt_le_sqrt hj
  rw [Real.sqrt_sq (inv_nonneg.mpr hc.le)] at hs
  exact (inv_le_iff_one_le_mul₀' hc).mp hs

-- A version stated directly in terms of the Euclidean norm of a matrix map.

theorem ray_sqrt_gram (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    Real.sqrt (rayQ (Aᵀ * A) x) = ‖A.toEuclideanLin x‖ := by
  have he : rayQ (Aᵀ * A) x = ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [rayQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem norm_det_of_unit_subspaces
    (h : ∀ j, ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
      j.val < Module.finrank ℝ S ∧
      ∀ x ∈ S, ‖x‖ = 1 → 1 ≤ c j * ‖A.toEuclideanLin x‖) :
    (∀ j, ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
      j.val < Module.finrank ℝ S ∧
      ∀ x ∈ S, ‖x‖ ≤ c j * ‖A.toEuclideanLin x‖) ∧
    1 ≤ (∏ j, c j) * |A.det| := by
  have hg : UnitMinMax (Aᵀ * A) c := by
    intro j
    obtain ⟨S, hS, hs⟩ := h j
    refine ⟨S, hS, ?_⟩
    intro x hx hx1
    rw [ray_sqrt_gram]
    exact hs x hx hx1
  have hherm : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  constructor
  · intro j
    obtain ⟨S, hS, hs⟩ := hg.norm_bound j
    refine ⟨S, hS, ?_⟩
    intro x hx
    simpa only [ray_sqrt_gram] using hs x hx
  · have hd := hg.det_bound hherm
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs] at hd
    exact hd

-- The tangent inequality in Proposition 3.1.

def RadialTangent (J B : Matrix ι ι ℝ) (u : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 →
    (Real.sqrt (rayQ J⁻¹ x))⁻¹ ≤ 1 - u * rayQ B x

theorem radial_unit_minmax (hJ : J.PosDef) (hB : B.IsHermitian)
    (hu : 0 ≤ u) (ht : RadialTangent J B u) :
    UnitMinMax J⁻¹ (fun j => 1 - u * hB.eigenvalues₀ j) := by
  intro j
  obtain ⟨S, hS, hlow⟩ := ray_exists_lower_subspace hB j
  refine ⟨S, hS, ?_⟩
  intro x hx hx1
  have hp : 0 < Real.sqrt (rayQ J⁻¹ x) :=
    Real.sqrt_pos.mpr (rayQ_pos_of_unit hJ.inv hx1)
  have he :
      (Real.sqrt (rayQ J⁻¹ x))⁻¹ ≤ 1 - u * hB.eigenvalues₀ j := by
    exact (ht x hx1).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hlow x hx hx1) hu) 1)
  exact (inv_le_iff_one_le_mul₀ hp).mp he

theorem radial_norm_on_subspace (hJ : J.PosDef) (hB : B.IsHermitian)
    (hu : 0 ≤ u) (ht : RadialTangent J B u)
    (j : Fin (Fintype.card ι)) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ ι),
      j.val < Module.finrank ℝ S ∧
      ∀ x ∈ S, ‖x‖ ≤
        (1 - u * hB.eigenvalues₀ j) * Real.sqrt (rayQ J⁻¹ x) :=
  (radial_unit_minmax hJ hB hu ht).norm_bound j

theorem radial_eigenvalue (hJ : J.PosDef) (hB : B.IsHermitian)
    (hu : 0 ≤ u) (ht : RadialTangent J B u)
    (j : Fin (Fintype.card ι)) :
    0 < 1 - u * hB.eigenvalues₀ j ∧
      (1 - u * hB.eigenvalues₀ j)⁻¹ ^ 2 ≤
        hJ.inv.isHermitian.eigenvalues₀ j :=
  (radial_unit_minmax hJ hB hu ht).eigenvalue hJ.inv.isHermitian j

theorem radial_sqrt_det_ordered (hJ : J.PosDef) (hB : B.IsHermitian)
    (hu : 0 ≤ u) (ht : RadialTangent J B u) :
    Real.sqrt J.det ≤ ∏ j, (1 - u * hB.eigenvalues₀ j) := by
  have hd := (radial_unit_minmax hJ hB hu ht).det_bound hJ.inv.isHermitian
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv,
    ← div_eq_mul_inv] at hd
  have hp : 0 < Real.sqrt J.det := Real.sqrt_pos.mpr hJ.det_pos
  simpa only [one_mul] using (le_div_iff₀ hp).mp hd

theorem radial_sqrt_det (hJ : J.PosDef) (hB : B.IsHermitian)
    (hu : 0 ≤ u) (ht : RadialTangent J B u) :
    Real.sqrt J.det ≤ ∏ i, (1 - u * hB.eigenvalues i) := by
  calc
    Real.sqrt J.det ≤ ∏ j, (1 - u * hB.eigenvalues₀ j) :=
      radial_sqrt_det_ordered hJ hB hu ht
    _ = ∏ i, (1 - u * hB.eigenvalues i) :=
      (ray_prod_eigenvalues hB (fun t => 1 - u * t)).symm

-- The Euclidean operator norm of a positive semidefinite matrix
-- is bounded by its largest ordered eigenvalue.

theorem ray_eigenvalues₀_nonneg (hB : B.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    0 ≤ hB.isHermitian.eigenvalues₀ i := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : 0 ≤ hB.isHermitian.eigenvalues₀ (e.symm (e i)) :=
    hB.eigenvalues_nonneg (e i)
  rwa [e.symm_apply_apply] at he

theorem ray_opNorm_le (hB : B.PosSemidef)
    (j : Fin (Fintype.card ι)) (hj : ∀ i, j ≤ i) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤
      hB.isHermitian.eigenvalues₀ j := by
  have hn := ray_eigenvalues₀_nonneg hB
  refine ContinuousLinearMap.opNorm_le_bound _ (hn j) ?_
  intro x
  change ‖B.toEuclideanLin x‖ ≤ hB.isHermitian.eigenvalues₀ j * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hn j) (norm_nonneg x))).mp
  rw [mul_pow,
    ← (rayBasis hB.isHermitian).repr.norm_map (B.toEuclideanLin x),
    ← (rayBasis hB.isHermitian).repr.norm_map x,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [rayBasis_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hn i)
      (hB.isHermitian.eigenvalues₀_antitone (hj i)) 2)
    (sq_nonneg _)

theorem radial_opNorm_lt_one [Nonempty ι]
    (hJ : J.PosDef) (hB : B.PosSemidef)
    (hu : 0 ≤ u) (ht : RadialTangent J B u) :
    u * ‖B.toEuclideanLin.toContinuousLinearMap‖ < 1 := by
  let j : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hj : ∀ i, j ≤ i := fun i => Nat.zero_le i.val
  have hpos := (radial_eigenvalue hJ hB.isHermitian hu ht j).1
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (ray_opNorm_le hB j hj) hu)
    (sub_pos.mp hpos)

theorem radial_norm_and_det [Nonempty ι]
    (hJ : J.PosDef) (hB : B.PosSemidef)
    (hu : 0 ≤ u) (ht : RadialTangent J B u) :
    u * ‖B.toEuclideanLin.toContinuousLinearMap‖ < 1 ∧
      Real.sqrt J.det ≤ ∏ i, (1 - u * hB.isHermitian.eigenvalues i) :=
  ⟨radial_opNorm_lt_one hJ hB hu ht,
    radial_sqrt_det hJ hB.isHermitian hu ht⟩

end Fibers.Rays
