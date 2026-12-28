-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

theorem Body.frame {K : Set (Space n)} (hK : Body K) (A : Frame n) :
    Body (A '' K) := by
  refine ⟨hK.compact.image A.continuous_of_finiteDimensional, hK.convex.linear_image A.toLinearMap,
    ?_, ?_⟩
  · have ho : IsOpen (A '' interior K) :=
      A.toContinuousLinearEquiv.isOpenMap _ isOpen_interior
    exact (hK.interiorNonempty.image A).mono
      (interior_maximal (image_mono interior_subset) ho)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.symm _ hx, map_neg A x⟩

theorem frame_cube (A : Frame n) : Body (A '' cube n) := (cube_body _).frame A

def stdFrame (n : ℕ) : Frame n where
  toFun x := Real.sqrt 3 • x
  invFun x := (Real.sqrt 3)⁻¹ • x
  left_inv x := inv_smul_smul₀ (by positivity : Real.sqrt 3 ≠ 0) x
  right_inv x := smul_inv_smul₀ (by positivity : Real.sqrt 3 ≠ 0) x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x

def stdCube (n : ℕ) : Set (Space n) := stdFrame n '' cube n

theorem stdFrame_apply (x : Space n) : stdFrame n x = Real.sqrt 3 • x := rfl

theorem stdCube_body (n : ℕ) : Body (stdCube n) := frame_cube _

theorem stdCube_norm {x : Space n} (hx : x ∈ stdCube n) :
    sqNorm x ≤ 3 * n := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [stdFrame_apply]
  unfold sqNorm
  calc
    _ ≤ ∑ _i : Fin n, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change (Real.sqrt 3 * y i) ^ 2 ≤ 3
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h₁ : -1 ≤ y i := hy.1 i
      have h₂ : y i ≤ 1 := hy.2 i
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
    _ = _ := by simp [mul_comm]

theorem stdCube_logvol (n : ℕ) : 2 * Real.log (vol (stdCube n)) = n * Real.log 12 := by
  have he : stdCube n = Icc (fun _ => -Real.sqrt 3) (fun _ => Real.sqrt 3) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hk := Real.sqrt_nonneg 3
      constructor <;> intro i
      · change -Real.sqrt 3 ≤ Real.sqrt 3 * y i
        simpa using mul_le_mul_of_nonneg_left (show -1 ≤ y i from hy.1 i) hk
      · change Real.sqrt 3 * y i ≤ Real.sqrt 3
        simpa using mul_le_mul_of_nonneg_left (show y i ≤ 1 from hy.2 i) hk
    · rintro ⟨hl, hu⟩
      have hk : 0 < Real.sqrt 3 := by positivity
      refine ⟨fun i => x i / Real.sqrt 3, ⟨fun i => (le_div_iff₀ hk).mpr ?_,
        fun i => (div_le_iff₀ hk).mpr ?_⟩, ?_⟩
      · simpa using hl i
      · simpa using hu i
      · ext i
        exact mul_div_cancel₀ _ hk.ne'
  rw [he, vol, Measure.real, Real.volume_Icc_pi_toReal
    (by intro i; exact neg_le_self (Real.sqrt_nonneg 3))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.log_pow]
  have heq : (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have h := congrArg Real.log heq
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [← h]
  ring

end CubeLocal
