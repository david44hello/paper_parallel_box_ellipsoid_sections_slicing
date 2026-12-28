-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
/-! Simultaneous congruence and the pointwise slope estimate in Theorem 2.1. -/

noncomputable section
open Matrix
open scoped Matrix

namespace Fibers.Spectral

variable {d : ℕ} {A M T V : Mat d} {δ : Vec d}

open scoped MatrixOrder in
private theorem exists_normalizer (hM : M.PosDef) :
    ∃ S : Mat d, Sᵀ * M * S = 1 := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hM.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨S, ?_⟩
  rw [mul_eq_one_comm, ← Matrix.mul_assoc, ← hS]
  exact nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private theorem exists_orthogonal (hA : A.IsHermitian) :
    ∃ (U : Mat d) (μ : Vec d), Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal μ := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hA.conjStarAlgAut_star_eigenvectorUnitary

private theorem congruence_mul (S U B : Mat d) :
    (S * U)ᵀ * B * (S * U) = Uᵀ * (Sᵀ * B * S) * U := by
  simp only [transpose_mul, Matrix.mul_assoc]

private theorem diagonal_bounds {μ : Vec d}
    (hlo : (M - A).PosSemidef) (hhi : (2 • A - M).PosSemidef)
    (hTM : Tᵀ * M * T = 1) (hTA : Tᵀ * A * T = diagonal μ) (i : Fin d) :
    1 / 2 ≤ μ i ∧ μ i ≤ 1 := by
  have h₁ := (hlo.conjTranspose_mul_mul_same T).diag_nonneg (i := i)
  have h₂ := (hhi.conjTranspose_mul_mul_same T).diag_nonneg (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial, two_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, hTM, hTA, Matrix.sub_apply, Matrix.add_apply,
    diagonal_apply_eq, one_apply_eq] at h₁ h₂
  constructor <;> linarith

/-- Choose a single basis for the two forms, with reciprocal diagonal entries for A. -/
theorem exists_congruence (hA : A.PosDef) (hM : M.PosDef)
    (hlo : (M - A).PosSemidef) (hhi : (2 • A - M).PosSemidef) :
    ∃ (T : Mat d) (δ : Vec d), Tᵀ * M * T = 1 ∧
      Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹) ∧ ∀ i, 0 ≤ δ i ∧ δ i ≤ 1 := by
  obtain ⟨S, hS⟩ := exists_normalizer hM
  have hB : (Sᵀ * A * S).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul S hA.isHermitian
  obtain ⟨U, μ, hU, hμ⟩ := exists_orthogonal hB
  have hTM : (S * U)ᵀ * M * (S * U) = 1 := by
    rw [congruence_mul, hS, Matrix.mul_one, hU]
  have hTA : (S * U)ᵀ * A * (S * U) = diagonal μ := by
    rw [congruence_mul, hμ]
  refine ⟨S * U, fun i => (μ i)⁻¹ - 1, hTM, ?_, ?_⟩
  · simpa only [← add_sub_assoc, add_sub_cancel_left, inv_inv] using hTA
  · intro i
    obtain ⟨hl, hu⟩ := diagonal_bounds hlo hhi hTM hTA i
    have hp : 0 < μ i := by linarith
    constructor
    · exact sub_nonneg.mpr ((one_le_inv₀ hp).mpr hu)
    · rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
      linarith

/-- A normalization determines the inverse, even with no separate nonsingularity input. -/
theorem inv_of_normalization (hTM : Tᵀ * M * T = 1) : M⁻¹ = T * Tᵀ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, mul_eq_one_comm]
  exact hTM

/-- In the original coordinates the inverse of A uses the same columns, rescaled. -/
theorem inv_of_congruence (hTA : Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹))
    (hδ : ∀ i, 0 ≤ δ i) :
    A⁻¹ = T * diagonal (fun i => 1 + δ i) * Tᵀ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc, hTA, diagonal_mul_diagonal]
  have hp (i : Fin d) : 1 + δ i ≠ 0 := ne_of_gt (by have := hδ i; positivity)
  simp only [inv_mul_cancel₀ (hp _), diagonal_one]

private theorem relative_factorization (hTM : Tᵀ * M * T = 1)
    (hTA : Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹)) (hδ : ∀ i, 0 ≤ δ i) :
    ∃ B : Mat d, A⁻¹ * M = T * B ∧ B * T = diagonal (fun i => 1 + δ i) := by
  refine ⟨diagonal (fun i => 1 + δ i) * (Tᵀ * M), ?_, ?_⟩
  · rw [inv_of_congruence hTA hδ]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hTM, Matrix.mul_one]

/-- The determinant ratio J is the product of the relative eigenvalues. -/
theorem det_ratio (hTM : Tᵀ * M * T = 1)
    (hTA : Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹)) (hδ : ∀ i, 0 ≤ δ i) :
    M.det / A.det = ∏ i, (1 + δ i) := by
  obtain ⟨B, hB, hBT⟩ := relative_factorization hTM hTA hδ
  calc
    M.det / A.det = (A⁻¹ * M).det := by
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]
    _ = _ := by rw [hB, det_mul_comm, hBT, det_diagonal]

/-- All power sums, in particular the two needed for the motion of η. -/
theorem trace_pow_relative (hTM : Tᵀ * M * T = 1)
    (hTA : Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹)) (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) :
    ((A⁻¹ * M) ^ k).trace = ∑ i, (1 + δ i) ^ k := by
  obtain ⟨B, hB, hBT⟩ := relative_factorization hTM hTA hδ
  rw [hB, trace_mul_pow_comm, hBT, diagonal_pow, trace_diagonal]
  rfl

/-- The trace excess η. -/
theorem eta_eq_trace (hTM : Tᵀ * M * T = 1)
    (hTA : Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹)) (hδ : ∀ i, 0 ≤ δ i) :
    ∑ i, δ i = (A⁻¹ * M).trace - d := by
  have h := trace_pow_relative hTM hTA hδ 1
  simp only [pow_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [h, add_sub_cancel_left]

/-- Signed diagonal velocities in the chosen basis. -/
def alpha (T V : Mat d) : Vec d := fun i => -(Tᵀ * V * T) i i / 2

/-- Cyclicity moves the normalization to both sides of the derivative. -/
theorem trace_pow_normalized (hTM : Tᵀ * M * T = 1) (V : Mat d) (k : ℕ) :
    ((M⁻¹ * V) ^ k).trace = ((Tᵀ * V * T) ^ k).trace := by
  rw [inv_of_normalization hTM, Matrix.mul_assoc, trace_mul_pow_comm]

private theorem sum_diag_sq_le_trace_sq {B : Mat d} (hB : B.IsSymm) :
    ∑ i, (B i i) ^ 2 ≤ (B ^ 2).trace := by
  rw [sq, trace]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  calc
    (B i i) ^ 2 ≤ ∑ j, (B i j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (B i j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [hB.apply i j, sq]

/-- For every symmetric derivative the squared diagonal velocities are controlled
by the squared slope. Only the normalization of M is needed here. -/
theorem sum_alpha_sq_le (hTM : Tᵀ * M * T = 1) (hV : V.IsSymm) :
    ∑ i, alpha T V i ^ 2 ≤ ((M⁻¹ * V) ^ 2).trace / 4 := by
  have hB : (Tᵀ * V * T).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hV.eq, Matrix.mul_assoc]
  rw [trace_pow_normalized hTM]
  calc
    _ = (∑ i, ((Tᵀ * V * T) i i) ^ 2) / 4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold alpha; ring
    _ ≤ _ := div_le_div_of_nonneg_right (sum_diag_sq_le_trace_sq hB) (by norm_num)

/-- The same pair of witnesses gives all identities simultaneously, uniformly in V. -/
theorem exists_spectral (hA : A.PosDef) (hM : M.PosDef)
    (hlo : (M - A).PosSemidef) (hhi : (2 • A - M).PosSemidef) :
    ∃ (T : Mat d) (δ : Vec d), Tᵀ * M * T = 1 ∧
      Tᵀ * A * T = diagonal (fun i => (1 + δ i)⁻¹) ∧
      (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧
      M.det / A.det = ∏ i, (1 + δ i) ∧
      (∑ i, δ i) = (A⁻¹ * M).trace - d ∧
      ∀ V : Mat d, V.IsSymm →
        ∑ i, (-(Tᵀ * V * T) i i / 2) ^ 2 ≤ ((M⁻¹ * V) ^ 2).trace / 4 := by
  obtain ⟨T, δ, hTM, hTA, hδ⟩ := exists_congruence hA hM hlo hhi
  have hδ₀ (i : Fin d) := (hδ i).1
  exact ⟨T, δ, hTM, hTA, hδ, det_ratio hTM hTA hδ₀, eta_eq_trace hTM hTA hδ₀,
    fun _ hV => sum_alpha_sq_le hTM hV⟩

end Fibers.Spectral
