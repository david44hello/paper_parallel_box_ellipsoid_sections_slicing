-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityLeastSquares

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

open Matrix

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ}
  {m : ι → ℝ → ℝ} {v : ι → ℝ}

/-- Uncentered second moments on the half-line, hence the covariance on the
signed base for the odd extensions. -/
def gram (μ : Measure ℝ) (m : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ x, m i x * m j x ∂μ

theorem gram_psd (hm : ∀ i, MemLp (m i) 2 μ) : (gram μ m).PosSemidef := by
  have hi (i j : ι) : Integrable (fun x => m i x * m j x) μ := (hm i).integrable_mul (hm j)
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold IsHermitian
    ext i j
    simp [gram, mul_comm]
  intro a
  let F := fun i j x => a i * (m i x * m j x * a j)
  have hF (i j : ι) : Integrable (F i j) μ := ((hi i j).mul_const _).const_mul _
  have he : star a ⬝ᵥ (gram μ m).mulVec a = ∫ x, ∑ i, ∑ j, F i j x ∂μ := by
    simp only [dotProduct, mulVec, gram, of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hF i j)]
    simp only [F, integral_const_mul, integral_mul_const]
  rw [he]
  apply integral_nonneg
  intro x
  convert sq_nonneg (∑ i, a i * m i x) using 1
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  ring

omit [Fintype ι] in
theorem gram_diag (μ : Measure ℝ) (m : ι → ℝ → ℝ) (i : ι) :
    gram μ m i i = square μ (m i) := by simp [gram, square, pow_two]

variable [DecidableEq ι]

/-- Log determinant versus trace, by applying log(1+t) ≤ t to the spectrum. -/
theorem logdet_one_add {A : Matrix ι ι ℝ} (ha : A.PosSemidef) :
    0 < (1 + A).det ∧ Real.log (1 + A).det ∈ Icc 0 A.trace := by
  let e := ha.isHermitian.eigenvalues
  have hn (i : ι) : 0 ≤ e i := ha.eigenvalues_nonneg i
  have hd : (1 + A).det = ∏ i, (1 + e i) := by
    let U := ha.isHermitian.eigenvectorUnitary
    let T := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
    have he : A = T (diagonal e) := by
      simpa [T, U, e, Function.comp_def] using ha.isHermitian.spectral_theorem
    have hc : 1 + A = T (diagonal (fun i => 1 + e i)) := by
      rw [← diagonal_add (fun _ => (1 : ℝ)) e, diagonal_one, map_add, map_one, ← he]
    rw [hc]
    unfold T
    rw [Unitary.conjStarAlgAut_apply,
      det_conj_of_mul_eq_one U.2.2 U.2.1, det_diagonal]
  have ht : A.trace = ∑ i, e i := by simpa [e] using ha.isHermitian.trace_eq_sum_eigenvalues
  have hp (i : ι) : 0 < 1 + e i := by linarith [hn i]
  rw [hd, ht, Real.log_prod (fun i _ => (hp i).ne')]
  refine ⟨Finset.prod_pos (fun i _ => hp i), Finset.sum_nonneg ?_, Finset.sum_le_sum ?_⟩
  · intro i _
    exact Real.log_nonneg (le_add_of_nonneg_right (hn i))
  intro i _
  linarith [Real.log_le_sub_one_of_pos (hp i)]

def noise (v : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => 1 / (3 * v i)

/-- Removing the diagonal scale gives the actual factor in the trace estimate. -/
theorem logdet_noise {A : Matrix ι ι ℝ} (ha : A.PosSemidef) (hv : ∀ i, 0 < v i) :
    0 < (noise v + A).det / (noise v).det ∧
      Real.log ((noise v + A).det / (noise v).det) ∈ Icc 0 (3 * ∑ i, v i * A i i) := by
  let d := fun i => Real.sqrt (3 * v i)
  let D := diagonal d
  have hs (i : ι) : d i ^ 2 = 3 * v i := Real.sq_sqrt (by have := hv i; positivity)
  have hD : Dᴴ = D := by simp [D]
  have hi : D * noise v * D = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      have hp := hv i
      simp [D, noise]
      field_simp
      nlinarith [hs i]
    simp [D, noise, h]
  have hi' := congrArg Matrix.det hi
  simp only [det_mul, det_one] at hi'
  have hd : (noise v).det ≠ 0 := by
    intro h
    rw [h] at hi'
    simp at hi'
  have he : (noise v + A).det / (noise v).det = (1 + Dᴴ * A * D).det := by
    rw [hD, ← hi, ← Matrix.add_mul, ← Matrix.mul_add, det_mul, det_mul, div_eq_iff hd]
    linear_combination -(noise v + A).det * hi'
  have ht : (Dᴴ * A * D).trace = 3 * ∑ i, v i * A i i := by
    rw [hD, trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diag_apply, D, mul_diagonal, diagonal_mul]
    linear_combination A i i * hs i
  rw [he, ← ht]
  exact logdet_one_add (ha.conjTranspose_mul_mul_same D)

/-- The block covariance before shearing, in base-first order. -/
def covariance (μ : Measure ℝ) (v : ι → ℝ) (m : ι → ℝ → ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (Matrix.of fun _ _ => square μ id)
    (Matrix.of fun _ j => moment μ (m j)) (Matrix.of fun i _ => moment μ (m i))
    (noise v + gram μ m)

omit [Fintype ι] [DecidableEq ι] in
theorem residual_gram (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hm : ∀ i, MemLp (m i) 2 μ)
    (i j : ι) :
    gram μ (fun i => residual μ (m i)) i j =
      gram μ m i j - moment μ (m i) * (square μ id)⁻¹ * moment μ (m j) := by
  have first (x : ℝ) : residual μ (m i) x * residual μ (m j) x =
      residual μ (m i) x * m j x - fit μ (m j) * (x * residual μ (m i) x) := by
    unfold residual
    ring
  have second (x : ℝ) : residual μ (m i) x * m j x =
      m i x * m j x - fit μ (m i) * (x * m j x) := by
    unfold residual
    ring
  have hr := residual_mem hx (hm i)
  have i1 : Integrable (fun x => residual μ (m i) x * m j x) μ := hr.integrable_mul (hm j)
  have i2 : Integrable (fun x => x * residual μ (m i) x) μ := hx.integrable_mul hr
  have i3 : Integrable (fun x => m i x * m j x) μ := (hm i).integrable_mul (hm j)
  have i4 : Integrable (fun x => x * m j x) μ := hx.integrable_mul (hm j)
  simp only [gram, of_apply, first]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
  simp_rw [second]
  rw [integral_sub i3 (i4.const_mul _), integral_const_mul]
  have ho := orthogonal hx hp (hm i)
  unfold moment at ho
  rw [ho, mul_zero, sub_zero, fit, div_eq_mul_inv]
  rfl

/-- The Schur complement subtracts exactly the regression on the base. -/
theorem covariance_det (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hm : ∀ i, MemLp (m i) 2 μ)
    (v : ι → ℝ) :
    (covariance μ v m).det = square μ id *
      (noise v + gram μ (fun i => residual μ (m i))).det := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => square μ id
  let B : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (square μ id)⁻¹
  let _ : Invertible A := ⟨B, by ext; simp [A, B, Matrix.mul_apply, hp.ne'],
    by ext; simp [A, B, Matrix.mul_apply, hp.ne']⟩
  unfold covariance
  rw [det_fromBlocks₁₁ A, det_unique]
  congr 1
  apply congrArg Matrix.det
  ext i j
  simp only [show ⅟A = B from rfl, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Fintype.sum_unique, B, of_apply, residual_gram hx hp hm]
  ring

/-- The log determinant ratio in the gap difference. -/
def cost (μ : Measure ℝ) (v : ι → ℝ) (m : ι → ℝ → ℝ) : ℝ :=
  Real.log ((covariance μ v m).det / (square μ id * (noise v).det))

theorem cost_bound (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hm : ∀ i, MemLp (m i) 2 μ)
    (hv : ∀ i, 0 < v i) :
    cost μ v m ∈ Icc 0 (3 * ∑ i, v i * loss μ (m i)) := by
  unfold cost
  rw [covariance_det hx hp hm, mul_div_mul_left _ _ hp.ne']
  have h := (logdet_noise (gram_psd fun i => residual_mem hx (hm i)) hv).2
  simpa only [gram_diag, loss] using h

end Fibers.Stability
