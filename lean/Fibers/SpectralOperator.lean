-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Spectral

@[expose] public section
/-! The relative operator bound and its equality case in Theorem 2.1. -/

noncomputable section
open Matrix
open scoped Matrix

namespace Fibers.Spectral

variable {d : ℕ} {M V : Mat d} {a : ℝ} {x : Vec d}

/-- In normalized coordinates the relative trace is a sum of squares of entries. -/
theorem relative_trace_sq (hM : M.PosDef) (hV : V.IsSymm) :
    0 ≤ ((M⁻¹ * V) ^ 2).trace ∧ (((M⁻¹ * V) ^ 2).trace = 0 → V = 0) := by
  have hlo : (M - M).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  have hhi : (2 • M - M).PosSemidef := by
    rw [two_smul, add_sub_cancel_right]
    exact hM.posSemidef
  obtain ⟨T, _, ht, _, _⟩ := exists_congruence hM hM hlo hhi
  let B := Tᵀ * V * T
  have hB : Bᴴ = B := by
    unfold B
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hV.eq, Matrix.mul_assoc]
  have he : ((M⁻¹ * V) ^ 2).trace = (Bᴴ * B).trace := by
    rw [trace_pow_normalized ht, hB, sq]
  rw [he, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self B).trace_nonneg, fun hz => ?_⟩
  have hleft : M * T * Tᵀ = 1 := by rw [mul_eq_one_comm, ← Matrix.mul_assoc, ht]
  have hright : T * (Tᵀ * M) = 1 := mul_eq_one_comm.mpr ht
  calc
    V = (M * T * Tᵀ) * V * (T * (Tᵀ * M)) := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
    _ = (M * T) * B * (Tᵀ * M) := by simp only [B, Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

private theorem trace_sq_add (A B : Mat d) (c : ℝ) :
    ((c • A + B) ^ 2).trace =
      c ^ 2 * (A ^ 2).trace + 2 * c * (A * B).trace + (B ^ 2).trace := by
  simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_add, trace_smul, smul_eq_mul, trace_mul_comm B A]
  ring

/-- The cross term in the square with the rank-one correction is the quadratic form of V. -/
private theorem trace_sq_shift (hM : M.PosDef) (V : Mat d) (x : Vec d) (c : ℝ) :
    ((M⁻¹ * (c • V + vecMulVec (M *ᵥ x) (M *ᵥ x))) ^ 2).trace =
      c ^ 2 * ((M⁻¹ * V) ^ 2).trace + 2 * c * (x ⬝ᵥ V *ᵥ x) + (x ⬝ᵥ M *ᵥ x) ^ 2 := by
  have hu := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hcross : (M⁻¹ * V * vecMulVec x (M *ᵥ x)).trace = x ⬝ᵥ V *ᵥ x := by
    rw [mul_vecMulVec, trace_vecMulVec, ← dotProduct_transpose_mulVec, hM.isHermitian.isSymm.eq,
      mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv M hu, Matrix.one_mul]
  have hs : ((vecMulVec x (M *ᵥ x)) ^ 2).trace = (x ⬝ᵥ M *ᵥ x) ^ 2 := by
    rw [sq, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (M *ᵥ x) x, sq]
  rw [Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, mulVec_mulVec, nonsing_inv_mul M hu,
    one_mulVec, trace_sq_add, hcross, hs]

private theorem shift_symmetric (hV : V.IsSymm) (y : Vec d) (c : ℝ) :
    (c • V + vecMulVec y y).IsSymm :=
  (hV.smul c).add (transpose_vecMulVec y y)

private theorem trace_sq_le_one (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a)) :
    ((M⁻¹ * V) ^ 2).trace ≤ 1 := by
  nlinarith [sq_nonneg (2 * a - 1)]

/-- The lower operator bound. The slope hypothesis already implies the needed scalar bound. -/
theorem operator_bound (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a)) : (V + M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hV.add hM.isHermitian.isSymm)) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < x ⬝ᵥ M *ᵥ x := by simpa using hM.dotProduct_mulVec_pos hx
  let c := x ⬝ᵥ M *ᵥ x
  have hn := (relative_trace_sq hM (shift_symmetric hV (M *ᵥ x) c)).1
  rw [trace_sq_shift hM] at hn
  rw [star_trivial, add_mulVec, dotProduct_add]
  apply nonneg_of_mul_nonneg_right _ hpos
  dsimp [c] at hn
  nlinarith only [hn, mul_le_mul_of_nonneg_left (trace_sq_le_one hs) (sq_nonneg (x ⬝ᵥ M *ᵥ x))]

/-- The upper bound follows by reversing the derivative. -/
theorem operator_upper_bound (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a)) : (M - V).PosSemidef := by
  rw [sub_eq_add_neg, add_comm]
  apply operator_bound (a := a) hM hV.neg
  rwa [Matrix.mul_neg, neg_sq]

private theorem rank_one_of_outer {u v : Vec d} (he : V = vecMulVec u v) (hne : V ≠ 0) :
    V.rank = 1 := by
  have hle : V.rank ≤ 1 := he.symm ▸ rank_vecMulVec_le u v
  have hne' : V.rank ≠ 0 := by
    intro hz
    rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
    exact hne (mulVecLin_injective (hz.trans mulVecLin_zero.symm))
  omega

/-- Equality for a fixed nonzero direction, which need not stay unit as M varies. -/
theorem operator_saturation_of_ne_zero (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a))
    (hx : x ≠ 0) (hv : |x ⬝ᵥ V *ᵥ x| = x ⬝ᵥ M *ᵥ x) :
    a = 1 / 2 ∧ V.rank = 1 ∧
      V = (x ⬝ᵥ V *ᵥ x)⁻¹ • vecMulVec (M *ᵥ x) (M *ᵥ x) := by
  let t := x ⬝ᵥ V *ᵥ x
  let P := vecMulVec (M *ᵥ x) (M *ᵥ x)
  have hpos : 0 < x ⬝ᵥ M *ᵥ x := by simpa using hM.dotProduct_mulVec_pos hx
  have ht : t ≠ 0 := abs_pos.mp (hv.symm ▸ hpos)
  obtain ⟨hn, hz⟩ := relative_trace_sq hM (shift_symmetric hV (M *ᵥ x) (-t))
  have he : ((M⁻¹ * ((-t) • V + P)) ^ 2).trace = t ^ 2 * (((M⁻¹ * V) ^ 2).trace - 1) := by
    unfold P t
    rw [trace_sq_shift hM, ← hv, sq_abs]
    ring
  rw [he] at hn hz
  have heq := le_antisymm (trace_sq_le_one hs)
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (sq_pos_of_ne_zero ht)))
  have ha : a = 1 / 2 := by nlinarith [sq_nonneg (2 * a - 1)]
  have hp : t • V = P := by
    have h := hz (by rw [heq, sub_self, mul_zero])
    rw [neg_smul, neg_add_eq_zero] at h
    exact h
  have hform : V = t⁻¹ • P := by rw [← hp, inv_smul_smul₀ ht]
  have hne : V ≠ 0 := by
    intro hzV
    exact ht (by simp [t, hzV])
  refine ⟨ha, ?_, hform⟩
  unfold P at hform
  rw [← smul_vecMulVec] at hform
  exact rank_one_of_outer hform hne

/-- Either sign of saturation determines the full derivative. The direction is unit
for the quadratic form of M, and the signed value is the coefficient of the outer product. -/
theorem operator_saturation (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a))
    (hx : x ⬝ᵥ M *ᵥ x = 1) (hv : |x ⬝ᵥ V *ᵥ x| = 1) :
    a = 1 / 2 ∧ V.rank = 1 ∧
      V = (x ⬝ᵥ V *ᵥ x) • vecMulVec (M *ᵥ x) (M *ᵥ x) := by
  have hne : x ≠ 0 := by intro h; simp [h] at hx
  have hi : (x ⬝ᵥ V *ᵥ x)⁻¹ = x ⬝ᵥ V *ᵥ x :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, ← sq_abs, hv, one_pow])
  rw [← hi] -- use the coefficient in the unnormalized formula
  exact operator_saturation_of_ne_zero hM hV hs hne (hv.trans hx.symm)

/-- Equality in the lower bound gives the negative rank-one form. -/
theorem operator_lower_saturation (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a))
    (hx : x ⬝ᵥ M *ᵥ x = 1) (hv : x ⬝ᵥ V *ᵥ x = -1) :
    a = 1 / 2 ∧ V.rank = 1 ∧ V = -vecMulVec (M *ᵥ x) (M *ᵥ x) := by
  simpa only [hv, neg_one_smul] using operator_saturation hM hV hs hx (by rw [hv, abs_neg, abs_one])

/-- An arbitrary nonzero null direction of the lower bound gives the fixed-direction
formula used in the rigidity argument. -/
theorem operator_eq_of_null (hM : M.PosDef) (hV : V.IsSymm)
    (hs : ((M⁻¹ * V) ^ 2).trace / 4 ≤ a * (1 - a))
    (hx : x ≠ 0) (hv : x ⬝ᵥ (V + M) *ᵥ x = 0) :
    a = 1 / 2 ∧ V.rank = 1 ∧
      V = -((x ⬝ᵥ M *ᵥ x)⁻¹ • vecMulVec (M *ᵥ x) (M *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, add_eq_zero_iff_eq_neg] at hv
  have hp : 0 < x ⬝ᵥ M *ᵥ x := by simpa using hM.dotProduct_mulVec_pos hx
  have he : |x ⬝ᵥ V *ᵥ x| = x ⬝ᵥ M *ᵥ x := by rw [hv, abs_neg, abs_of_pos hp]
  simpa only [hv, inv_neg, neg_smul] using operator_saturation_of_ne_zero hM hV hs hx he

open MeasureTheory Filter
open scoped Topology

private theorem axis_measurable (L : Length) : MeasurableSet L.axis := by
  cases L
  · exact measurableSet_Ico
  · exact measurableSet_Ici

private theorem axis_mem_nhds {L : Length} {x : ℝ} (hx : x ∈ L.axis) (hx0 : x ≠ 0) :
    L.axis ∈ 𝓝 x := by
  cases L with
  | finite b =>
    change 0 ≤ x ∧ x < b at hx
    exact Ico_mem_nhds (hx.1.lt_of_ne hx0.symm) hx.2
  | infinite =>
    change 0 ≤ x at hx
    exact Ici_mem_nhds (lt_of_le_of_ne hx hx0.symm)

/-- The derivative in a regular profile is symmetric almost everywhere. At an
interior point the two entry functions agree on a neighborhood, which suffices
for equality of their derivatives even without a differentiability assumption. -/
theorem dotM_isSymm_ae {p : Profile d} (reg : p.Regular) :
    ∀ᵐ x ∂volume.restrict p.L.axis, (p.dotM x).IsSymm := by
  filter_upwards [ae_restrict_mem (axis_measurable p.L), Measure.ae_ne _ 0] with x hx hx0
  refine IsSymm.ext fun i j => ?_
  have he : (fun t => p.M t j i) =ᶠ[𝓝 x] (fun t => p.M t i j) := by
    filter_upwards [axis_mem_nhds hx hx0] with t ht
    exact (reg.matrix t ht).isHermitian.isSymm.apply i j
  exact congrArg (p.z x * ·) he.deriv_eq

/-- The two pointwise estimates on the profile axis, with the basis chosen
after fixing the point. No measurable choice of the basis is required. -/
theorem profile_bounds_ae {p : Profile d} (reg : p.Regular) (cond : p.Conditions) :
    ∀ᵐ x ∂volume.restrict p.L.axis, (p.dotM x + p.M x).PosSemidef ∧
      ∀ T : Mat d, Tᵀ * p.M x * T = 1 →
        ∑ i, alpha T (p.dotM x) i ^ 2 ≤ p.a x * (1 - p.a x) := by
  filter_upwards [ae_restrict_mem (axis_measurable p.L), dotM_isSymm_ae reg,
    cond.slope] with x hx hv hs
  exact ⟨operator_bound (reg.matrix x hx) hv hs, fun _ ht => (sum_alpha_sq_le ht hv).trans hs⟩

end Fibers.Spectral
