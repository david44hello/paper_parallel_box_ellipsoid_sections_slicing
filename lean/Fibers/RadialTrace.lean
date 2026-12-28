-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.NegativeJensen
public import Fibers.Sign

@[expose] public section
noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Matrix.Norms.Operator Topology
namespace Fibers.RadialTrace
open Clock

variable {d : ℕ} {p : Profile d} {C B : Mat d} {x : ℝ}

theorem eigen_sq (hB : B.IsHermitian) :
    (B^2).trace = ∑ i, hB.eigenvalues i ^ 2 := by
  let U : Mat d := hB.eigenvectorUnitary
  have h : Uᵀ * B * U = diagonal hB.eigenvalues := by
    simpa only [U, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hB.conjStarAlgAut_star_eigenvectorUnitary
  have hu : Uᵀ * 1 * U = 1 := by
    rw [Matrix.mul_one]
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hs := Spectral.trace_pow_normalized hu B 2
  rw [inv_one,Matrix.one_mul,h,diagonal_pow,trace_diagonal] at hs
  exact hs

theorem relative_square (hC : Cᵀ * p.M x * C = 1) :
    p.slopeSq x = (((-1/2:ℝ) • (Cᵀ * p.dotM x * C))^2).trace := by
  rw [Profile.slopeSq,Spectral.trace_pow_normalized hC,smul_pow,trace_smul,smul_eq_mul]
  ring

theorem log_slope (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx' : 0 < x) (hC : Cᵀ * p.M x * C = 1)
    (hV : DifferentiableAt ℝ p.V x)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) :
    p.a x = ((-1/2:ℝ) • (Cᵀ * p.dotM x * C)).trace + p.z x * deriv p.V x := by
  let F : Mat d := Matrix.of fun i j => deriv (fun t => p.M t i j) x
  have hm : HasDerivAt p.M F x :=
    Det.hasDerivAt_matrix_iff.mpr fun i j => (hM i j).hasDerivAt
  have hdet := Det.hasDerivAt_logDet hm (reg.matrix x hx).det_pos.ne'
  have hlog : HasDerivAt (fun t => Real.log (p.h t))
      (((p.M x)⁻¹ * F).trace / 2 - deriv p.V x) x := by
    refine ((hdet.div_const 2).sub hV.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [axis_mem_nhds hx hx'] with t ht
    change Real.log (p.h t) = Real.log (p.M t).det / 2 - p.V t
    have he := Profile.D_eq_zero p reg rad ht
    unfold Profile.D at he
    linarith
  have he : p.dotM x = p.z x • F := rfl
  have hT := Spectral.trace_pow_normalized hC (p.dotM x) 1
  rw [pow_one,pow_one] at hT
  rw [Profile.a,hlog.deriv,trace_smul,← hT,he,Matrix.mul_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem potential_slope (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hx' : 0 < x) : 0 ≤ p.z x * deriv p.V x := by
  apply mul_nonneg (z_pos reg hx).le
  rw [← derivWithin_of_mem_nhds (axis_mem_nhds hx hx')]
  exact rad.increasing.derivWithin_nonneg

theorem density_tangent (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hC : Cᵀ * p.M x * C = 1)
    (hV : DifferentiableAt ℝ p.V x)
    {u : ℝ} (hu : 0 ≤ u) (hy : x + p.z x * u ∈ p.L.axis) :
    p.h (x+p.z x*u) / p.h x ≤ Real.exp (-u * (p.z x * deriv p.V x)) *
      Real.sqrt (Cᵀ * p.M (x+p.z x*u) * C).det := by
  have hxdet := (reg.matrix _ hx).det_pos
  have hv : p.V x + u*(p.z x * deriv p.V x) ≤ p.V (x+p.z x*u) := by
    rcases hu.eq_or_lt with he | hp
    · simp [← he]
    have ht := mul_pos (z_pos reg hx) hp
    have h := rad.convex.deriv_le_slope hx hy (lt_add_of_pos_right x ht) hV
    rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ ht] at h
    linarith only [h]
  have hc := congrArg Matrix.det hC
  rw [det_mul,det_mul,det_transpose,det_one] at hc
  have hj : (Cᵀ * p.M (x+p.z x*u) * C).det = (p.M (x+p.z x*u)).det / (p.M x).det := by
    rw [det_mul,det_mul,det_transpose,eq_div_iff hxdet.ne']
    linear_combination (p.M (x+p.z x*u)).det * hc
  rw [hj, Real.sqrt_div (reg.matrix _ hy).det_pos.le, rad.density _ hy,
    rad.density _ hx, mul_div_mul_comm, ← Real.exp_sub]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hv])) (by positivity)

theorem ae_diff {f : ℝ → ℝ} (reg : p.Regular) (hf : p.L.localAC f) :
    ∀ᵐ x ∂volume.restrict p.L.axis, DifferentiableAt ℝ f x := by
  have h (n : ℕ) := (hf _ (clock_mem reg (Nat.cast_nonneg n))).ae_differentiableAt
  rw [ae_restrict_iff' (measurableSet_axis _)]
  filter_upwards [ae_all_iff.mpr h] with x hx hx'
  obtain ⟨n,hn⟩ := exists_nat_gt (p.logSurvival x)
  have hb := clock_mem reg (Nat.cast_nonneg n)
  apply hx n
  rw [uIcc_of_le (axis_nonneg hb)]
  have hle := (strictMonoOn_clock reg).monotoneOn (logSurvival_nonneg reg hx')
    (Nat.cast_nonneg n) hn.le
  rw [clock_logSurvival reg hx'] at hle
  exact ⟨axis_nonneg hx',hle⟩

end Fibers.RadialTrace
