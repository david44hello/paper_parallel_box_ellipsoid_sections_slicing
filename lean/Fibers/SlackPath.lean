-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackTangent

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

def increments (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (t : ℝ) : Vec d :=
  deltaAt L V f ((box L V f).clock t)

def slopes (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (t : ℝ) : Vec d :=
  alphaAt L V f ((box L V f).clock t)

def frame (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (t : ℝ) : Mat d :=
  Matrix.diagonal fun i => (f i ((box L V f).clock t))⁻¹

def curve (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) :=
  (box L V f).tailData.path (increments L V f) (slopes L V f)

namespace Box

variable (P : Stability.HalfProfile L V f) (j : Fin d) {t : ℝ}
include P j

theorem fixed_frame (t : ℝ) (ht : 0 ≤ t) :
    (box L V f).tailData.Frame t (increments L V f t) (frame L V f t) := by
  let p := box L V f
  let x := p.clock t
  have hx : x ∈ Ico 0 L := clock_mem (regular P j) ht
  have hp (i : Fin d) := P.pos i x hx
  have hr := tail_reg P j
  constructor
  · intro i
    have hi := avg_sq_pos P hx i
    have hh := (hr.lower t ht).diag_nonneg (i := i)
    change 0 ≤ (2 • p.A x - p.M x) i i at hh
    change 0 ≤ (2 • (box L V f).A x - Matrix.diagonal (fun k => f k x ^ 2)) i i at hh
    rw [avg_diag] at hh
    simp only [Matrix.sub_apply, Matrix.add_apply, two_smul, Matrix.diagonal_apply_eq] at hh
    change f i x ^ 2 / (box L V f).avg x (fun u => f i u ^ 2) - 1 ∈ Icc (0:ℝ) 1
    constructor
    · exact sub_nonneg.mpr ((one_le_div hi).mpr (avg_le P hx i))
    rw [sub_le_iff_le_add, div_le_iff₀ hi]
    linarith
  · change (Matrix.diagonal (fun i => (f i x)⁻¹))ᵀ *
      Matrix.diagonal (fun i => f i x ^ 2) * Matrix.diagonal (fun i => (f i x)⁻¹) = 1
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    have := hp i
    field_simp
  change (Matrix.diagonal (fun i => (f i x)⁻¹))ᵀ *
      (box L V f).A x * Matrix.diagonal (fun i => (f i x)⁻¹) = _
  rw [avg_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (f i x)⁻¹ * p.avg x (fun t => f i t ^ 2) * (f i x)⁻¹ =
    (1 + (f i x ^ 2 / p.avg x (fun t => f i t ^ 2) - 1))⁻¹
  rw [add_sub_cancel, inv_div]
  ring

theorem curve_regular : (curve L V f).Regular := by
  have reg := regular P j
  have cond := conditions P j
  have fr := fixed_frame P j
  obtain ⟨α, hr⟩ := (tail_reg P j).normalized fr
  refine ⟨hr.first, hr.second, hr.average, hr.defect, hr.total, hr.gap, hr.squares,
    hr.moments, hr.gaps, hr.increments, ?_⟩
  filter_upwards [tail_motion reg cond, good_clock P j, volume.ae_ne (0:ℝ)] with u he hg hn hu
  obtain ⟨hv, _, hs⟩ := he hu
  have hpos := hu.lt_of_ne hn.symm
  have hx := clock_mem reg hu
  unfold curve
  apply hv.motion _ (fr u hu)
  · intro i
    rw [dot L (hg hu), frame, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    have hp := P.pos i _ hx
    unfold slopes alphaAt rate
    field_simp
  · rw [slope_eq P hx (hg hu), squares, Finset.mul_sum] at hs
    simpa only [slopes, alphaAt, mul_pow] using! hs
  filter_upwards [lt_mem_nhds hpos] with v hv
  exact ⟨_, fr v hv.le⟩

omit j in
theorem square_cont (i : Fin d) :
    ContinuousOn (fun y => f i y ^ 2) (box L V f).L.axis := by
  simpa only [box, Matrix.diagonal_apply_eq] using continuousOn_entry (regular P i) i i

omit j in
theorem increment_ac (i : Fin d) : RayAC (fun u => increments L V f u i) 0 := by
  have reg := regular P i
  have hf := comp_ac reg (acF P i)
  have ha := avg_ac reg (square_cont P i) (int_sq P i)
  have hh := ((hf.mul hf).div ha (fun _ ht => avg_sq_pos P (clock_mem reg ht) i)).sub
    (RayAC.const 1)
  simpa only [increments, deltaAt, pow_two] using hh

theorem increment_motion (ht : 0 < t) (hg : Good V f ((box L V f).clock t)) (i : Fin d) :
    HasDerivAt (fun u => increments L V f u i)
      ((1 + increments L V f t i) * (increments L V f t i - 2 * slopes L V f t i)) t := by
  have reg := regular P j
  have hx := clock_mem reg ht.le
  have ha := avg_derivative reg (square_cont P i) (int_sq P i) ht
  have hf := (hg.width i).hasDerivAt.comp t (hasDerivAt_clock reg ht)
  have hn := avg_sq_pos P hx i
  have hp := P.pos i _ hx
  refine (((hf.pow 2).div ha hn.ne').sub_const 1).congr_deriv ?_
  simp only [Function.comp_apply, increments, slopes, alphaAt, deltaAt, rate]
  norm_num
  field_simp
  ring

theorem star_eq (ht : 0 ≤ t) :
    (curve L V f).Dstar t = 2 * ((box L V f).avg ((box L V f).clock t) V -
      V ((box L V f).clock t)) := by
  rw [Path.Dstar, show (curve L V f).D t = 0 from defect P (clock_mem (regular P j) ht),
    zero_add]
  rfl

/-- The full hypotheses of the short-time argument follow from the original widths. -/
theorem diagonal : Diagonal (curve L V f) := by
  have reg := regular P j
  refine ⟨curve_regular P j, fun t ht => defect P (clock_mem reg ht),
    ⟨2, ?_⟩, increment_ac P, ?_⟩
  · intro t ht
    rw [star_eq P j ht]
    linarith only [mean_V P j ht]
  filter_upwards [good_clock P j, volume.ae_ne (0:ℝ)] with t hg hn ht
  have ht' := ht.lt_of_ne hn.symm
  have hx := clock_mem reg ht
  have h0 := clock_pos reg ht'
  have hm := mean_id P j ht
  refine ⟨increment_motion P j ht' (hg ht), fun i =>
    ⟨mul_nonneg (z_pos reg hx).le (rate_nonneg P hx (hg ht) h0 i),
      tangent_width P hx (hg ht) h0 hm i⟩, ?_⟩
  rw [star_eq P j ht]
  change (box L V f).a ((box L V f).clock t) - (∑ i, slopes L V f t i) ∈ _
  simp only [slopes, alphaAt, a_eq P hx (hg ht) h0, total, mul_add, Finset.mul_sum,
    add_sub_cancel_right]
  constructor
  · exact mul_nonneg (z_pos reg hx).le (derivV_nonneg P hx (hg ht) h0)
  linarith only [tangent_V P j hx (hg ht) h0 hm, avg_ge P j hx]

end Box

end Fibers.Slack
