-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityCost

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

variable {ι : Type*} [Fintype ι] {L θ K : ℝ} {V : ℝ → ℝ} {f m : ι → ℝ → ℝ}

def v (μ : Measure ℝ) (f : ι → ℝ → ℝ) (i : ι) := 1 + delta μ (f i)

/-- Centered gap in the scalar formula from Section 5. -/
def centeredGap (μ : Measure ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) :=
  Real.log (Real.exp (2 * ∫ x, V x ∂μ) * (∏ i, v μ f i) / (3 * square μ id))

variable [DecidableEq ι]

/-- The gap using the unsheared block covariance. The common entropy contribution
in these units is 2 E V minus (d+1) log 3. -/
def gap (μ : Measure ℝ) (V : ℝ → ℝ) (f m : ι → ℝ → ℝ) :=
  2 * (∫ x, V x ∂μ) - ((Fintype.card ι : ℝ) + 1) * Real.log 3 -
    Real.log (covariance μ (v μ f) m).det

namespace Profile

variable (P : Profile L V f)
include P

theorem v_pos (i : ι) : 0 < v (base L V f) f i :=
  add_pos_of_pos_of_nonneg zero_lt_one (P.width i).delta_bounds.1

theorem centered_eq (j : ι) :
    centeredGap (base L V f) V f =
      2 * (∫ x, V x ∂base L V f) - ((Fintype.card ι : ℝ) + 1) * Real.log 3 -
      Real.log (square (base L V f) id * (noise (v (base L V f) f)).det) := by
  let μ := base L V f
  have hq : 0 < square μ id := (P.width j).square_id
  have ht : 0 < ∏ i, v μ f i := Finset.prod_pos (fun i _ => P.v_pos i)
  have hs : (noise (v μ f)).det = 1 / (3 ^ Fintype.card ι * ∏ i, v μ f i) := by
    rw [noise, Matrix.det_diagonal, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    simp
  change Real.log (Real.exp (2 * ∫ x, V x ∂μ) * (∏ i, v μ f i) / (3 * square μ id)) =
    2 * (∫ x, V x ∂μ) - ((Fintype.card ι : ℝ) + 1) * Real.log 3 -
      Real.log (square μ id * (noise (v μ f)).det)
  rw [hs, Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hq.ne',
    Real.log_mul hq.ne' (by positivity), Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_mul (by positivity) ht.ne', Real.log_pow]
  ring

variable (C : Curvature L θ f m)
include C

theorem gap_difference (j : ι) :
    centeredGap (base L V f) V f - gap (base L V f) V f m =
      cost (base L V f) (v (base L V f) f) m := by
  let μ := base L V f
  have hp : 0 < square μ id := (P.width j).square_id
  have hx : MemLp id 2 μ := (P.width j).mem_id
  have hn : 0 < (noise (v μ f)).det := by
    rw [noise, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => by have : 0 < v μ f i := P.v_pos i; positivity
  have hc : 0 < (covariance μ (v μ f) m).det := by
    rw [covariance_det hx hp (P.center_mem C)]
    exact mul_pos hp ((div_pos_iff_of_pos_right hn).mp
      (logdet_noise (gram_psd fun i => residual_mem hx (P.center_mem C i)) P.v_pos).1)
  rw [P.centered_eq j, gap, cost, Real.log_div hc.ne' (mul_pos hp hn).ne']
  ring

/-- The cost bound before using any lower bound on the centered gap. -/
theorem center_cost (j : ι) :
    centeredGap (base L V f) V f - gap (base L V f) V f m ∈
      Icc 0 (18 * θ ^ 2 * initial (xi (base L V f) V f) (delta (base L V f) (f j))) := by
  rw [P.gap_difference C j]
  exact P.curvature_cost C j

/-- This deduction uses the initial slack estimate proved in the library.
With its constant K, the fitted width estimate has constant 3K. -/
theorem comparison (j : ι)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f) :
    centeredGap (base L V f) V f - gap (base L V f) V f m ∈
      Icc 0 (6 * (3 * K) * θ ^ 2 * centeredGap (base L V f) V f) := by
  have hc := P.center_cost C j
  exact ⟨hc.1, hc.2.trans (by linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg θ)])⟩

theorem half_gap (j : ι) (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) :
    0 ≤ centeredGap (base L V f) V f ∧
      centeredGap (base L V f) V f / 2 ≤ gap (base L V f) V f m := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    loss_nonneg (base L V f) (deficit (f i)))
  have hw := P.width_losses j
  have hg := nonneg_of_mul_nonneg_right (show 0 ≤ K * centeredGap (base L V f) V f by
    linarith only [hw, hn, hs]) hk
  exact ⟨hg, by linarith only [(P.comparison C j hs).2, mul_le_mul_of_nonneg_right ht hg]⟩

theorem zero_center (i : ι) (hi : loss (base L V f) (m i) = 0) :
    ∀ x ∈ Ico 0 L, m i x = fit (base L V f) (m i) * x := by
  let μ := base L V f
  have hx : MemLp id 2 μ := (P.width i).mem_id
  have hh := residual_mem hx (P.center_mem C i)
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg _) hh.integrable_sq).mp hi
  have he : m i =ᵐ[volume.restrict (Ioo 0 L)] fun x => fit μ (m i) * x := by
    apply (P.width i).ae_iff.mp
    filter_upwards [ha] with x h
    change residual μ (m i) x ^ 2 = 0 at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  have heq := Measure.eqOn_open_of_ae_eq he isOpen_Ioo (P.center_cont C i)
    (continuousOn_const.mul continuousOn_id)
  intro x hx'
  rcases hx'.1.eq_or_lt with h | h
  · simp [← h, C.zero]
  exact heq ⟨h, hx'.2⟩

theorem zero_gap (j : ι) (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) (hz : gap (base L V f) V f m = 0) :
    centeredGap (base L V f) V f = 0 ∧
      ∀ i, ∃ c : ℝ, ∀ x ∈ Ico 0 L, m i x = c * x := by
  obtain ⟨hg, hc⟩ := P.half_gap C j hk hs ht
  have h0 : centeredGap (base L V f) V f = 0 := by linarith
  rw [h0, mul_zero] at hs
  have hw : ∑ i, loss (base L V f) (deficit (f i)) ≤ 0 := by
    linarith only [P.width_losses j, hs]
  have hm := (P.center_losses C).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hw)
  refine ⟨h0, fun i => ⟨fit (base L V f) (m i), P.zero_center C i ?_⟩⟩
  exact le_antisymm ((Finset.single_le_sum (fun k _ => loss_nonneg (base L V f) (m k))
    (Finset.mem_univ i)).trans hm) (loss_nonneg _ _)

end Profile

/-- An absolute positive threshold once the centered comparison constant is fixed. -/
theorem exists_threshold (K : ℝ) (hk : 0 < K) :
    ∃ θ ∈ Ioc (0 : ℝ) 1, 6 * (3 * K) * θ ^ 2 ≤ 1 / 2 := by
  refine ⟨1 / (6 * (K + 1)), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  field_simp
  nlinarith

end Fibers.Stability
