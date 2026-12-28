-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackBox

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

def rate (f : Fin d → ℝ → ℝ) (x : ℝ) (i : Fin d) := -deriv (f i) x / f i x

def total (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (x : ℝ) :=
  deriv V x + ∑ i, rate f x i

def squares (f : Fin d → ℝ → ℝ) (x : ℝ) := ∑ i, rate f x i ^ 2

structure Good (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (x : ℝ) : Prop where
  pot : DifferentiableAt ℝ V x
  width : ∀ i, DifferentiableAt ℝ (f i) x

namespace Box
variable (P : Stability.HalfProfile L V f)
include P

theorem good_ae : ∀ᵐ x, x ∈ Ico 0 L → Good V f x := by
  have h (i : Fin d) : MonotoneOn (-(f i)) (Ico 0 L) :=
    fun _ hx _ hy hxy => neg_le_neg (P.anti i hx hy hxy)
  filter_upwards [P.mono.ae_differentiableWithinAt_of_mem,
    ae_all_iff.mpr fun i => (h i).ae_differentiableWithinAt_of_mem,
    volume.ae_ne (0:ℝ)] with t hv hf hn ht
  have hh := Ico_mem_nhds (ht.1.lt_of_ne hn.symm) ht.2
  exact ⟨(hv ht).differentiableAt hh, fun i => by
    simpa using ((hf i ht).differentiableAt hh).neg⟩

theorem log_derivative (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) :
    HasDerivAt (fun t => log (Stability.density V f t)) (-total V f x) x := by
  have he : (fun t => log (Stability.density V f t)) =ᶠ[𝓝 x]
      (fun t => -V t + ∑ i, log (f i t)) := by
    filter_upwards [Ico_mem_nhds h0 hx.2] with t ht
    rw [Stability.density, Real.log_mul (exp_pos _).ne'
      (Finset.prod_ne_zero_iff.mpr fun i _ => (P.pos i t ht).ne'), log_exp,
      log_prod (fun i _ => (P.pos i t ht).ne')]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hs : HasDerivAt (fun t => ∑ i, log (f i t)) (∑ i, deriv (f i) x / f i x) x :=
    HasDerivAt.fun_sum fun i _ => (hg.width i).hasDerivAt.log (P.pos i x hx).ne'
  refine (hg.pot.hasDerivAt.neg.add hs).congr_deriv ?_
  simp only [total, rate, neg_div, Finset.sum_neg_distrib]
  ring

theorem density_deriv (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) :
    HasDerivAt (Stability.density V f) (-total V f x * Stability.density V f x) x := by
  have hd := (log_derivative P hx hg h0).exp
  rw [Real.exp_log (density_pos P hx), mul_comm] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ico_mem_nhds h0 hx.2] with t ht
  exact (Real.exp_log (density_pos P ht)).symm

theorem a_eq (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) :
    (box L V f).a x = (box L V f).z x * total V f x := by
  change -((box L V f).z x * deriv (fun t => log (Stability.density V f t)) x) = _
  rw [(log_derivative P hx hg h0).deriv, mul_neg, neg_neg]

theorem derivV_nonneg (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) : 0 ≤ deriv V x := by
  have h := P.convex.slope_le_deriv ⟨le_rfl, P.len⟩ hx h0 hg.pot
  rw [slope_def_field] at h
  exact (div_nonneg (sub_nonneg.mpr (P.mono ⟨le_rfl, P.len⟩ hx h0.le)) (sub_nonneg.mpr h0.le)).trans h

theorem rate_nonneg (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x) (i : Fin d) :
    0 ≤ rate f x i := by
  have h := (P.conc i).deriv_le_slope ⟨le_rfl, P.len⟩ hx h0 (hg.width i)
  rw [slope_def_field] at h
  have hn := h.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (P.anti i ⟨le_rfl, P.len⟩ hx h0.le)) (sub_nonneg.mpr h0.le))
  exact div_nonneg (neg_nonneg.mpr hn) (P.pos i x hx).le

theorem tangentV (hx : x ∈ Ico 0 L) (hg : Good V f x) (hy : y ∈ Ico 0 L) (hxy : x ≤ y) :
    deriv V x * (y - x) ≤ V y - V x := by
  rcases hxy.eq_or_lt with rfl | hh
  · simp
  have h := P.convex.deriv_le_slope hx hy hh hg.pot
  rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hh)] at h

theorem tangent (hx : x ∈ Ico 0 L) (hg : Good V f x) (hy : y ∈ Ico 0 L)
    (hxy : x ≤ y) (i : Fin d) :
    f i y ≤ f i x * (1 - rate f x i * (y - x)) := by
  rcases hxy.eq_or_lt with rfl | hh
  · simp
  have h := (P.conc i).slope_le_deriv hx hy hh (hg.width i)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hh)] at h
  rw [rate, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (P.pos i x hx).ne']
  linarith

omit P in
theorem dot (L : ℝ) (hg : Good V f x) :
    (box L V f).dotM x = Matrix.diagonal fun i =>
      (box L V f).z x * (2 * f i x * deriv (f i) x) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Profile.dotM, Matrix.of_apply, box, Matrix.diagonal_apply_eq]
    rw [show deriv (fun t => f i t ^ 2) x = _ from ((hg.width i).hasDerivAt.pow 2).deriv]
    norm_num
  simp [Profile.dotM, box, h]

theorem slope_eq (hx : x ∈ Ico 0 L) (hg : Good V f x) :
    (box L V f).slopeSq x = (box L V f).z x ^ 2 * squares f x := by
  let p := box L V f
  have hinv : (p.M x)⁻¹ = Matrix.diagonal fun i => (f i x ^ 2)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    change Matrix.diagonal _ * Matrix.diagonal (fun i => f i x ^ 2) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (pow_ne_zero _ (P.pos i x hx).ne')
  rw [Profile.slopeSq, hinv, dot L hg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_pow,
    Matrix.trace_diagonal, squares, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hh := P.pos i x hx
  simp only [Pi.pow_apply, rate]
  field_simp
  ring

end Box

end Fibers.Slack
