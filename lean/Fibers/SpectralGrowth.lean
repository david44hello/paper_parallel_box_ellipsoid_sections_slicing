-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ClockAC
public import Fibers.SpectralOperator

@[expose] public section
/-! Growth of the matrix in survival time, the half bound and equality. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Matrix Topology

namespace Fibers.Spectral
open Global

variable {d : ℕ} {p : Profile d} {τ s : ℝ}

private def quad (b : Vec d) (B : Mat d) : ℝ := b ⬝ᵥ B *ᵥ b

private theorem quad_sub (b : Vec d) (B C : Mat d) :
    quad b (B - C) = quad b B - quad b C := by
  rw [quad, Matrix.sub_mulVec, dotProduct_sub]
  rfl

private theorem quad_smul (b : Vec d) (B : Mat d) (r : ℝ) :
    quad b (r • B) = r * quad b B := by
  rw [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

private theorem quad_ac (reg : p.Regular) (b : Vec d) :
    RayAC (fun t => quad b (p.M (p.clock t))) 0 := by
  unfold quad Matrix.mulVec dotProduct
  refine RayAC.sum _ (fun i t => b i * ∑ j, p.M (p.clock t) i j * b j) fun i => ?_
  apply (RayAC.const (b i)).mul
  exact RayAC.sum _ (fun j t => p.M (p.clock t) i j * b j)
    fun j => (Clock.comp_ac reg (reg.ac_M i j)).mul (RayAC.const (b j))

private theorem quad_deriv (reg : p.Regular) (b : Vec d) :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (fun u => quad b (p.M (p.clock u)))
      (quad b (p.dotM (p.clock t))) t := by
  have hd : ∀ᵐ t : ℝ, ∀ i j, 0 ≤ t →
      HasDerivAt (fun u => p.M (p.clock u) i j) (p.dotM (p.clock t) i j) t :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Clock.ae_derivative reg (reg.ac_M i j)
  filter_upwards [hd] with t ht ht0
  unfold quad Matrix.mulVec dotProduct
  refine HasDerivAt.fun_sum fun i _ => ?_
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_sum fun j _ => (ht i j ht0).mul_const (b j)

private theorem monotone_of_ray_deriv {f : ℝ → ℝ} (hf : RayAC f 0)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → 0 ≤ deriv f t) : MonotoneOn f (Ici 0) := by
  intro x hx y _ hxy
  have hac := hf.tail hx y hxy
  have hi := intervalIntegral.integral_mono_ae_restrict hxy (intervalIntegrable_const (c := 0))
    hac.intervalIntegrable_deriv ((ae_restrict_iff' measurableSet_Icc).mpr (by
      filter_upwards [hd] with t ht ht'
      exact ht (le_trans hx ht'.1)))
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_zero] at hi
  exact sub_nonneg.mp hi

private theorem quad_mono (reg : p.Regular) (cond : p.Conditions) (b : Vec d) :
    MonotoneOn (fun t => exp t * quad b (p.M (p.clock t))) (Ici 0) := by
  have hid : RayAC (fun t => t) 0 :=
    fun _ _ => LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  refine monotone_of_ray_deriv (hid.exp.mul (quad_ac reg b)) ?_
  filter_upwards [quad_deriv reg b, Clock.ae_clock reg (profile_bounds_ae reg cond)]
    with t hd hb ht
  rw [((Real.hasDerivAt_exp t).fun_mul (hd ht)).deriv]
  have hq := (hb ht).1.dotProduct_mulVec_nonneg b
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, add_comm] at hq
  rw [← mul_add]
  exact mul_nonneg (exp_pos _).le hq

private theorem quad_growth (reg : p.Regular) (cond : p.Conditions)
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (b : Vec d) :
    exp (-s) * quad b (p.M (p.clock τ)) ≤ quad b (p.M (p.clock (τ + s))) := by
  have h := quad_mono reg cond b (show τ ∈ Ici 0 from hτ)
    (show τ + s ∈ Ici 0 from add_nonneg hτ hs) (le_add_of_nonneg_right hs)
  dsimp only at h
  rw [exp_add, mul_assoc, mul_le_mul_iff_right₀ (exp_pos τ)] at h
  rwa [exp_neg, inv_mul_le_iff₀ (exp_pos s)]

/-- Integrating the lower operator bound along the clock. -/
theorem matrix_growth (reg : p.Regular) (cond : p.Conditions) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    (p.M (p.clock (τ + s)) - exp (-s) • p.M (p.clock τ)).PosSemidef := by
  have hm := (reg.matrix _ (Clock.clock_mem reg hτ)).isHermitian
  have hn := (reg.matrix _ (Clock.clock_mem reg (add_nonneg hτ hs))).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hn.sub (hm.smul (IsSelfAdjoint.of_nonneg (exp_pos _).le))) fun b => ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  exact sub_nonneg.mpr (quad_growth reg cond hτ hs b)

private theorem integral_quad {μ : Measure ℝ} (F : ℝ → Mat d) (b : Vec d)
    (hi : ∀ i j, Integrable (fun t => F t i j) μ) :
    Integrable (fun t => quad b (F t)) μ ∧
      (∫ t, quad b (F t) ∂μ) = quad b (Matrix.of fun i j => ∫ t, F t i j ∂μ) := by
  have hrow (i : Fin d) : Integrable (fun t => b i * ∑ j, F t i j * b j) μ :=
    (integrable_finsetSum Finset.univ fun j _ => (hi i j).mul_const (b j)).const_mul (b i)
  simp only [quad, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hrow i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hi i j).mul_const (b j))]
  simp only [integral_mul_const]

variable (reg : p.Regular) (cond : p.Conditions)
  (hi : ∀ i j, IntegrableOn (fun t => p.h t * p.M t i j) p.L.axis)

include reg hi in
private theorem avg_quad (hτ : 0 ≤ τ) (b : Vec d) :
    IntegrableOn (fun s => exp (-s) * quad b (p.M (p.clock (τ + s)))) (Ici 0) ∧
      (∫ s in Ici (0 : ℝ), exp (-s) * quad b (p.M (p.clock (τ + s)))) =
        quad b (p.A (p.clock τ)) := by
  let F : ℝ → Mat d := fun s => exp (-s) • p.M (p.clock (τ + s))
  have hiF (i j : Fin d) : Integrable (fun s => F s i j) (volume.restrict (Ici 0)) := by
    apply (Clock.integrableOn_clock_iff reg hτ (fun t => p.M t i j)).mp
    rw [Clock.tail_eq_inter p.L (Clock.axis_nonneg (Clock.clock_mem reg hτ))]
    exact (hi i j).mono_set inter_subset_right
  have he : (Matrix.of fun i j => ∫ s in Ici (0 : ℝ), F s i j) = p.A (p.clock τ) := by
    ext i j
    exact (Clock.avg_clock reg hτ (fun t => p.M t i j)).symm
  have h := integral_quad F b hiF
  rw [he] at h
  simpa only [F, quad_smul, IntegrableOn] using! h

/-- The difference of the two weighted quadratic forms. -/
private def gap (p : Profile d) (τ : ℝ) (b : Vec d) (s : ℝ) : ℝ :=
  exp (-s) * quad b (p.M (p.clock (τ + s))) - exp (-2 * s) * quad b (p.M (p.clock τ))

private theorem gap_eq (p : Profile d) (τ : ℝ) (b : Vec d) (s : ℝ) :
    gap p τ b s = exp (-s) * quad b (p.M (p.clock (τ + s)) - exp (-s) • p.M (p.clock τ)) := by
  rw [gap, quad_sub, quad_smul, mul_sub, ← mul_assoc, ← exp_add,
    show -s + -s = -2 * s by ring]

include reg cond in
private theorem gap_nonneg (hτ : 0 ≤ τ) (b : Vec d) :
    0 ≤ᵐ[volume.restrict (Ici 0)] gap p τ b := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Pi.zero_apply, gap_eq, quad_sub, quad_smul]
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (quad_growth reg cond hτ hs b))

include reg hi in
private theorem gap_integral (hτ : 0 ≤ τ) (b : Vec d) :
    IntegrableOn (gap p τ b) (Ici 0) ∧
      (∫ s in Ici (0 : ℝ), gap p τ b s) =
        quad b (p.A (p.clock τ)) - quad b (p.M (p.clock τ)) / 2 := by
  obtain ⟨hf, he⟩ := avg_quad reg hi hτ b
  have hg : IntegrableOn (fun s : ℝ => exp (-2 * s)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0
  have hg' := hg.mul_const (quad b (p.M (p.clock τ)))
  refine ⟨hf.sub hg', ?_⟩
  unfold gap
  rw [integral_sub hf hg', he, integral_mul_const, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0), mul_zero, exp_zero]
  ring

include reg cond hi in
/-- Twice the tail average dominates the matrix at the starting time. -/
theorem half_matrix {τ : ℝ} (hτ : 0 ≤ τ) :
    (2 • p.A (p.clock τ) - p.M (p.clock τ)).PosSemidef := by
  have hx := Clock.clock_mem reg hτ
  have hm := (reg.matrix _ hx).isHermitian
  have ha := hm.sub (cond.comparison _ hx).isHermitian
  rw [sub_sub_cancel] at ha
  rw [two_smul]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((ha.add ha).sub hm) fun b => ?_
  have hn := integral_nonneg_of_ae (gap_nonneg reg cond hτ b)
  rw [(gap_integral reg hi hτ b).2] at hn
  rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
  unfold quad at hn
  linarith

include reg in
private theorem gap_continuous (hτ : 0 ≤ τ) (b : Vec d) :
    ContinuousOn (gap p τ b) (Ici 0) := by
  have hc : ContinuousOn (fun s => quad b (p.M (p.clock (τ + s)))) (Ici 0) :=
    (quad_ac reg b).continuousOn.comp (f := fun s => τ + s)
      (continuousOn_const.add continuousOn_id) fun _ hs => add_nonneg hτ hs
  unfold gap
  exact ((continuousOn_id.neg.rexp).mul hc).sub
    ((continuousOn_const.mul continuousOn_id).rexp.mul continuousOn_const)

include reg cond hi

/-- Saturation in a single direction at any starting time forces vector equality
in the growth inequality at every later time. -/
theorem matrix_growth_eq_of_half {τ : ℝ} (hτ : 0 ≤ τ) {b : Vec d}
    (he : b ⬝ᵥ p.A (p.clock τ) *ᵥ b = (b ⬝ᵥ p.M (p.clock τ) *ᵥ b) / 2) {s : ℝ} (hs : 0 ≤ s) :
    p.M (p.clock (τ + s)) *ᵥ b = exp (-s) • (p.M (p.clock τ) *ᵥ b) := by
  obtain ⟨hg, hint⟩ := gap_integral reg hi hτ b
  have hz : gap p τ b =ᵐ[volume.restrict (Ici 0)] 0 := by
    apply (setIntegral_eq_zero_iff_of_nonneg_ae (gap_nonneg reg cond hτ b) hg).mp
    exact hint.trans (sub_eq_zero.mpr he)
  have hp : gap p τ b s = 0 :=
    eqOn_ray_of_ae (gap_continuous reg hτ b) (g := fun _ => 0) continuousOn_const
      ((ae_restrict_iff' measurableSet_Ici).mp hz) hs
  rw [gap_eq] at hp
  have hq := (mul_eq_zero.mp hp).resolve_left (exp_pos _).ne'
  have hv := (matrix_growth reg cond hτ hs).dotProduct_mulVec_zero_iff (x := b)
  rw [star_trivial] at hv
  have hb := hv.mp hq
  rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hb

/-- The fixed direction used in the equality case at the origin. -/
theorem matrix_growth_eq_zero {b : Vec d}
    (he : b ⬝ᵥ p.A 0 *ᵥ b = (b ⬝ᵥ p.M 0 *ᵥ b) / 2) {t : ℝ} (ht : 0 ≤ t) :
    p.M (p.clock t) *ᵥ b = exp (-t) • (p.M 0 *ᵥ b) := by
  simpa only [zero_add, Clock.clock_zero reg] using
    matrix_growth_eq_of_half reg cond hi (τ := 0) le_rfl (b := b)
      (by rw [Clock.clock_zero reg]; exact he) ht

end Fibers.Spectral
