-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SpectralGrowth

@[expose] public section
/-! Matrix rigidity from one saturated direction at the origin. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Matrix Topology

namespace Fibers.Spectral
open Global

variable {d : ℕ} {p : Profile d} {b : Vec d}

private theorem action_ac (reg : p.Regular) (v : Vec d) (k : Fin d) :
    RayAC (fun t => (p.M (p.clock t) *ᵥ v) k) 0 := by
  simp only [Matrix.mulVec_apply_eq_sum]
  exact RayAC.sum _ (fun j t => p.M (p.clock t) k j * v j)
    fun j => (Clock.comp_ac reg (reg.ac_M k j)).mul (RayAC.const (v j))

private theorem action_deriv (reg : p.Regular) (v : Vec d) :
    ∀ᵐ t : ℝ, ∀ k, 0 ≤ t →
      HasDerivAt (fun u => (p.M (p.clock u) *ᵥ v) k) ((p.dotM (p.clock t) *ᵥ v) k) t := by
  refine ae_all_iff.mpr fun k => ?_
  have hd : ∀ᵐ t : ℝ, ∀ j, 0 ≤ t →
      HasDerivAt (fun u => p.M (p.clock u) k j) (p.dotM (p.clock t) k j) t :=
    ae_all_iff.mpr fun j => Clock.ae_derivative reg (reg.ac_M k j)
  filter_upwards [hd] with t ht ht0
  simp only [Matrix.mulVec_apply_eq_sum]
  exact HasDerivAt.fun_sum fun j _ => (ht j ht0).mul_const (v j)

/-- Differentiating the known column identifies a null direction for the operator bound. -/
private theorem null_ae (reg : p.Regular)
    (hg : ∀ t : ℝ, 0 ≤ t → p.M (p.clock t) *ᵥ b = exp (-t) • (p.M 0 *ᵥ b)) :
    ∀ᵐ t : ℝ, 0 ≤ t → (p.dotM (p.clock t) + p.M (p.clock t)) *ᵥ b = 0 := by
  filter_upwards [action_deriv reg b, volume.ae_ne (0 : ℝ)] with t hd hne ht
  rw [Matrix.add_mulVec, hg t ht, add_eq_zero_iff_eq_neg]
  funext k
  have he : (fun u => (p.M (p.clock u) *ᵥ b) k) =ᶠ[𝓝 t]
      (fun u => exp (-u) * (p.M 0 *ᵥ b) k) := by
    filter_upwards [Ici_mem_nhds (ht.lt_of_ne hne.symm)] with u hu
    exact congrFun (hg u hu) k
  have hder : HasDerivAt (fun u => exp (-u) * (p.M 0 *ᵥ b) k)
      (-(exp (-t) * (p.M 0 *ᵥ b) k)) t := by
    simpa using (hasDerivAt_neg t).exp.mul_const ((p.M 0 *ᵥ b) k)
  exact (hd k ht).unique (hder.congr_of_eventuallyEq he)

/-- Vanishing of the derivative on a column integrates to exact constancy. -/
private theorem action_const (reg : p.Regular) (v : Vec d)
    (hz : ∀ᵐ t : ℝ, 0 ≤ t → p.dotM (p.clock t) *ᵥ v = 0) (t : ℝ) (ht : 0 ≤ t) :
    p.M (p.clock t) *ᵥ v = p.M 0 *ᵥ v := by
  funext k
  have hzero : ∀ᵐ u, u ∈ uIcc 0 t → HasDerivAt (fun s => (p.M (p.clock s) *ᵥ v) k) 0 u := by
    filter_upwards [action_deriv reg v, hz] with u hd hu hut
    rw [uIcc_of_le ht] at hut
    exact (hd k hut.1).congr_deriv (congrFun (hu hut.1) k)
  obtain ⟨c, hc⟩ := (action_ac reg v k t ht).const_of_ae_hasDerivAt_zero hzero
  have h0 := hc 0 left_mem_uIcc
  rw [Clock.clock_zero reg] at h0
  exact (hc t right_mem_uIcc).trans h0.symm

private theorem orthogonal_velocity (reg : p.Regular) (cond : p.Conditions) (hb : b ≠ 0)
    (hg : ∀ t : ℝ, 0 ≤ t → p.M (p.clock t) *ᵥ b = exp (-t) • (p.M 0 *ᵥ b)) :
    ∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) = 1 / 2 ∧
      ∀ v : Vec d, v ⬝ᵥ p.M 0 *ᵥ b = 0 → p.dotM (p.clock t) *ᵥ v = 0 := by
  filter_upwards [null_ae reg hg, Clock.ae_clock reg (dotM_isSymm_ae reg),
    Clock.ae_clock reg cond.slope] with t hz hv hs ht
  have hnull : b ⬝ᵥ (p.dotM (p.clock t) + p.M (p.clock t)) *ᵥ b = 0 := by
    rw [hz ht, dotProduct_zero]
  obtain ⟨ha, _, hform⟩ := operator_eq_of_null (reg.matrix _ (Clock.clock_mem reg ht))
    (hv ht) (hs ht) hb hnull
  refine ⟨ha, fun v horth => ?_⟩
  have hdot : (p.M (p.clock t) *ᵥ b) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, hg t ht, dotProduct_smul, horth, smul_zero]
  rw [hform, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot]
  simp

/-- One half-eigenvalue of the initial average forces one exponentially
decreasing diagonal entry. The other columns stay fixed in the initial basis. -/
theorem matrix_rigidity (reg : p.Regular) (cond : p.Conditions)
    (hi : ∀ i j, IntegrableOn (fun t => p.h t * p.M t i j) p.L.axis)
    (B : Mat d) (i : Fin d) (hM : Bᵀ * p.M 0 * B = 1)
    (hA : Bᵀ * p.A 0 * B = Matrix.diagonal (fun j => if j = i then 1 / 2 else 1)) :
    B.det ≠ 0 ∧ (∀ᵐ t : ℝ, 0 ≤ t → p.a (p.clock t) = 1 / 2) ∧
      ∀ t : ℝ, 0 ≤ t → Bᵀ * p.M (p.clock t) * B =
        Matrix.diagonal (fun j => if j = i then Real.exp (-t) else 1) := by
  have hdet : B.det ≠ 0 := by
    intro hz
    have hd := congrArg Matrix.det hM
    simp [Matrix.det_mul, hz] at hd
  have hcol (j k : Fin d) : Bᵀ j ⬝ᵥ p.M 0 *ᵥ Bᵀ k = (1 : Mat d) j k := by
    rw [← Matrix.mul_mul_apply, hM]
  have hb : Bᵀ i ≠ 0 := by
    intro hz
    have hm := hcol i i
    simp [hz] at hm
  have he : Bᵀ i ⬝ᵥ p.A 0 *ᵥ Bᵀ i = (Bᵀ i ⬝ᵥ p.M 0 *ᵥ Bᵀ i) / 2 := by
    rw [hcol, ← Matrix.mul_mul_apply, hA]
    simp
  have hg (t : ℝ) (ht : 0 ≤ t) := matrix_growth_eq_zero reg cond hi he ht
  have hv := orthogonal_velocity reg cond hb hg
  refine ⟨hdet, ?_, ?_⟩
  · filter_upwards [hv] with t hv' ht
    exact (hv' ht).1
  intro t ht
  ext j k
  rw [Matrix.mul_mul_apply]
  by_cases hk : k = i
  · subst k
    rw [hg t ht, dotProduct_smul, smul_eq_mul, hcol]
    by_cases hj : j = i
    · subst j
      simp
    · rw [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj, mul_zero]
  · have horth : Bᵀ k ⬝ᵥ p.M 0 *ᵥ Bᵀ i = 0 := by rw [hcol, Matrix.one_apply_ne hk]
    have hz : ∀ᵐ u : ℝ, 0 ≤ u → p.dotM (p.clock u) *ᵥ Bᵀ k = 0 := by
      filter_upwards [hv] with u hv' hu
      exact (hv' hu).2 _ horth
    rw [action_const reg (Bᵀ k) hz t ht, hcol]
    by_cases hj : j = k
    · subst j
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, ite_eq_right hk]
    · rw [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]

end Fibers.Spectral
