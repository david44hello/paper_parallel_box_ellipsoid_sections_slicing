-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

open LogConcaveEntropy278

theorem uniform_law {K : Set (Vec n)} (hk : IsCompact K) (hp : 0 < volume.real K) :
    Law volume (uniform K) ∧ Affine.FiniteSecondMoments (uniform K) := by
  let c := (volume.real K)⁻¹
  have integ (g : Vec n → ℝ) (hg : Continuous g) :
      Integrable (fun v => g v * uniform K v) := by
    have he : (fun v => g v * uniform K v) = K.indicator (fun v => g v * c) := by
      ext v
      by_cases hv : v ∈ K <;> simp [uniform,c,hv]
    rw [he]
    exact ((hg.mul continuous_const).continuousOn.integrableOn_compact hk).integrable_indicator
      hk.measurableSet
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i => integ (fun v => v i ^ 2) (by fun_prop)⟩
  · intro x
    exact Set.indicator_nonneg (fun _ _ => (inv_pos.mpr hp).le) _
  · simpa using integ (fun _ => 1) continuous_const
  · rw [uniform, integral_indicator_const _ hk.measurableSet, smul_eq_mul, mul_inv_cancel₀ hp.ne']
  · have he : (fun v => uniform K v * Real.log (uniform K v)) =
        (fun v => Real.log c * uniform K v) := by
      ext v
      by_cases hv : v ∈ K <;> simp [uniform,c,hv,mul_comm]
    rw [he]
    exact integ _ continuous_const

theorem uniform_image (A : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    uniform (A '' K) = Affine.transform A 0 (uniform K) := by
  have h : volume.real (A '' K) = |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real K := by
    change (volume ((A : Vec n →ₗ[ℝ] Vec n) '' K)).toReal = _
    rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  ext v
  have hm : v ∈ A '' K ↔ A.symm v ∈ K := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa
    · exact fun hv => ⟨_,hv,A.apply_symm_apply _⟩
  by_cases hv : A.symm v ∈ K
  · simp [uniform, Affine.transform, h, hm, hv, div_eq_mul_inv, mul_comm]
  · simp [uniform, Affine.transform, hm, hv]

theorem cube_facts :
    IsCompact (cube (n+1)) ∧ 0 < volume.real (cube (n+1)) ∧
    0 < (Affine.cov (uniform (cube (n+1)))).det ∧ G (uniform (cube (n+1))) = 0 := by
  let d : Data n := ⟨0,0,le_rfl,by simp⟩
  have h0 : ∀ i, |(0 : Vec n) i| ≤ d.b i := by simp [d]
  have he : cube (n+1) = d.K (d.center 0) := by
    ext v
    change (∀ i, |v i| ≤ 1) ↔ _
    rw [Fin.forall_fin_succ, d.memK]
    simp [d, Data.center, Data.w]
  rw [he]
  have hc := d.center_compact 0 h0
  have hs := d.center_symm 0
  have hp : 0 < volume.real (d.K (d.center 0)) := by
    rw [d.volume_eq hc hs]
    exact mul_pos (by positivity) d.p_pos
  refine ⟨hc, hp, ?_, ?_⟩
  · rw [← Matrix.det_submatrix_equiv_self splitFin, d.covariance hc hs (d.center_form 0)]
    exact d.det_pos _ _
  · have h := d.exp_center 0 h0
    have ha (i : Fin n) : d.A i = 1 := by
      have hw : (fun x => d.w i x ^ 2) = (fun _ => (1:ℝ)) := by simp [d, Data.w]
      rw [Data.A, hw]
      exact div_self d.p_pos.ne'
    have hq : d.Q = 1/3 := by
      have hp' : d.p = 1 := by simp [d,Data.p_eq,Data.P,Data.h₀]
      have hq' := d.p_Q
      rw [hp', one_mul] at hq'
      rw [hq']
      simp [d,Data.J,Data.T₀,Data.h₀, integral_pow]
      norm_num
    have hp' : d.p = 1 := by simp [d,Data.p_eq,Data.P,Data.h₀]
    have hr : d.R 0 = 1 := by simp [Data.R, hp', hq, ha, Data.B]
    rw [hr, Real.exp_eq_one_iff, neg_eq_zero] at h
    exact h

theorem centered_gap {K : Set (Vec (n+1))} (hb : CenteredBox K) : G (uniform K) = 0 := by
  obtain ⟨A,rfl⟩ := hb
  obtain ⟨hc,hp,hd,hg⟩ := cube_facts (n := n)
  obtain ⟨hl,hm⟩ := uniform_law hc hp
  rw [uniform_image]
  exact (Affine.gap_transform A 0 hl hm hd.ne').trans hg

end Fibers.BendCenter
