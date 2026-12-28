-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurLine

@[expose] public section
/-! # Uniform boxes and linear invariance
Linear images and the equality direction for boxes.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section LinearImages
variable {n m : ℕ} {K : Set (Vec n)}

theorem body_volume_pos (hk : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le (isOpen_interior.measure_pos volume hk.2.2) (measure_mono interior_subset),
      hk.1.measure_lt_top⟩

theorem uniform_law (hk : IsCompact K) (hv : 0 < volume.real K) :
    Law volume (uniform K) ∧ Affine.FiniteSecondMoments (uniform K) := by
  let c := (volume.real K)⁻¹
  have hi (a : ℝ) : Integrable (K.indicator (fun _ => a)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hk)
  constructor
  · refine ⟨fun z => ?_, hi c, ?_, ?_⟩
    · by_cases hz : z ∈ K <;> simp [uniform, hz, hv.le]
    · unfold Fibers.uniform
      rw [integral_indicator hk.measurableSet, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hv.ne']
    · apply (hi (c * Real.log c)).congr
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ K <;> simp [uniform, hz, c]
  · intro i
    unfold Fibers.uniform
    simp_rw [← Set.indicator_mul_right K (fun z => z i ^ 2)]
    rw [integrable_indicator_iff hk.measurableSet]
    exact (show Continuous (fun z : Vec n => z i ^ 2 * c) by fun_prop).continuousOn.integrableOn_compact
      hk

theorem cov_eq_gram (hk : MeasurableSet K) (hs : Fibers.Symmetric K) :
    Affine.cov (uniform K) =
      gram (ProbabilityTheory.cond volume K) (fun _ => 1) (standard n) := by
  ext i j
  simp only [Affine.cov, Matrix.of_apply, uniform_mean_zero hs, sub_zero, gram,
    pairing, one_mul]
  unfold Fibers.uniform
  simp_rw [← Set.indicator_mul_right K (fun z => z i * z j)]
  rw [integral_indicator hk, integral_mul_const, integral_cond_real, mul_comm]
  rfl

theorem cov_uniform_pos (hk : IsCompact K) (hv : 0 < volume.real K) (hs : Fibers.Symmetric K) :
    (Affine.cov (uniform K)).PosDef := by
  rw [cov_eq_gram hk.measurableSet hs]
  have hp := ENNReal.toReal_pos_iff.mp hv
  have hp' := cond_isProbabilityMeasure_of_finite hp.1.ne' hp.2.ne
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  refine gram_posDef cond_absolutelyContinuous (memLp_const _) ?_
    (Filter.Eventually.of_forall fun _ => zero_le_one) (by simp) _
  exact MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable C
    (ae_cond_of_forall_mem hk.measurableSet hC)

theorem uniform_image (A : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    uniform (A '' K) = Affine.transform A 0 (uniform K) := by
  have hvol : volume.real (A '' K) =
      |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real K := by
    change (volume ((A : Vec n →ₗ[ℝ] Vec n) '' K)).toReal = _
    rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  funext y
  have he : y ∈ A '' K ↔ A.symm y ∈ K := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun h => ⟨_,h,A.apply_symm_apply _⟩
  by_cases hy : A.symm y ∈ K <;>
    simp [uniform, Affine.transform, he, hy, hvol, div_eq_mul_inv, mul_comm]

theorem dim_eq (A : Vec n ≃ₗ[ℝ] Vec m) : n = m := by
  simpa [Vec] using A.finrank_eq

theorem G_image (A : Vec n ≃ₗ[ℝ] Vec m) (hk : IsCompact K) (hv : 0 < volume.real K)
    (hs : Fibers.Symmetric K) : G (uniform (A '' K)) = G (uniform K) := by
  obtain rfl := dim_eq A
  rw [uniform_image]
  exact Affine.gap_transform A 0 (uniform_law hk hv).1 (uniform_law hk hv).2
    (cov_uniform_pos hk hv hs).det_pos.ne'

theorem centeredBox_image_iff (A : Vec n ≃ₗ[ℝ] Vec m) :
    CenteredBox (A '' K) ↔ CenteredBox K := by
  obtain rfl := dim_eq A
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L.trans A.symm, ?_⟩
    change K = (A.symm ∘ L) '' Fibers.cube n
    have he : A.symm '' (L '' Fibers.cube n) = (A.symm ∘ L) '' Fibers.cube n :=
      Set.image_image _ _ _
    rw [← he, ← hL]
    rw [Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  · rintro ⟨L,rfl⟩
    exact ⟨L.trans A, Set.image_image _ _ _⟩

theorem sharp_image_iff (A : Vec n ≃ₗ[ℝ] Vec m) (hk : Body K) (hs : Fibers.Symmetric K) :
    Sharp (A '' K) ↔ Sharp K := by
  unfold Sharp
  rw [G_image A hk.1 (body_volume_pos hk) hs, centeredBox_image_iff]

theorem body_image (A : Vec n ≃ₗ[ℝ] Vec m) (hk : Body K) : Body (A '' K) := by
  have ha : IsOpenMap A := A.toContinuousLinearEquiv.isOpenMap
  exact ⟨hk.1.image A.toContinuousLinearEquiv.continuous, hk.2.1.linear_image A.toLinearMap,
    (hk.2.2.image A).mono (ha.image_interior_subset _)⟩

theorem symm_image (A : Vec n ≃ₗ[ℝ] Vec m) (hs : Fibers.Symmetric K) :
    Fibers.Symmetric (A '' K) := by
  have h : ∀ z ∈ A '' K, -z ∈ A '' K := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,(hs x).mp hx,map_neg A x⟩
  exact fun z => ⟨h z, fun hz => neg_neg z ▸ h (-z) hz⟩

end LinearImages

section Cube

theorem cube_pi (n : ℕ) : Fibers.cube n = Set.univ.pi (fun _ : Fin n => Icc (-1:ℝ) 1) := by
  ext x
  simp only [Fibers.cube, Set.mem_ofPred_eq, abs_le, Set.mem_univ_pi, Set.mem_Icc]

theorem cube_compact (n : ℕ) : IsCompact (Fibers.cube n) := by
  rw [cube_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem cube_symm (n : ℕ) : Fibers.Symmetric (Fibers.cube n) := by
  intro x
  simp [Fibers.cube]

theorem cube_volume (n : ℕ) : volume.real (Fibers.cube n) = 2 ^ n := by
  rw [cube_pi, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, Real.volume_real_Icc]
  norm_num

theorem cube_chords (n : ℕ) :
    Chords (Fibers.cube (n+1)) (Fibers.cube n) (fun _ => 1) (fun _ => 0)
      (standard n) (slots n) := by
  intro t x
  rw [pack_standard, interval_iff]
  simp [Fibers.cube, Fin.forall_fin_succ, and_comm]

theorem cube_det (n : ℕ) : (Affine.cov (uniform (Fibers.cube n))).det = (1/3:ℝ) ^ n := by
  induction n with
  | zero => rw [Matrix.det_isEmpty, pow_zero]
  | succ n ih =>
    let μ := ProbabilityTheory.cond volume (Fibers.cube n)
    have hv : 0 < volume.real (Fibers.cube n) := by rw [cube_volume]; positivity
    have hv' := ENNReal.toReal_pos_iff.mp hv
    have hprob : IsProbabilityMeasure μ :=
      cond_isProbabilityMeasure_of_finite hv'.1.ne' hv'.2.ne
    have hw : MemLp (fun _ => (1:ℝ)) 3 μ := memLp_const _
    have hm : MemLp (fun _ => (0:ℝ)) 3 μ := memLp_const _
    have hb := (cube_compact n).measurableSet
    have hn : ∀ᵐ _ ∂μ, (0:ℝ) ≤ 1 := Filter.Eventually.of_forall fun _ => zero_le_one
    obtain ⟨C,hC⟩ := (cube_compact n).isBounded.exists_norm_le
    have hx : MemLp id 3 μ := MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable C
      (ae_cond_of_forall_mem hb hC)
    have hf := (factor_eq_one_iff hw hn (by simp) hm (memLp_linear hx)).mpr
      ⟨Filter.Eventually.of_forall fun _ => rfl, 0, Filter.Eventually.of_forall fun _ => rfl⟩
    have hc := uniform_cov (cube_compact (n+1)) (cube_symm (n+1)) hb (standard_preserving n)
      (cube_chords n) (fun _ _ => zero_le_one)
      (by rw [cube_volume, cube_volume, pow_succ, mul_comm]) hw hm
    rw [← Matrix.det_submatrix_equiv_self (slots n), hc]
    change (chordCov μ _ _ _).det = _
    rw [det_chordCov hw hm hn (memLp_linear hx), hf, pow_succ, mul_comm]
    rw [cov_eq_gram hb (cube_symm n)] at ih
    exact congrArg (· * ((1:ℝ)/3)) ih

theorem G_cube (n : ℕ) : G (uniform (Fibers.cube n)) = 0 := by
  have hv : 0 < volume.real (Fibers.cube n) := by rw [cube_volume]; positivity
  unfold G gap
  rw [uniform_entropy (cube_compact n).measurableSet hv, cube_volume, cube_det,
    Fintype.card_fin, Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by norm_num),
    Real.log_one, show (12:ℝ) = 2^2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  ring

theorem G_centeredBox {n : ℕ} {K : Set (Vec n)} (hb : CenteredBox K) : G (uniform K) = 0 := by
  obtain ⟨A,rfl⟩ := hb
  rw [G_image A (cube_compact n) (by rw [cube_volume]; positivity) (cube_symm n), G_cube]

end Cube

end Fibers.Sums
