-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp
public import CubeLocal.Proofs.Frame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

abbrev U (K : Set (Space n)) := law (unif K)

variable {K L : Set (Space n)}

theorem uniform_eq (h : Body K) :
    U K = ENNReal.ofReal (vol K)⁻¹ • volume.restrict K := by
  have he : (fun x => ENNReal.ofReal (unif K x)) =
      K.indicator (fun _ => ENNReal.ofReal (vol K)⁻¹) := by
    funext x
    by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [U, law, he, withDensity_indicator h.compact.isClosed.measurableSet, withDensity_const]

theorem uniform_prob (h : Body K) : IsProbabilityMeasure (U K) := by
  constructor
  rw [uniform_eq h, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ← ENNReal.ofReal_toReal h.compact.measure_lt_top.ne]
  change ENNReal.ofReal (vol K)⁻¹ * ENNReal.ofReal (vol K) = 1
  rw [← ENNReal.ofReal_mul (by have := h.vol_pos; positivity), inv_mul_cancel₀ h.vol_pos.ne',
    ENNReal.ofReal_one]

theorem uniform_mem (h : Body K) : ∀ᵐ x ∂U K, x ∈ K := by
  rw [uniform_eq h]
  exact Measure.ae_smul_measure (ae_restrict_mem h.compact.isClosed.measurableSet) _

theorem uniform_integral (h : Body K) (f : Space n → ℝ) :
    (∫ x, f x ∂U K) = (∫ x in K, f x) / vol K := by
  rw [uniform_eq h, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr h.vol_pos.le), smul_eq_mul, div_eq_inv_mul]

theorem uniform_int (h : Body K) {f : Space n → ℝ} (hf : Continuous f) :
    Integrable f (U K) := by
  rw [uniform_eq h]
  exact (hf.continuousOn.integrableOn_compact h.compact).smul_measure ENNReal.ofReal_ne_top

theorem uniform_event (h : Body K) {s : Set (Space n)} (hs : MeasurableSet s)
    (hsub : s ⊆ K) : (U K).real s = vol s / vol K := by
  rw [uniform_eq h, Measure.real, smul_apply, Measure.restrict_apply hs,
    inter_eq_self_of_subset_left hsub, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h.vol_pos.le), div_eq_inv_mul]
  rfl

theorem frame_vol (A : Frame n) (K : Set (Space n)) :
    vol (A '' K) = |LinearMap.det A.toLinearMap| * vol K := by
  change (volume (A.toLinearMap '' K)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Pull a uniform law on a linear image back to its original coordinates. -/
theorem frame_preserving (A : Frame n) (h : Body K) :
    MeasurePreserving A.symm (U (A '' K)) (U K) := by
  have hm : Measurable A.symm := A.symm.continuous_of_finiteDimensional.measurable
  have hd : 0 < |LinearMap.det A.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' A).ne_zero
  refine ⟨hm, ?_⟩
  ext s hs
  have hi : A.symm ⁻¹' s ∩ A '' K = A '' (s ∩ K) := by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨by simpa using hy, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa using hx.1, x, hx.2, rfl⟩
  rw [Measure.map_apply hm hs, uniform_eq (h.frame A), uniform_eq h,
    smul_apply, smul_apply, Measure.restrict_apply (hm hs),
    Measure.restrict_apply hs, hi, frame_vol, smul_eq_mul, smul_eq_mul]
  change _ * volume (A.toLinearMap '' (s ∩ K)) = _
  rw [Measure.addHaar_image_linearMap, ← mul_assoc, ← ENNReal.ofReal_mul (by
    have := h.vol_pos; positivity)]
  congr 2
  field_simp

theorem expect_pull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space n} (hp : MeasurePreserving X μ (U K))
    {f : Space n → ℝ} (hf : Integrable f (U K)) :
    (∫ z, f (X z) ∂μ) = ∫ x, f x ∂U K := by
  have h := hf.aestronglyMeasurable
  rw [← hp.map_eq] at h
  exact (integral_map hp.measurable.aemeasurable h).symm.trans (by rw [hp.map_eq])

theorem mem_pull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space n} (hp : MeasurePreserving X μ (U K)) (hK : Body K) :
    ∀ᵐ z ∂μ, X z ∈ K :=
  ae_of_ae_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact uniform_mem hK)

theorem event_int (h : Body K) {s : Set (Space n)} (hs : MeasurableSet s) (c : ℝ) :
    Integrable (s.indicator (fun _ => c)) (U K) := by
  have := uniform_prob h
  exact (integrable_const c).indicator hs

theorem event_expect (h : Body K) {s : Set (Space n)} (hs : MeasurableSet s)
    (hsub : s ⊆ K) (c : ℝ) :
    (∫ x, s.indicator (fun _ => c) x ∂U K) = vol s / vol K * c := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, uniform_event h hs hsub]

theorem tv_nested (hK : Body K) (hL : Body L) (hsub : K ⊆ L) :
    tv (unif K) (unif L) = (vol L - vol K) / vol L := by
  have hv : vol K ≤ vol L := measureReal_mono hsub hL.compact.measure_lt_top.ne
  have hf : (fun x => max (unif L x - unif K x) 0) =
      (L \ K).indicator (fun _ => (vol L)⁻¹) := by
    funext x
    by_cases hx : x ∈ K
    · have hi := one_div_le_one_div_of_le hK.vol_pos hv
      rw [one_div, one_div] at hi
      simp [unif, hx, hsub hx, hi]
    · by_cases h : x ∈ L <;> simp [unif, hx, h, hL.vol_pos.le]
  rw [← tv_pos_part hK.evenLaw.mass hL.evenLaw.mass, hf, integral_indicator
    (hL.compact.isClosed.measurableSet.diff hK.compact.isClosed.measurableSet),
    setIntegral_const, smul_eq_mul, measureReal_sdiff hsub hK.compact.isClosed.measurableSet
      hL.compact.measure_lt_top.ne, div_eq_mul_inv]
  rfl

end TransportLower
end CubeLocal
