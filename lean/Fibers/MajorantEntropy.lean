-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MajorantBase

@[expose] public section
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278

namespace Fibers.Majorant
open Clock

variable {d : ℕ} {p : Profile d} {ρ : ℝ → Vec d → ℝ}

private theorem log_factor (a b : ℝ) :
    a * b * log (a * b) = a * log a * b + a * (b * log b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  ring

private theorem log_integral {f : Vec d → ℝ} (hf : Law volume f) (a : ℝ) :
    (∫ y, -(a * f y * log (a * f y))) = a * (entropy volume f - log a) := by
  simp_rw [log_factor]
  rw [integral_neg, integral_add (hf.integrable.const_mul _) (hf.logInt.const_mul _),
    integral_const_mul, integral_const_mul, hf.mass, entropy]
  ring

/-- Conditioning the joint log integral requires no regularity of the
individual fiber functions as a family. -/
theorem entropy_conditioning (hc : Conditional p ρ) :
    Integrable (fun x => BaseDensity p x * (entropy volume (ρ x) - log (BaseDensity p x))) ∧
    entropy volume (jointDensity p ρ) =
      ∫ x, BaseDensity p x * (entropy volume (ρ x) - log (BaseDensity p x)) := by
  rw [entropy, ← integral_neg]
  refine integrate_fibers hc.joint.1.logInt.neg ?_
  filter_upwards [hc.fibers] with x hx
  simp only [joint_cons]
  by_cases h : |x| ∈ p.L.axis
  · exact log_integral (hx h).1 _
  · simp [BaseDensity, h]

/-- The entropy in the paper, with the normalizing constant inside the average. -/
theorem entropy_avg (reg : p.Regular) (hc : Conditional p ρ) :
    IntegrableOn (fun t => p.h t * (log (2 * p.mass 0) + S ρ t - log (p.h t))) p.L.axis ∧
    entropy volume (jointDensity p ρ) =
      p.avg 0 (fun t => log (2 * p.mass 0) + S ρ t - log (p.h t)) := by
  obtain ⟨hi, he⟩ := entropy_conditioning hc
  rw [he]
  refine fold_base reg hi ?_
  intro t ht
  have hp := mass_pos reg reg.interval
  simp only [BaseDensity, abs_neg, abs_of_nonneg (axis_nonneg ht), ht, ite_true,
    Real.log_div (reg.hpos t ht).ne' (by positivity : 2 * p.mass 0 ≠ 0), S]
  ring

/-- A nonnegative difference has zero weighted mean exactly when it vanishes
Lebesgue almost everywhere on the axis, since h is strictly positive there. -/
theorem avg_le_eq_iff (reg : p.Regular) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => p.h t * f t) p.L.axis)
    (hg : IntegrableOn (fun t => p.h t * g t) p.L.axis)
    (hle : ∀ᵐ t ∂volume.restrict p.L.axis, f t ≤ g t) :
    p.avg 0 f ≤ p.avg 0 g ∧
    (p.avg 0 f = p.avg 0 g ↔ ∀ᵐ t ∂volume.restrict p.L.axis, f t = g t) := by
  have hp := mass_pos reg reg.interval
  have hw : (fun t => p.h t * f t) ≤ᵐ[volume.restrict p.L.axis] fun t => p.h t * g t := by
    filter_upwards [ae_restrict_mem (measurableSet_axis p.L), hle] with t ht h
    exact mul_le_mul_of_nonneg_left h (reg.hpos t ht).le
  unfold Profile.avg
  refine ⟨div_le_div_of_nonneg_right (integral_mono_ae hf hg hw) hp.le, ?_⟩
  rw [div_left_inj₀ hp.ne']
  constructor
  · intro h
    have hz : (∫ t in p.L.axis, p.h t * g t - p.h t * f t) = 0 := by
      rw [integral_sub hg hf]
      exact sub_eq_zero.mpr h.symm
    have hnn : 0 ≤ᵐ[volume.restrict p.L.axis] (fun t => p.h t * g t - p.h t * f t) := by
      filter_upwards [hw] with t ht using sub_nonneg.mpr ht
    have he := (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp hz
    filter_upwards [ae_restrict_mem (measurableSet_axis p.L), he] with t ht heq
    exact (mul_left_cancel₀ (reg.hpos t ht).ne' (sub_eq_zero.mp heq)).symm
  · intro h
    apply integral_congr_ae
    filter_upwards [h] with t ht using congrArg (p.h t * ·) ht

theorem entropy_bound (reg : p.Regular) (hc : Conditional p ρ)
    (hs : ∀ᵐ t ∂volume.restrict p.L.axis, log (p.h t) + p.V t ≤ S ρ t) :
    log (2 * p.mass 0) + p.avg 0 p.V ≤ entropy volume (jointDensity p ρ) ∧
    (log (2 * p.mass 0) + p.avg 0 p.V = entropy volume (jointDensity p ρ) ↔
      ∀ᵐ t ∂volume.restrict p.L.axis, log (p.h t) + p.V t = S ρ t) := by
  let c := log (2 * p.mass 0)
  have hf : IntegrableOn (fun t => p.h t * (c + p.V t)) p.L.axis := by
    simp_rw [mul_add]
    exact ((integrableOn_h reg).mul_const c).add (integrableOn_h_mul_V reg)
  have he : p.avg 0 (fun t => c + p.V t) = c + p.avg 0 p.V := by
    have hp := mass_pos reg reg.interval
    simp only [Profile.avg, mul_add]
    rw [show p.L.tail 0 = p.L.axis from rfl,
      integral_add ((integrableOn_h reg).mul_const c) (integrableOn_h_mul_V reg), integral_mul_const]
    change (p.mass 0 * c + _) / p.mass 0 = _
    field_simp
  obtain ⟨hi, hent⟩ := entropy_avg reg hc
  have hle : ∀ᵐ t ∂volume.restrict p.L.axis, c + p.V t ≤ c + S ρ t - log (p.h t) := by
    filter_upwards [hs] with t ht
    linarith
  have h := avg_le_eq_iff reg hf hi hle
  rw [he, ← hent] at h
  refine ⟨h.1, h.2.trans ?_⟩
  constructor <;> intro hh <;> filter_upwards [hh] with t ht <;> dsimp [c] at * <;> linarith

end Fibers.Majorant
