-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {f g : Density n}

theorem tv_pos_part (hf : (∫ x, f x) = 1) (hg : (∫ x, g x) = 1) :
    (∫ x, max (g x - f x) 0) = tv f g := by
  have hfI : Integrable f := by
    by_contra h
    have h0 : (∫ x, f x) = 0 := integral_undef h
    linarith
  have hgI : Integrable g := by
    by_contra h
    have h0 : (∫ x, g x) = 0 := integral_undef h
    linarith
  have hsub_fg : Integrable (fun x => f x - g x) := hfI.sub hgI
  have habs : Integrable (fun x => |f x - g x|) := by
    simpa only [Real.norm_eq_abs] using hsub_fg.norm
  have hsub : Integrable (fun x => g x - f x) := hgI.sub hfI
  have h2 : 2 * (∫ x, max (g x - f x) 0) = ∫ x, |f x - g x| := by
    rw [← integral_const_mul]
    have hpt : (fun x => 2 * max (g x - f x) 0) = fun x => |f x - g x| + (g x - f x) := by
      funext x
      rcases le_total (f x) (g x) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [hpt, integral_add habs hsub, integral_sub hgI hfI, hg, hf]
    ring
  rw [tv]
  linarith

theorem tv_zero_iff (hf : (∫ x, f x) = 1) (hg : (∫ x, g x) = 1) :
    tv f g = 0 ↔ f =ᵐ[volume] g := by
  have hfI : Integrable f := by
    by_contra h
    have h0 : (∫ x, f x) = 0 := integral_undef h
    linarith
  have hgI : Integrable g := by
    by_contra h
    have h0 : (∫ x, g x) = 0 := integral_undef h
    linarith
  have hsub_fg : Integrable (fun x => f x - g x) := hfI.sub hgI
  have habs : Integrable (fun x => |f x - g x|) := by
    simpa only [Real.norm_eq_abs] using hsub_fg.norm
  have hnonneg : (0 : Space n → ℝ) ≤ᵐ[volume] fun x => |f x - g x| :=
    ae_of_all volume fun x => abs_nonneg (f x - g x)
  have hdiv : tv f g = 0 ↔ (∫ x, |f x - g x|) = 0 := by
    rw [tv]
    constructor <;> intro h <;> linarith
  rw [hdiv, integral_eq_zero_iff_of_nonneg_ae hnonneg habs]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change |f x - g x| = 0 at hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · intro h
    filter_upwards [h] with x hx
    change |f x - g x| = 0
    rw [hx, sub_self, abs_zero]

end CubeLocal
