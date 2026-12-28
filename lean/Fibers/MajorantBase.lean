-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.ClockAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278

namespace Fibers.Majorant
open Clock

variable {d : ℕ} {p : Profile d} {ρ : ℝ → Vec d → ℝ}

/-- Split Lebesgue measure into the first coordinate and all the others.
Integrability of the original function suffices, even for a fiber formula
whose measurability is not known in advance. -/
theorem integrate_fibers {f : Vec (d+1) → ℝ} {g : ℝ → ℝ} (hi : Integrable f)
    (he : ∀ᵐ x : ℝ, (∫ y : Vec d, f (Fin.cons x y)) = g x) :
    Integrable g ∧ (∫ z, f z) = ∫ x, g x := by
  let e : ℝ × Vec d ≃ᵐ Vec (d+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have hp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm _
  have hprod := hp.integrable_comp_of_integrable hi
  have hsum := (hp.integral_comp' f).symm
  rw [Measure.volume_eq_prod] at hprod hsum
  have h : (fun x : ℝ => ∫ y : Vec d, (f ∘ e) (x,y)) =ᵐ[volume] g := by
    filter_upwards [he] with x hx
    simpa only [e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero'] using! hx
  exact ⟨hprod.integral_prod_left.congr h,
    hsum.trans ((integral_prod _ hprod).trans (integral_congr_ae h))⟩

@[simp] theorem joint_cons (p : Profile d) (ρ : ℝ → Vec d → ℝ) (x : ℝ) (y : Vec d) :
    jointDensity p ρ (Fin.cons x y) = BaseDensity p x * ρ x y := by
  have hr : rest (Fin.cons x y) = y := by ext; simp [rest]
  simp only [jointDensity, hr, head, Fin.cons_zero]

/-- Test a conditional moment against the base density. Off its support
no condition on the family of fiber functions is required. -/
theorem integrate_joint {F : Vec (d+1) → ℝ} {g : ℝ → ℝ}
    (hi : Integrable (fun z => F z * jointDensity p ρ z))
    (he : ∀ᵐ x : ℝ, |x| ∈ p.L.axis → (∫ y : Vec d, F (Fin.cons x y) * ρ x y) = g x) :
    Integrable (fun x => BaseDensity p x * g x) ∧
    (∫ z, F z * jointDensity p ρ z) = ∫ x, BaseDensity p x * g x := by
  refine integrate_fibers hi ?_
  filter_upwards [he] with x hx
  simp_rw [joint_cons, mul_left_comm _ (BaseDensity p x), integral_const_mul]
  by_cases h : |x| ∈ p.L.axis
  · rw [hx h]
  · simp [BaseDensity, h]

private theorem fold_real {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ x, f x) = ∫ t in Ici (0 : ℝ), (f t + f (-t)) := by
  have hn : Integrable (fun t => f (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hi
  rw [integral_add hi.integrableOn hn.integrableOn, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi, integral_comp_neg_Ioi, neg_zero,
    ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]

/-- Convert any integrable base expectation into the average of its two
conditional values on the half axis, retaining weighted integrability. -/
theorem fold_base (reg : p.Regular) {f g : ℝ → ℝ}
    (hi : Integrable (fun x => BaseDensity p x * f x))
    (he : ∀ t ∈ p.L.axis, (f t + f (-t)) / 2 = g t) :
    IntegrableOn (fun t => p.h t * g t) p.L.axis ∧
    (∫ x, BaseDensity p x * f x) = p.avg 0 g := by
  let F := fun x => BaseDensity p x * f x
  have hn : Integrable (fun t => F (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hi
  have hs : Integrable (fun t => F t + F (-t)) := hi.add hn
  have ha (t : ℝ) (ht : t ∈ p.L.axis) :
      F t + F (-t) = p.h t * g t / p.mass 0 := by
    simp only [F, BaseDensity, abs_neg, abs_of_nonneg (axis_nonneg ht),
      ht, ite_true, ← he t ht]
    ring
  have hsub : p.L.axis ⊆ Ici (0 : ℝ) := fun _ h => axis_nonneg h
  have hzero (t : ℝ) (ht : t ∈ Ici 0 \ p.L.axis) : F t + F (-t) = 0 := by
    simp [F, BaseDensity, abs_of_nonneg (show 0 ≤ t from ht.1), ht.2]
  constructor
  · have hp : 0 < p.mass 0 := by
      exact mass_pos reg reg.interval
    apply (hs.mul_const (p.mass 0)).integrableOn.congr_fun _ (measurableSet_axis _)
    intro t ht
    exact (congrArg (· * p.mass 0) (ha t ht)).trans (div_mul_cancel₀ _ hp.ne')
  · rw [fold_real hi, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hsub hzero,
      setIntegral_congr_fun (measurableSet_axis _) ha, integral_div]
    rfl

end Fibers.Majorant
