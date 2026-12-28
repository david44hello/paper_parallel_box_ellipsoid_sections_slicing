-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Collinear

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical
namespace Fibers

theorem data_scales {n : ℕ} {L : Length} {V : ℝ → ℝ} {f : ℝ → Vec n}
    (h : BoxData L V f) : Scales L V f (Parallel.ones n) :=
  ⟨h.dimension,fun _ => one_pos,h.length,h.weight,h.origin,h.widths,
    by simpa [Parallel.ones] using h.mass⟩

theorem uniform_factors {n : ℕ} {L : Length} {V : ℝ → ℝ} {f : ℝ → Vec n}
    (h : BoxData L V f) :
    productDensity L V f (Parallel.ones n) (fun _ => Parallel.rho 1) (Parallel.slots n) =
      weighted (movingSet L f 0) V := by
  let w := (movingSet L f 0).indicator (fun z => exp (-V |head z|))
  let r := ((2:ℝ)^n)⁻¹
  have he : productDensity L V f (Parallel.ones n) (fun _ => Parallel.rho 1)
      (Parallel.slots n) = Fibers.normalize (fun z => r * w z) := by
    unfold productDensity
    congr 1
    funext z
    simp only [Parallel.slots_none,Parallel.slots_some]
    change (if |head z| ∈ L.axis then exp (-V |head z|) *
      ∏ i, Parallel.rho 1 (fun _ => rest z i / f |head z| i) else 0) = _
    by_cases hz : |head z| ∈ L.axis
    · rw [ite_eq_left hz,Parallel.factors (fun i => (h.widths i).2.1 _ hz)]
      simp only [r,w,indicator,movingSet,mem_ofPred_eq,Pi.zero_apply,sub_zero,hz,true_and]
      split <;> ring
    · have hm : z ∉ movingSet L f 0 := fun h' => hz h'.1
      simp only [w,ite_eq_right hz,indicator_of_notMem hm,mul_zero]
  have hr : r ≠ 0 := by unfold r; positivity
  rw [he]
  funext z
  exact (show r * w z / (∫ y, r * w y) = w z / (∫ y, w y) by
    rw [integral_const_mul,mul_div_mul_left _ _ hr])

theorem intervals : IntervalClaim := by
  intro d L V f h
  have ht := scaled_blocks d (d+1) L V f (Parallel.ones d) (fun _ => Parallel.rho 1)
    (Parallel.slots d) (data_scales h) (fun _ => ⟨Parallel.rho_finite 1,Parallel.rho_mean 1⟩)
  simp only [uniform_factors h,Parallel.rho_gap,Finset.sum_const_zero] at ht
  refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
  intro hg
  obtain ⟨b,rfl,hv,_⟩ := ht.2.2.mp hg
  let B := movingSet (.finite b) f 0
  have hm : MeasurableSet B := MovingLaw.measurableSet (compatible_centered h)
  have hw : B.indicator (fun z => exp (-V |head z|)) = B.indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz,indicator_of_mem hz,hv _ hz.1,h.origin,neg_zero,exp_zero]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]
  change weighted B V = uniform B
  funext z
  rw [weighted,hw,Fibers.normalize,integral_indicator_const _ hm,smul_eq_mul,mul_one]
  by_cases hz : z ∈ B <;> simp [uniform,hz]

end Fibers
