-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Clock
public import Fibers.Global

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Matrix Topology

namespace Fibers
namespace Clock

variable {d : ℕ} {p : Profile d} {x : ℝ}

private theorem continuousOn_of_localAC {L : Length} {f : ℝ → ℝ} (hf : L.localAC f) :
    ContinuousOn f L.axis := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := axis_exists_gt hx
  have h := (hf y hy).continuousOn
  rw [uIcc_of_le (axis_nonneg hy)] at h
  apply (h x ⟨axis_nonneg hx, hxy.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
    with t ht ht'
  exact ⟨axis_nonneg ht, le_of_lt ht'⟩

theorem continuousOn_V (reg : p.Regular) : ContinuousOn p.V p.L.axis :=
  continuousOn_of_localAC reg.ac_V

theorem continuousOn_entry (reg : p.Regular) (i j : Fin d) :
    ContinuousOn (fun t => p.M t i j) p.L.axis :=
  continuousOn_of_localAC (reg.ac_M i j)

private theorem integrableOn_weighted (reg : p.Regular) {f : ℝ → ℝ}
    (hf : ContinuousOn f p.L.axis)
    (hbound : ∀ t ∈ p.L.axis, |f t| ≤ 1 + |p.V t| + (p.M t).trace) :
    IntegrableOn (fun t => p.h t * f t) p.L.axis := by
  refine Integrable.mono' reg.integrable
    (((continuousOn_h reg).mul hf).aestronglyMeasurable (measurableSet_axis _)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_axis p.L)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (reg.hpos t ht)]
  exact mul_le_mul_of_nonneg_left (hbound t ht) (reg.hpos t ht).le

theorem integrableOn_h_mul_V (reg : p.Regular) :
    IntegrableOn (fun t => p.h t * p.V t) p.L.axis := by
  refine integrableOn_weighted reg (continuousOn_V reg) fun t ht => ?_
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (reg.matrix t ht).posSemidef.trace_nonneg)

private theorem abs_entry_le_trace {B : Mat d} (hB : B.PosDef) (i j : Fin d) :
    |B i j| ≤ B.trace := by
  have hdiag (k : Fin d) : B k k ≤ B.trace :=
    Finset.single_le_sum (f := fun l => B l l)
      (fun _ _ => hB.posSemidef.diag_nonneg) (Finset.mem_univ k)
  have hsq : (B i j) ^ 2 ≤ B i i * B j j := by
    simpa [pow_two] using hB.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
  have hle := hsq.trans (mul_le_mul (hdiag i) (hdiag j) hB.posSemidef.diag_nonneg
    hB.posSemidef.trace_nonneg)
  exact (sq_le_sq.mp (by rw [pow_two B.trace]; exact hle)).trans_eq
    (abs_of_nonneg hB.posSemidef.trace_nonneg)

theorem integrableOn_h_mul_entry (reg : p.Regular) (i j : Fin d) :
    IntegrableOn (fun t => p.h t * p.M t i j) p.L.axis := by
  refine integrableOn_weighted reg (continuousOn_entry reg i j) fun t ht => ?_
  exact (abs_entry_le_trace (reg.matrix t ht) i j).trans
    (le_add_of_nonneg_left (add_nonneg zero_le_one (abs_nonneg _)))

/-! ### Differentiation of the conditional average -/

private def numerator (p : Profile d) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in p.L.tail x, p.h t * f t

private theorem numerator_eq {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) (hx : 0 ≤ x) :
    numerator p f x = numerator p f 0 -
      ∫ t in (0 : ℝ)..x, p.L.axis.indicator (fun t => p.h t * f t) t := by
  have hg := (integrable_indicator_iff (measurableSet_axis _)).2 hi
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq,
    ← intervalIntegral.integral_Ici_sub_Ici' hg.integrableOn hg.integrableOn,
    setIntegral_indicator (measurableSet_axis _), setIntegral_indicator (measurableSet_axis _),
    ← tail_eq_inter _ le_rfl, ← tail_eq_inter _ hx]
  rfl

private theorem numerator_hasDerivAt (reg : p.Regular) {f : ℝ → ℝ}
    (hf : ContinuousOn f p.L.axis) (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis)
    (hx : x ∈ p.L.axis) (hx₀ : 0 < x) :
    HasDerivAt (numerator p f) (-(p.h x * f x)) x := by
  have hax := axis_mem_nhds hx hx₀
  have heq : p.L.axis.indicator (fun t => p.h t * f t) =ᶠ[𝓝 x] fun t => p.h t * f t := by
    filter_upwards [hax] with t ht using indicator_of_mem ht _
  have hc := (((continuousOn_h reg).mul hf).continuousAt hax).congr heq.symm
  have hg := (integrable_indicator_iff (measurableSet_axis _)).2 hi
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0)
    hg.intervalIntegrable hg.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  rw [indicator_of_mem hx] at hd
  apply (hd.const_sub (numerator p f 0)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx₀] with t ht using numerator_eq hi ht

theorem continuousOn_avg (reg : p.Regular) {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) :
    ContinuousOn (fun x => p.avg x f) p.L.axis := by
  have hg := (integrable_indicator_iff (measurableSet_axis _)).2 hi
  have hn : ContinuousOn (numerator p f) p.L.axis :=
    (continuous_const.sub (hg.continuous_primitive 0)).continuousOn.congr
      fun _ hx => numerator_eq hi (axis_nonneg hx)
  exact hn.div (continuousOn_mass reg) fun _ hx => (mass_pos reg hx).ne'

theorem avg_derivative (reg : p.Regular) {f : ℝ → ℝ} (hf : ContinuousOn f p.L.axis)
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => p.avg (p.clock u) f) (p.avg (p.clock t) f - f (p.clock t)) t := by
  have hx := clock_mem reg ht.le
  have hx₀ := clock_pos reg ht
  have hm := (mass_pos reg hx).ne'
  have hh := (reg.hpos _ hx).ne'
  have hd := ((numerator_hasDerivAt reg hf hi hx hx₀).div
    (hasDerivAt_mass reg hx hx₀) hm).comp t (hasDerivAt_clock reg ht)
  change HasDerivAt (fun u => numerator p f (p.clock u) / p.mass (p.clock u))
    (numerator p f (p.clock t) / p.mass (p.clock t) - f (p.clock t)) t
  convert hd using 1
  · rfl
  unfold Profile.z
  field_simp
  ring

/-- The derivative also has a continuous extension to the right at zero. -/
theorem avg_contDiffOn (reg : p.Regular) {f : ℝ → ℝ} (hf : ContinuousOn f p.L.axis)
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) :
    ContDiffOn ℝ 1 (fun u => p.avg (p.clock u) f) (Ici 0) := by
  let g := fun u => p.avg (p.clock u) f
  let g' := fun u => g u - f (p.clock u)
  have hm : MapsTo p.clock (Ici 0) p.L.axis := fun _ hu => clock_mem reg hu
  have hc : ContinuousOn g (Ici 0) := (continuousOn_avg reg hi).comp (continuousOn_clock reg) hm
  have hc' : ContinuousOn g' (Ici 0) := hc.sub (hf.comp (continuousOn_clock reg) hm)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt g (g' u) u := avg_derivative reg hf hi hu
  have hw (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) : HasDerivWithinAt g (g' u) (Ici 0) u := by
    rcases (show 0 ≤ u from hu).eq_or_lt with rfl | h
    · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
        (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
        ((hc 0 le_rfl).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
      refine ((hc' 0 le_rfl).mono Ioi_subset_Ici_self).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (hd t ht).deriv.symm
    · exact (hd u h).hasDerivWithinAt
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici _)).mpr
    ⟨fun t ht => (hw t ht).differentiableWithinAt, hc'.congr ?_⟩
  exact fun t ht => (hw t ht).derivWithin (uniqueDiffOn_Ici _ _ ht)

theorem avg_ac (reg : p.Regular) {f : ℝ → ℝ} (hf : ContinuousOn f p.L.axis)
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) :
    Global.RayAC (fun t => p.avg (p.clock t) f) 0 := by
  intro b hb
  apply ContDiffOn.absolutelyContinuousOnInterval
  exact (avg_contDiffOn reg hf hi).mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)

/-! ### Positive definiteness survives averaging -/

theorem avg_pos (reg : p.Regular) (hx : x ∈ p.L.axis) {f : ℝ → ℝ}
    (hf : ∀ t ∈ p.L.axis, 0 < f t)
    (hi : IntegrableOn (fun t => p.h t * f t) p.L.axis) :
    0 < p.avg x f := by
  have ht : p.L.tail x ⊆ p.L.axis := by
    rw [tail_eq_inter _ (axis_nonneg hx)]
    exact inter_subset_right
  have hmeas : MeasurableSet (p.L.tail x) := by
    rw [tail_eq_inter _ (axis_nonneg hx)]
    exact measurableSet_Ici.inter (measurableSet_axis _)
  have hp (t : ℝ) (h : t ∈ p.L.tail x) : 0 < p.h t * f t :=
    mul_pos (reg.hpos t (ht h)) (hf t (ht h))
  have hm : 0 < volume (p.L.tail x) := by
    refine pos_iff_ne_zero.mpr fun heq => (mass_pos reg hx).ne' ?_
    rw [Profile.mass, Measure.restrict_eq_zero.mpr heq, integral_zero_measure]
  apply div_pos _ (mass_pos reg hx)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi.mono_set ht)).mpr ?_
  · filter_upwards [ae_restrict_mem hmeas] with t h using (hp t h).le
  · exact hm.trans_le (measure_mono fun t h => ⟨(hp t h).ne', h⟩)

theorem A_isHermitian (reg : p.Regular) (hx : x ∈ p.L.axis) : (p.A x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  change p.avg x (fun t => p.M t j i) = p.avg x (fun t => p.M t i j)
  unfold Profile.avg
  congr 1
  rw [tail_eq_inter _ (axis_nonneg hx)]
  apply setIntegral_congr_fun (measurableSet_Ici.inter (measurableSet_axis _))
  intro t ht
  have hsym := (reg.matrix t ht.2).isHermitian.apply i j
  rw [star_trivial] at hsym
  exact congrArg (p.h t * ·) hsym

private theorem avg_quad (reg : p.Regular) (hx : x ∈ p.L.axis) (v : Vec d) :
    IntegrableOn (fun t => p.h t * (star v ⬝ᵥ (p.M t *ᵥ v))) p.L.axis ∧
    p.avg x (fun t => star v ⬝ᵥ (p.M t *ᵥ v)) = star v ⬝ᵥ (p.A x *ᵥ v) := by
  let g := fun i j t => (star v i * v j) * (p.h t * p.M t i j)
  have hi (i j : Fin d) : IntegrableOn (g i j) p.L.axis :=
    Integrable.const_mul (integrableOn_h_mul_entry reg i j) _
  have heq : (fun t => p.h t * (star v ⬝ᵥ (p.M t *ᵥ v))) =
      (fun t => ∑ i, ∑ j, g i j t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, g]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr (i : Fin d) : IntegrableOn (fun t => ∑ j, g i j t) p.L.axis :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have ht : p.L.tail x ⊆ p.L.axis := by
    rw [tail_eq_inter _ (axis_nonneg hx)]
    exact inter_subset_right
  unfold Profile.avg
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hr i).mono_set ht)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hi i j).mono_set ht), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [g, integral_const_mul, Profile.A, Matrix.of_apply, Profile.avg]
  ring

theorem A_posDef (reg : p.Regular) (hx : x ∈ p.L.axis) : (p.A x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (A_isHermitian reg hx)
  intro v hv
  obtain ⟨hi, heq⟩ := avg_quad reg hx v
  rw [← heq]
  exact avg_pos reg hx (fun t ht => (reg.matrix t ht).dotProduct_mulVec_pos hv) hi

end Clock
end Fibers
