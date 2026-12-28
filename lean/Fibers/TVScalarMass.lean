-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarLaw

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- Interpret the profile mass as a probability, including at the right endpoint. -/
theorem p_probability (P : HalfProfile L V f) (j : Fin d) (hb : 0 ≤ b) :
    (Stability.base L V f).real (Ioi b) = p L V f b := by
  have hi := (width P j).expectation ((Ioi b).indicator (fun _ => (1:ℝ)))
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, prim,
    intervalIntegral.integral_of_le P.len.le, integral_Ioc_eq_integral_Ioo] at hi
  have he : (fun x => (Ioi b).indicator (fun _ => (1:ℝ)) x * density V f x) =
      (Ioi b).indicator (density V f) := by
    funext x
    by_cases hx : x ∈ Ioi b <;> simp [hx]
  have hs : Ioi b ∩ Ioo 0 L = Ioo b L := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hb.trans_lt h.1,h.2⟩⟩
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hs] at hi
  change (law L (density V f)).real (Ioi b) = ∫ x in Ico b L, density V f x
  rwa [integral_Ico_eq_integral_Ioo]

variable {j : Fin d}

/-- The part of the comparison on [0,b), before normalization. -/
theorem excess_mass (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Icc 0 L) :
    (∫ x in Ioo 0 b, (f j x - density V f x)) = s b (f j) - 1 + p L V f b := by
  have hu := int_width P j
  have hv := (width P j).int
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.len.le] at hu hv
  have hsub : Ioo 0 b ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl hb.2
  rw [integral_sub (hu.mono_set hsub) (hv.mono_set hsub), p_eq P j hb,s,prim,prim,
    intervalIntegral.integral_of_le hb.1,intervalIntegral.integral_of_le hb.1,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  ring

/-- Exact L¹ mass of the difference of the two positive base densities.
Before normalization they are ordered on the retained region. -/
theorem unnormalized_L1 (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Icc 0 L) :
    (∫ x, |(Ioo (0:ℝ) b).indicator (f j) x - (Ioo (0:ℝ) L).indicator (density V f) x|) =
      s b (f j) - 1 + 2 * p L V f b := by
  have hu := int_width P j
  have hv := (width P j).int
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.len.le] at hu hv
  have hsub : Ioo 0 b ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl hb.2
  have htail : Ioo b L ⊆ Ioo 0 L := Ioo_subset_Ioo hb.1 le_rfl
  have he : (fun x => |(Ioo (0:ℝ) b).indicator (f j) x -
        (Ioo (0:ℝ) L).indicator (density V f) x|) =ᵐ[volume]
      (fun x => (Ioo (0:ℝ) b).indicator (fun t => f j t - density V f t) x +
        (Ioo b L).indicator (density V f) x) := by
    filter_upwards [volume.ae_ne b] with x hx
    by_cases h : x ∈ Ioo 0 L
    · rw [indicator_of_mem h]
      rcases hx.lt_or_gt with ht | ht
      · have ha : x ∈ Ioo 0 b := ⟨h.1,ht⟩
        have hn : x ∉ Ioo b L := fun z => ht.not_ge z.1.le
        rw [indicator_of_mem ha,indicator_of_mem ha,indicator_of_notMem hn,add_zero,
          abs_of_nonneg (sub_nonneg.mpr (density_le_f P j h))]
      have ha : x ∈ Ioo b L := ⟨ht,h.2⟩
      have hn : x ∉ Ioo 0 b := fun z => ht.not_ge z.2.le
      rw [indicator_of_notMem hn,indicator_of_notMem hn,indicator_of_mem ha,zero_add,
        zero_sub,abs_neg,abs_of_pos ((width P j).density_pos x h)]
    have h1 : x ∉ Ioo 0 b := mt (@hsub x) h
    have h2 : x ∉ Ioo b L := mt (@htail x) h
    simp [h,h1,h2]
  have hs : IntegrableOn (fun t => f j t - density V f t) (Ioo 0 b) :=
    (hu.mono_set hsub).sub (hv.mono_set hsub)
  rw [integral_congr_ae he,integral_add (hs.integrable_indicator measurableSet_Ioo)
    ((hv.mono_set htail).integrable_indicator measurableSet_Ioo),integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo,excess_mass P j hb]
  have ht : (∫ x in Ioo b L, density V f x) = p L V f b := by
    change _ = ∫ x in Ico b L, density V f x
    rw [integral_Ico_eq_integral_Ioo]
  rw [ht]
  ring

/-- The numerical bound used after normalizing the planar comparison density. -/
theorem normalization_cost (P : HalfProfile L V f) (C : Cut L V f j b) :
    (s b (f j) - 1 + 2 * p L V f b + |s b (f j) - 1|) / 2 ≤ 2 * Δ L V f j := by
  obtain ⟨h1,h2⟩ := mass_bounds P C
  rcases le_total 1 (s b (f j)) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h2.2]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [h1.2]

end Fibers.TVScalar
