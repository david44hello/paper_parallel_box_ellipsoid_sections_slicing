-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.SumsSchurGlue
public import Fibers.ParallelGeometry

@[expose] public section
noncomputable section
open Set MeasureTheory LogConcaveEntropy278
namespace Fibers

namespace Sums
variable {n : ℕ} {K : Set (Vec (n+1))}

theorem half_as_mean (h : IsCompact (base K)) : halfChordMean K =
    (∫ y, volume.real {t : ℝ | Fin.cons t y ∈ K} * Fibers.uniform (base K) y) / 2 := by
  unfold Fibers.uniform halfChordMean
  simp_rw [← Set.indicator_mul_right (base K) (fun y => volume.real {t : ℝ | Fin.cons t y ∈ K})]
  rw [integral_indicator h.measurableSet, integral_mul_const]
  ring

theorem shift_chord (B : Vec n ≃ₗ[ℝ] Vec n) (l : Vec n →ₗ[ℝ] ℝ) (x : Vec n) :
    volume.real {t : ℝ | Fin.cons t (B x) ∈ changeComplement B l '' K} =
    volume.real {t : ℝ | Fin.cons t x ∈ K} := by
  have he : {t : ℝ | Fin.cons t (B x) ∈ changeComplement B l '' K} =
      (fun t => t + -l x) ⁻¹' {t : ℝ | Fin.cons t x ∈ K} := by
    ext t
    constructor
    · rintro ⟨z,hz,ht⟩
      have hr : rest z = x := B.injective (by simpa [changeComplement] using congrArg rest ht)
      have hh : head z + l x = t := by simpa [changeComplement,hr] using congrArg head ht
      change (Fin.cons (t + -l x) x : Vec (n+1)) ∈ K
      rwa [← hh, add_neg_cancel_right,← hr, cons_head_rest]
    · intro h
      exact ⟨Fin.cons (t + -l x) x, h, by simp [changeComplement]⟩
  rw [he, Measure.real_def, measure_preimage_add_right]
  rfl

theorem complement : ComplementClaim := by
  intro n K hk B l
  have he : base (changeComplement B l '' K) = B '' base K := by
    rw [base,base,image_image,image_image]
    rfl
  have h := base_compact hk.1
  have h' : IsCompact (base (changeComplement B l '' K)) := by
    rw [he]
    exact h.image B.toContinuousLinearEquiv.continuous
  rw [half_as_mean h',half_as_mean h,he,uniform_image,Affine.integral_mul_transform]
  simp_rw [add_zero,shift_chord]

end Sums
end Fibers
