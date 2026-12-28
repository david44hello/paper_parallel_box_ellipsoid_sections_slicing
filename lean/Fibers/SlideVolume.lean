-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideShear
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # Transport of planar volume

Split the plane into two open half-planes and the closed band between them.
On each open half-plane the linear part of the shear has determinant one.
The identity on the band makes the three volume equalities add exactly.
-/

namespace Corner
variable (c : Corner)

/-- Each cap is transported by a transvection followed by a translation. -/
theorem volume_affine (S : Region) (t k : ℝ) :
    volume ((fun x => x + (t * (c.z x + k)) • c.d) '' S) = volume S := by
  let L : Pt →ₗ[ℝ] ℝ := -c.U - c.V
  let A := LinearMap.transvection L (t • c.d)
  let b := (t * (c.z 0 + k)) • c.d
  have e (x : Pt) : c.z x = L x + c.z 0 := by
    simp [L, z, u, v]
    ring
  have eq : (fun x => x + (t * (c.z x + k)) • c.d) '' S =
      (fun y => y + (-b)) ⁻¹' (A '' S) := by
    have m (x : Pt) : x + (t * (c.z x + k)) • c.d = A x + b := by
      rw [e x, show A x = x + L x • (t • c.d) from LinearMap.transvection.apply _ _ _]
      unfold b
      module
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by dsimp only; rw [m x]; abel⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by dsimp only at he ⊢; rw [m x, he]; abel⟩
  have det : A.det = 1 := by
    unfold A
    rw [LinearMap.transvection.det, map_smul]
    simp [L]
  rw [eq, measure_preimage_add_right, Measure.addHaar_image_linearMap, det]
  simp

theorem split_volume (t : ℝ) (S : Region) {D : Region} (hd : MeasurableSet D) :
    volume (c.shift t '' S) =
      volume (c.shift t '' (S ∩ D)) + volume (c.shift t '' (S \ D)) := by
  have h : MeasurableEmbedding (c.shift t) := (c.flow t).measurableEmbedding
  rw [Set.image_inter h.injective, Set.image_sdiff h.injective,
    measure_inter_add_sdiff _ (h.measurableSet_image' hd)]

end Corner

variable {c : Corner} {R : Finset Pt} {t : ℝ}

/-- This is a global measure-preserving change of variables. In particular
no convention about vertices or null boundary segments is needed. -/
theorem Base.volume_image (B : Base c R) (t : ℝ) (S : Region) :
    volume (c.shift t '' S) = volume S := by
  let D : Region := {x | 0 < c.z x}
  let E : Region := {x | 0 < c.z (-x)}
  have hd : MeasurableSet D := isOpen_lt continuous_const c.continuous_z |>.measurableSet
  have he : MeasurableSet E :=
    isOpen_lt continuous_const (c.continuous_z.comp continuous_neg) |>.measurableSet
  have top : volume (c.shift t '' (S ∩ D)) = volume (S ∩ D) := by
    refine Eq.trans (congrArg volume (image_congr ?_)) (c.volume_affine _ t 0)
    intro x hx
    rw [Corner.shift, B.upper hx.2, add_zero]
  have bot : volume (c.shift t '' ((S \ D) ∩ E)) = volume ((S \ D) ∩ E) := by
    refine Eq.trans (congrArg volume (image_congr ?_)) (c.volume_affine _ t (-(2 * c.z 0)))
    intro x hx
    have hz : c.z x ≤ 0 := le_of_not_gt hx.1.2
    have hz' : 0 < c.z (-x) := hx.2
    have eq : c.speed x = c.z x + -(2 * c.z 0) := by
      rw [Corner.speed, max_eq_left hz'.le, max_eq_right hz, c.z_neg]
      ring
    rw [Corner.shift, eq]
  have mid : c.shift t '' ((S \ D) \ E) = ((S \ D) \ E) := by
    refine Eq.trans (image_congr (g := id) ?_) (image_id _)
    intro x hx
    have hz : c.z x ≤ 0 := le_of_not_gt hx.1.2
    have hz' : c.z (-x) ≤ 0 := le_of_not_gt hx.2
    simp [Corner.shift, Corner.speed, hz, hz']
  rw [c.split_volume t _ hd, c.split_volume t (S \ D) he, top, bot, mid,
    measure_inter_add_sdiff _ he, measure_inter_add_sdiff _ hd]

theorem Base.measurePreserving (B : Base c R) (t : ℝ) :
    MeasurePreserving (c.shift t) volume volume := by
  have m := (c.continuous_shift t).measurable
  refine ⟨m, ?_⟩
  ext S hS
  have surj : Function.Surjective (c.shift t) := (c.flow t).surjective
  rw [Measure.map_apply m hS, ← B.volume_image t (c.shift t ⁻¹' S), Set.image_preimage_eq _ surj]

theorem Base.push (B : Base c R) (ht : Allowed c R t) :
    MeasurePreserving (c.shift t) (volume.restrict (poly c R 0)) (volume.restrict (poly c R t)) := by
  have h := (B.measurePreserving t).restrict_preimage (compact_poly c R t).measurableSet
  have inj : Function.Injective (c.shift t) := (c.flow t).injective
  have eq : c.shift t ⁻¹' poly c R t = poly c R 0 := by
    rw [← B.image_poly ht, Set.preimage_image_eq _ inj]
  rwa [eq] at h

theorem Base.area (B : Base c R) (ht : Allowed c R t) :
    volume.real (poly c R t) = volume.real (poly c R 0) := by
  rw [Measure.real, Measure.real, ← B.image_poly ht, B.volume_image]

end Fibers.Slide
