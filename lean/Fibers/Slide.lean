-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideVolume
public import Fibers.SlideMoment
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # A two-sided slide for centrally symmetric polygons

The construction follows Meckes, *On symmetric versions of Sylvester's problem*,
Theorem 2.9 (https://arxiv.org/pdf/math/0305411, pp. 4–5).

* `setup` selects the apex, its neighbors and the set of fixed vertices.
* `Base.bounds` supplies the two stopping times and proves loss of a generator
  at either endpoint, which suffices for the polygon induction.
* `Base.image_poly` identifies the deformed hull with the image of the original
  polygon under a homeomorphism. `Base.push` gives the change of variables.
* `objective_convex` in SlideMoment applies to arbitrary parallel motions with
  this measure transport. It uses the squared determinant of two sampled points.
-/

/-- The two-sided symmetric polygon slide of Meckes, Theorem 2.9. -/
theorem meckesSlide : Fibers.Plane.MeckesSlide := by
  intro n K hK hpoly hbox
  obtain ⟨c, R, B, hn, eq⟩ := setup n K hK hpoly hbox
  obtain ⟨l, r, hl, hr, hallowed, hleft, hright⟩ := B.bounds hn
  have h₀ : CubeLocal.Body (poly c R 0) := eq.symm ▸ hK
  have bodies : ∀ t ∈ Icc l r, CubeLocal.Body (poly c R t) :=
    fun t ht => B.body h₀ (hallowed t ht)
  have area : ∀ t ∈ Icc l r, volume.real (poly c R t) = volume.real (poly c R 0) :=
    fun t ht => B.area (hallowed t ht)
  refine ⟨l, r, poly c R, hl, hr, eq, moving_poly c R, bodies, ?_, ?_, hleft, hright⟩
  · exact fun t ht => (area t ht).trans (congrArg volume.real eq)
  · exact objective_convex (convex_Icc l r) h₀.compact c.d c.continuous_speed bodies area
      (fun t ht => B.push (hallowed t ht)) (fun t _ => (c.flow t).measurableEmbedding)

end Fibers.Slide
