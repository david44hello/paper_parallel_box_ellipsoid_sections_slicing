-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.PlaneSlide

@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278

namespace Fibers.Plane

/-- The fourth power of the planar isotropic constant. -/
def objective (K : Region) := (Affine.cov (Fibers.uniform K)).det / (volume.real K)^2

/-- A polygon with a given bound on its number of generating points. -/
def Polygon (n : ℕ) (K : Region) :=
  ∃ s : Finset (Vec 2), s.card ≤ n ∧ K = convexHull ℝ (s : Set (Vec 2))

/-- The two-sided polygonal slide in the proof of Theorem 2.9 of Meckes,
"On symmetric versions of Sylvester's problem", arXiv math/0305411.
A symmetric polygon other than a parallelogram has a pair of opposite
vertices that can slide in both directions until two vertices are lost.
The area stays fixed. Convexity of the normalized second moment along
the slide is Proposition 2.7 with N = p = 2, using the identity in the
proof of Corollary 2.10. Only weak convexity is used here. -/
def MeckesSlide : Prop :=
  ∀ (n : ℕ) (K : Region), CubeLocal.Body K → Polygon n K → ¬ CenteredBox K →
    ∃ (a b : ℝ) (P : ℝ → Region),
      a < 0 ∧ 0 < b ∧ P 0 = K ∧ Moving P ∧
      (∀ t ∈ Icc a b, CubeLocal.Body (P t)) ∧
      (∀ t ∈ Icc a b, volume.real (P t) = volume.real K) ∧
      ConvexOn ℝ (Icc a b) (fun t => objective (P t)) ∧
      (∃ m < n, Polygon m (P a)) ∧ (∃ m < n, Polygon m (P b))

end Fibers.Plane
