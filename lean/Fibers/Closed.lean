-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Slide
public import Fibers.Main
public import Fibers.Complement
public import Fibers.Intervals
public import Fibers.RadialRegular

@[expose] public section
namespace Fibers

/-- Lemma 5.2, using the proved two-sided polygon slide. -/
theorem planar_stability : PlaneClaim := Plane.planeClaim Slide.meckesSlide

theorem box_stability : StabilityClaim := stability Slide.meckesSlide

theorem tree_sums : TreeClaim := treeClaim_of_planeClaim planar_stability

theorem parallel_stability :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (B : Set (Vec (d+1))) (L : ℝ) (W : ℝ → ℝ),
      Axial B L W → (∃ c v : Vec d, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (-L) L),
        TranslateOf (cube d) (sectionAt B x) (c + x • v)) →
      distance (weighted B W) ≤ C * G (weighted B W) := collinear_stability Slide.meckesSlide

end Fibers
