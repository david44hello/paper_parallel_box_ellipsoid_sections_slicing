-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Stable
public import Fibers.CommonBend
public import Fibers.Blocks
public import Fibers.Ellipsoid
public import Fibers.Majorant

@[expose] public section
namespace Fibers

/-- Intermediate deductions in Sections 2 through 7. The planar slide is
proved separately in Slide.lean and applied in Closed.lean. -/
theorem results :
    Profile.ProfileClaim ∧ Profile.RadialClaim ∧ BlocksClaim ∧ EdgeClaim ∧
    ParallelClaim ∧ EllipsoidClaim ∧ MajorantClaim ∧ BendClaim ∧ LineClaim ∧
    (Plane.MeckesSlide → PlaneClaim ∧ StabilityClaim ∧ TreeClaim) :=
  ⟨Profile.profile, concave_radii, scaled_blocks, Edges.edgeClaim, parallel_sections,
    Ellipsoid.prop44, majorant, common_bend, Sums.lineClaim,
    fun h => ⟨Plane.planeClaim h, stability h, Plane.treeClaim h⟩⟩

end Fibers
