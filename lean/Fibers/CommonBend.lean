-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendSigns
public import Fibers.BendZero
public import Fibers.BendGradient

@[expose] public section
namespace Fibers

/-- Theorem 6.1. Uniform mass, a single common bend and arbitrary odd
centers compatible with convexity. Equality characterizes parallelepipeds. -/
theorem common_bend : BendClaim := by
  apply BendVary.bendClaim_of_gradient
  intro k d hd hc hi
  rcases d.ht.eq_or_lt with he | he
  · exact (hd.large.not_gt (BendVary.zero_t d hd.dim hd.pos he.symm)).elim
  · exact BendVary.signs d he (fun _ => BendVary.endpoint_gradient d)

end Fibers
