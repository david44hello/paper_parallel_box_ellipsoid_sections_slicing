-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesApply
@[expose] public section

/-!
# Common edge directions for parallelepiped fibers

`Fibers.Edges.edgeClaim` proves `Fibers.EdgeClaim` in the coordinates of `Fibers.Definitions`.
For the general finite-dimensional inner product space theorem, use
`Fibers.Edges.common_edges` from `Fibers.EdgesCore`.
-/
