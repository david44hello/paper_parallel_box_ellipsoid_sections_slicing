-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackRay

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

/-! # Section 5. Initial slack

* `stabinitial` takes a normalized finite `Stability.HalfProfile` and a maximizing index.
* `Ray.stabinitial` gives the corresponding estimate on the infinite ray.
* `stabres`, `center_cost` and `stability` apply the finite result to moving centers.
* `initial_slack` works directly with the survival-time data of Section 2.
  `Box.diagonal` proves its hypotheses from the original finite-interval functions.

The constant is dimension independent. No attempt has been made to optimize it.
-/

end Fibers.Slack
