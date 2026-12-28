-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

namespace Fibers

theorem forcing {P q r x a D s t : ℝ → ℝ} {u : ℝ}
    (hp : HasDerivAt P ((x u - 2*a u - D u)*P u) u)
    (hq : HasDerivAt q ((3-2*a u)*q u - 2*r u) u)
    (hr : HasDerivAt r ((2-a u)*r u - 1) u)
    (hx : HasDerivAt x (x u - 2*a u - D u + s u - 2*t u) u)
    (hpos : 0 < P u) :
    HasDerivAt (fun v => P v - 3*q v)
      ((3-2*a u)*(P u - 3*q u) - ((3-x u)*P u - 6*r u) - D u*P u) u ∧
    HasDerivAt (fun v => (3-x v)*P v - 6*r v)
      ((2-a u)*((3-x u)*P u - 6*r u) - P u*
        (6-4*x u+(x u)^2+s u+(1-x u)*a u-2*t u-6/P u+(2-x u)*D u)) u := by
  constructor
  · convert hp.sub (hq.const_mul 3) using 1
    ring
  · convert (((hasDerivAt_const u (3 : ℝ)).sub hx).mul hp).sub
        (hr.const_mul 6) using 1
    simp only [Pi.sub_apply]
    field_simp [ne_of_gt hpos]
    ring

end Fibers
