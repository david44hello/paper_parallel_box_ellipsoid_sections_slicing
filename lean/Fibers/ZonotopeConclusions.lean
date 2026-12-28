-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Zonotope
public import Fibers.Closed

@[expose] public section
noncomputable section
open Set
open scoped Pointwise Classical
namespace Fibers.Zonotope

variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Vec d} {K : Set (Vec d)}

/-- The consequence for at most d+1 nonzero directions. -/
theorem direction_bound (hK : Body K) (hz : K = ∑ i, segment ℝ (-v i) (v i))
    (hc : (directions v).ncard ≤ d+1) : Sharp K :=
  sharp_of_directions planar_stability hK hz hc

theorem construction (h : Built v) (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    Sharp (∑ i, segment ℝ (-(c i • v i)) (c i • v i)) :=
  h.sharp planar_stability c hc

end Fibers.Zonotope
