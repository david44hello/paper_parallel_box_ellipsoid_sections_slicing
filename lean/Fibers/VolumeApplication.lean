-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Volume
public import Fibers.Brunn

@[expose] public section
open Set
namespace Fibers.Volume
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ} {c v : Vec n}

/-- The volume majorant application after Proposition 4.5, including both
directions of rigidity in fiber dimension at least two. -/
theorem volume_majorant (hn : 2 ≤ n) (hk : Axial K b V) (hm : Centroids K b c v)
    (hd : Bound K b V) :
    FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
    (G (weighted K V) = 0 ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧
      Cylinder K b v ∧ G (uniform (sectionAt K 0)) = 0) :=
  application (bm n hk.dimension) (bmEq n hk.dimension) hn hk hm hd

end Fibers.Volume
