-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Closed
public import Fibers.Coordinate

@[expose] public section
open Set
namespace Fibers.Coordinate

theorem coordinate_tree {d : ℕ} (T : SimpleGraph (Fin d)) (K : Fin d → Fin d → Set (Vec 2))
    (hd : 2 ≤ d) (ht : T.IsTree)
    (hk : ∀ i j, i < j → T.Adj i j → Body (K i j) ∧ Fibers.Symmetric (K i j)) :
    Body (edgeSum T K) ∧ Fibers.Symmetric (edgeSum T K) ∧ Sharp (edgeSum T K) :=
  sharp_edges T K planar_stability hd ht hk

end Fibers.Coordinate
