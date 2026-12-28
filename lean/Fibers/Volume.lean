-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeCylinder
public import Fibers.VolumeTrace
public import Fibers.VolumeLine

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

variable {c v : Vec n}

/-- The geometric application following Proposition 4.5. Brunn–Minkowski
and its midpoint equality case are proved in Brunn.lean.
The cylinder in the equality case includes the closed end faces. -/
theorem application (bm : BrunnMinkowski n) (be : BrunnMinkowskiEquality n)
    (hn : 2 ≤ n) (hk : Axial K b V) (hm : Centroids K b c v) (hd : Bound K b V) :
    FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
    (G (weighted K V) = 0 ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧
      Cylinder K b v ∧ G (Fibers.uniform (sectionAt K 0)) = 0) :=
  ⟨(comparison bm hk hm hd).1,(comparison bm hk hm hd).2.1,rigidity bm be hn hk hm hd⟩

end Fibers.Volume
