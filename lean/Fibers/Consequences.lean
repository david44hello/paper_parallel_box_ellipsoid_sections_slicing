-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.MovingFrame
public import Fibers.OneDimensional
public import Fibers.VolumeApplication
public import Fibers.ZonotopeConclusions

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Fibers.Volume
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ} {c v : Vec n}

theorem trace_criterion (hk : Axial K b V)
    (hm : Centroids K b c v) {N : Mat n} (hN : N.PosDef) (hd : N.det = 1)
    (ht : TraceBound K b N) : Bound K b V :=
  bound_of_trace (bm n hk.dimension) hk hm hN hd ht

theorem proportional_criterion (hk : Axial K b V)
    (hm : Centroids K b c v) {B : Mat n} (hB : B.PosDef)
    (hprop : ∀ᵐ t ∂volume.restrict (Ico 0 b), ∃ a : ℝ, C (rho K) t = a • B)
    (hsec : ∀ᵐ t ∂volume.restrict (Ico 0 b),
      ((12:ℝ) • C (rho K) t).det ≤ volume.real (sectionAt K t) ^ 2) :
    Bound K b V :=
  bound_of_proportional (bm n hk.dimension) hk hm hB hprop hsec

end Fibers.Volume

open scoped Classical
namespace Fibers.Zonotope

/-- Rank consequences for a minimal-dimensional failure after omission of
zeros and combination of parallel generators. -/
theorem obstruction {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Vec d}
    (hr : Reduced v) (h : MinimalFailure v) :
    3 ≤ d ∧ d+2 ≤ (directions v).ncard ∧ (∀ i, rank (erase v i) = d) ∧
      ∀ P : ι → Prop, 2 ≤ Fintype.card {i // P i} → 2 ≤ Fintype.card {i // ¬ P i} →
        d+2 ≤ rank (part v P) + rank (part v (fun i => ¬ P i)) :=
  ⟨h.dimension planar_stability,h.many planar_stability,h.delete planar_stability,h.partition hr⟩

end Fibers.Zonotope
