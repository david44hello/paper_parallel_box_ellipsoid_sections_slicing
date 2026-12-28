-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BlocksLawGap
public import Fibers.BlockProfile
public import Fibers.Parallel

@[expose] public section
noncomputable section
namespace Fibers

/-- Theorem 4.1. The ambient dimension is determined by the axial and block slots.
Equality forces a finite endpoint and the stated alternatives for the factors. -/
theorem scaled_blocks : BlocksClaim := by
  intro k N L V f dims ρ e hs hρ
  let index := Σ i, Fin (dims i)
  let r : Fin (Fintype.card index) ≃ index := (Fintype.equivFin index).symm
  let p := scaleProfile L V f dims r
  have hr : p.Regular := hs.regular r
  have hc : p.Comparison := hs.comparison r
  have hi : BlocksLaw.Input p f dims :=
    ⟨hs,fun _ _ => rfl, Clock.mass_pos hr hr.interval,hc.1,hs.int_potential⟩
  have hd : (p.A 0).det = BlocksLaw.widthDet p f dims := Scales.avg_matrix r
  obtain ⟨hfin,hgap,he⟩ := hi.comparison hρ e hd hc
  exact ⟨hfin,hgap,he.trans ⟨hs.shape_of_rigid r,hs.rigid_of_shape r⟩⟩

/-- Corollary 4.3. Almost all fibers are boxes with centers on one ambient line. -/
theorem parallel_sections : ParallelClaim := Parallel.parallelClaim scaled_blocks

end Fibers
