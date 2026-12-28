-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.ParallelShape
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

/-- Density conversion before invoking the block inequality. The map in
`rectify` first chooses the middle basis and then restores the original shear. -/
theorem to_product (hK : Axial K b V) {c v : Vec n}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-b) b), TranslateOf (cube n) (sectionAt K x) (c + x • v)) :
    ∃ (T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) (f : ℝ → Vec n),
      Rectified K b T f ∧ Scales (.finite b) (shift V) f (ones n) ∧
      weighted K V =ᵐ[volume] LogConcaveEntropy278.Affine.transform T 0
        (productDensity (.finite b) (shift V) f (ones n) (fun _ => rho 1) (slots n)) := by
  obtain ⟨T, f, hr⟩ := rectify hK h
  exact ⟨T, f, hr, scales hK hr, weighted_eq_product hK hr⟩

/-- Corollary 4.3 from Theorem 4.1, with no additional regularity or
endpoint assumptions on the sections or weight. -/
theorem parallelClaim (hb : Fibers.BlocksClaim) : Fibers.ParallelClaim := by
  rintro n K b V hK ⟨c, v, h⟩
  obtain ⟨T, f, hr⟩ := rectify hK h
  obtain ⟨hfin, hgap, he⟩ := blocks hb hK hr
  exact ⟨hfin, hgap, fun hz => rigid hK hr (he.mp hz),
    fun h => centered_zero hK h.1 h.2⟩

end Fibers.Parallel
