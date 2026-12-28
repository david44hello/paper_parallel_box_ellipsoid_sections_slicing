-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Cylinder

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace Fibers

theorem axial_of_projection {d : ℕ} (hd : 0 < d) {K : Set (Vec (d+1))} {L : ℝ}
    (hk : Body K) (hs : Symmetric K) (hp : head '' K = Icc (-L) L) :
    Axial K L 0 := by
  have hi : IsOpenMap (head : Vec (d+1) → ℝ) :=
    isOpenMap_fst.comp (Parallel.pack d).symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have hne := (hk.2.2.image head).mono (hi.image_interior_subset K)
  rw [hp, interior_Icc] at hne
  have hl := Set.nonempty_Ioo.mp hne
  exact ⟨hd,by linarith,hk,hs,hp,convexOn_const _ (convex_Ico _ _),fun _ _ _ _ _ => le_rfl⟩

theorem slicing_box : SlicingBox := by
  intro d hd K L hk hs hp hb
  exact isotropic_box (axial_of_projection hd hk hs hp) hb

theorem slicing_ellipsoid : SlicingEllipsoid := by
  rintro d hd K L hk hs hp ⟨c,v,h⟩
  have ha := axial_of_projection hd hk hs hp
  rw [← cylinder_unit]
  exact ⟨isotropic_ellipsoid ha h,ellipsoid_rigidity ha h,cylinder_strict⟩

end Fibers
