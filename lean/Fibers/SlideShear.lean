-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideBand
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # Sliding the two caps

The speed along the base direction is the positive part of `z` minus the
positive part of its reflection. On the top cap this gives exactly the
displacement preserving all three moving barycentric coordinates. Reflection
handles the lower cap, and the map is the identity on the central band.
-/

namespace Corner

variable (c : Corner)

/-- The displacement vanishes on the middle band and is affine on each cap. -/
def speed (x : Pt) := max (c.z x) 0 - max (c.z (-x)) 0

def shift (t : ℝ) (x : Pt) := x + (t * c.speed x) • c.d

theorem continuous_z : Continuous c.z := by
  have hu := c.U.continuous_of_finiteDimensional
  have hv := c.V.continuous_of_finiteDimensional
  unfold z u v
  exact (continuous_const.sub (hu.comp (continuous_id.sub continuous_const))).sub
    (hv.comp (continuous_id.sub continuous_const))

theorem continuous_speed : Continuous c.speed :=
  (c.continuous_z.max continuous_const).sub ((c.continuous_z.comp continuous_neg).max continuous_const)

theorem continuous_shift (t : ℝ) : Continuous (c.shift t) :=
  continuous_id.add ((continuous_const.mul c.continuous_speed).smul continuous_const)

theorem shift_neg (t : ℝ) (x : Pt) : c.shift t (-x) = -c.shift t x := by
  have h : c.speed (-x) = -c.speed x := by simp [speed]
  simp [shift, h, add_comm]

theorem u_shift (t : ℝ) (x : Pt) : c.u (c.shift t x) = c.u x + t * c.speed x := by
  simp [u, shift]
  ring

theorem v_shift (t : ℝ) (x : Pt) : c.v (c.shift t x) = c.v x - t * c.speed x := by
  simp [v, shift]
  ring

@[simp] theorem z_shift (t : ℝ) (x : Pt) : c.z (c.shift t x) = c.z x := by
  rw [z, u_shift, v_shift, z]
  ring

@[simp] theorem speed_shift (t : ℝ) (x : Pt) : c.speed (c.shift t x) = c.speed x := by
  simp [speed, ← shift_neg]

@[simp] theorem shift_zero (x : Pt) : c.shift 0 x = x := by simp [shift]

theorem shift_shift (s t : ℝ) (x : Pt) : c.shift s (c.shift t x) = c.shift (s+t) x := by
  rw [shift, speed_shift, shift, shift]
  module

def flow (t : ℝ) : Pt ≃ₜ Pt where
  toFun := c.shift t
  invFun := c.shift (-t)
  left_inv x := by simp [shift_shift]
  right_inv x := by simp [shift_shift]
  continuous_toFun := c.continuous_shift t
  continuous_invFun := c.continuous_shift (-t)

end Corner

variable {c : Corner} {R : Finset Pt} {s t : ℝ} {x : Pt}

theorem Base.upper (B : Base c R) (hz : 0 < c.z x) : c.speed x = c.z x := by
  have h : c.z (-x) ≤ 0 := by rw [c.z_neg]; linarith [B.depth]
  rw [Corner.speed, max_eq_left hz.le, max_eq_right h, sub_zero]

theorem Base.transport_cap (B : Base c R) (ht : Allowed c R t)
    (hx : x ∈ poly c R t) (hz : 0 < c.z x) (s : ℝ) : c.shift (s-t) x ∈ poly c R s := by
  have sub : (R : Region) ⊆ poly c R s :=
    ((subset_insert _ _).trans (subset_insert _ _)).trans (subset_convexHull _ _)
  obtain ⟨l,r⟩ := B.wedge_poly ht hx
  refine c.cap_mem (t := s) (convex_convexHull _ _) (sub B.a) (sub B.b)
    (subset_convexHull ℝ _ (mem_insert _ _)) ?_ ?_ (by simpa using hz.le)
  · unfold Corner.left at l ⊢
    rw [c.u_shift, c.z_shift, B.upper hz]
    linarith
  · unfold Corner.right at r ⊢
    rw [c.v_shift, c.z_shift, B.upper hz]
    linarith

theorem Base.transport (B : Base c R) (ht : Allowed c R t)
    (hx : x ∈ poly c R t) (s : ℝ) : c.shift (s-t) x ∈ poly c R s := by
  rcases le_or_gt (c.z x) 0 with h | h
  · rcases le_or_gt (c.z (-x)) 0 with h' | h'
    · have e : c.speed x = 0 := by
        rw [Corner.speed, max_eq_right h, max_eq_right h', sub_self]
      simp only [Corner.shift, e, mul_zero, zero_smul, add_zero]
      exact convexHull_mono ((subset_insert _ _).trans (subset_insert _ _)) (B.central ht hx h h')
    · have e := B.symm_poly s _ (B.transport_cap ht (B.symm_poly t x hx) h' s)
      rwa [c.shift_neg, neg_neg] at e
  · exact B.transport_cap ht hx h s

/-- The geometric identification of the hull with the image under the slide. -/
theorem Base.image_poly (B : Base c R) (ht : Allowed c R t) :
    c.shift t '' poly c R 0 = poly c R t := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    simpa using B.transport B.zero hx t
  · intro y hy
    exact ⟨c.shift (0-t) y, B.transport ht hy 0, by simp [c.shift_shift]⟩

theorem Base.body (B : Base c R) (h : CubeLocal.Body (poly c R 0)) (ht : Allowed c R t) :
    CubeLocal.Body (poly c R t) := by
  refine ⟨compact_poly _ _ _, convex_convexHull _ _, ?_, B.symm_poly t⟩
  rw [← B.image_poly ht]
  change (interior (c.flow t '' poly c R 0)).Nonempty
  rw [← Homeomorph.image_interior]
  exact h.interiorNonempty.image _

end Fibers.Slide
