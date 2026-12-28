-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideBounds
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # The central band

All generators satisfy the two inequalities of the moving wedge, hence
the whole polygon does too. The section at `z = 0` therefore lies on the
base segment. Applying `clip` twice shows that a point between the two
base lines belongs to the convex hull of the fixed vertices.
-/

/-- Cutting a hull by a plane through its base. If the entire zero section
already belongs to the smaller hull, removing the apex keeps the lower half. -/
theorem clip {S : Region} (hs : S.Nonempty) {p x : Pt} {f : Pt → ℝ}
    (aff : ∀ (u v : Pt) (a b : ℝ), a + b = 1 →
      f (a • u + b • v) = a * f u + b * f v)
    (hp : f p = 1)
    (hz : ∀ w ∈ convexHull ℝ (insert p S), f w = 0 → w ∈ convexHull ℝ S)
    (hx : x ∈ convexHull ℝ (insert p S)) (hle : f x ≤ 0) :
    x ∈ convexHull ℝ S := by
  rcases hle.eq_or_lt with he | hlt
  · exact hz x hx he
  rw [convexHull_insert hs, mem_convexJoin] at hx
  obtain ⟨q, hq, y, hy, a, b, ha, hb, hab, rfl⟩ := hx
  have eq : q = p := hq
  subst q
  rw [aff _ _ _ _ hab, hp, mul_one] at hlt
  have fy : f y < 0 := by
    by_contra! h
    exact (not_lt_of_ge (add_nonneg ha (mul_nonneg hb h))) hlt
  let k := -f y / (1 - f y)
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1 - f y)).mpr (by linarith)
  have hak : a ≤ k := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - f y)).mpr
    nlinarith [congrArg (fun r => r * f y) hab]
  let w := k • p + (1-k) • y
  have hw : w ∈ convexHull ℝ S := by
    apply hz
    · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_insert _ _))
        (convexHull_mono (subset_insert p S) hy) hk.le (sub_nonneg.mpr hk1) (by ring)
    · unfold w
      rw [aff _ _ _ _ (by ring), hp, mul_one]
      have e : k * (1 - f y) = -f y := div_mul_cancel₀ _ (by linarith)
      linarith
  have h1 : a / k ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using hak)
  have h := (convex_convexHull ℝ S) hw hy (div_nonneg ha hk.le) (sub_nonneg.mpr h1) (by ring)
  have e : a / k * (1 - k) + (1 - a / k) = b := by
    linarith [div_mul_cancel₀ a hk.ne']
  unfold w at h
  rwa [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, div_mul_cancel₀ _ hk.ne', e] at h

namespace Corner
variable (c : Corner) {a b : ℝ}

theorem u_combo (x y : Pt) (h : a + b = 1) :
    c.u (a • x + b • y) = a * c.u x + b * c.u y := by
  simp only [u, map_sub, map_add, map_smul, smul_eq_mul]
  linear_combination c.U c.p * h

theorem v_combo (x y : Pt) (h : a + b = 1) :
    c.v (a • x + b • y) = a * c.v x + b * c.v y := by
  simp only [v, map_sub, map_add, map_smul, smul_eq_mul]
  linear_combination c.V c.p * h

theorem z_combo (x y : Pt) (a b : ℝ) (h : a + b = 1) :
    c.z (a • x + b • y) = a * c.z x + b * c.z y := by
  simp only [z, c.u_combo x y h, c.v_combo x y h]
  linear_combination -h

theorem wedge_convex (t : ℝ) : Convex ℝ {x | 0 ≤ c.left t x ∧ 0 ≤ c.right t x} := by
  intro x hx y hy a b ha hb h
  have l := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  have r := add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  simp only [mem_ofPred_eq, left, right, c.u_combo x y h, c.v_combo x y h, c.z_combo x y a b h]
  unfold left at l
  unfold right at r
  constructor <;> linarith

end Corner

variable {c : Corner} {R : Finset Pt} {t : ℝ} {x : Pt}

theorem Base.wedge_poly (B : Base c R) (ht : Allowed c R t) (hx : x ∈ poly c R t) :
    0 ≤ c.left t x ∧ 0 ≤ c.right t x := by
  refine convexHull_min ?_ (c.wedge_convex t) hx
  intro q hq
  simp only [mem_insert_iff, Finset.mem_coe] at hq
  rcases hq with rfl | rfl | hq
  · simp [Corner.left, Corner.right]
  · have l := (ht _ (B.symm _ B.a)).1
    have r := (ht _ (B.symm _ B.b)).2
    simp only [mem_ofPred_eq, Corner.left, Corner.right, c.u_neg, c.v_neg, c.z_neg, c.u_a,
      c.v_b, c.z_a, c.z_b, c.u_tip, c.v_tip, c.z_tip] at l r ⊢
    constructor <;> linarith
  · exact ht q hq

theorem Base.section_mem (B : Base c R) (ht : Allowed c R t) (hx : x ∈ poly c R t)
    (hz : c.z x = 0) : x ∈ convexHull ℝ (R : Region) := by
  obtain ⟨l,r⟩ := B.wedge_poly ht hx
  exact c.base_mem (convex_convexHull _ _) (subset_convexHull ℝ _ B.a)
    (subset_convexHull ℝ _ B.b) l r hz

theorem Base.central (B : Base c R) (ht : Allowed c R t) (hx : x ∈ poly c R t)
    (hz : c.z x ≤ 0) (hz' : c.z (-x) ≤ 0) : x ∈ convexHull ℝ (R : Region) := by
  have sub : convexHull ℝ (R : Region) ⊆ convexHull ℝ (insert (-c.tip t) (R : Region)) :=
    convexHull_mono (subset_insert _ _)
  have h := clip (insert_nonempty (-c.tip t) (R : Region)) c.z_combo c.z_tip
    (fun _ hw e => sub (B.section_mem ht hw e)) hx hz
  refine clip (S := (R : Region)) ⟨c.a, B.a⟩ (f := fun y => c.z (-y)) ?_ ?_ ?_ h hz'
  · intro u v a b hab
    rw [neg_add, ← smul_neg, ← smul_neg, c.z_combo _ _ _ _ hab]
  · simp
  · intro w hw he
    have hw' : w ∈ poly c R t := convexHull_mono (subset_insert _ _) hw
    have hneg := B.section_mem ht (B.symm_poly t w hw') he
    have e : (LinearEquiv.neg ℝ : Pt ≃ₗ[ℝ] Pt) '' convexHull ℝ (R : Region) =
        convexHull ℝ (R : Region) := by
      rw [← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull]
      exact congrArg (convexHull ℝ) (neg_image_eq B.symm)
    exact e.subset ⟨-w, hneg, neg_neg _⟩

end Fibers.Slide
