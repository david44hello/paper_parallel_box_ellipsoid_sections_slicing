-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Inputs.Published
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # Coordinates at an exposed vertex

The origin for the affine coordinates `u` and `v` is the apex `p`. The other
two vertices of the triangle have coordinates (1,0) and (0,1). The third
barycentric coordinate `z = 1 - u - v` is unchanged by sliding parallel to
the base. At time `t` the apex has coordinates (t,-t), so the two other
barycentric coordinates become `left = u - t*z` and `right = v + t*z`.
-/

abbrev Pt := Vec 2

/-- Two coordinate functionals dual to the edges from the apex. -/
structure Corner where
  p : Pt
  a : Pt
  b : Pt
  U : Pt →ₗ[ℝ] ℝ
  V : Pt →ₗ[ℝ] ℝ
  ua : U (a - p) = 1
  ub : U (b - p) = 0
  va : V (a - p) = 0
  vb : V (b - p) = 1

namespace Corner

variable (c : Corner)

def u (x : Pt) := c.U (x - c.p)
def v (x : Pt) := c.V (x - c.p)
def z (x : Pt) := 1 - c.u x - c.v x
def d := c.a - c.b
def tip (t : ℝ) := c.p + t • c.d
def left (t : ℝ) (x : Pt) := c.u x - t * c.z x
def right (t : ℝ) (x : Pt) := c.v x + t * c.z x

@[simp] theorem u_p : c.u c.p = 0 := by simp [u]
@[simp] theorem v_p : c.v c.p = 0 := by simp [v]
@[simp] theorem u_a : c.u c.a = 1 := c.ua
@[simp] theorem v_a : c.v c.a = 0 := c.va
@[simp] theorem u_b : c.u c.b = 0 := c.ub
@[simp] theorem v_b : c.v c.b = 1 := c.vb
@[simp] theorem z_p : c.z c.p = 1 := by simp [z]
@[simp] theorem z_a : c.z c.a = 0 := by simp [z]
@[simp] theorem z_b : c.z c.b = 0 := by simp [z]

theorem u_neg (x : Pt) : c.u (-x) = 2 * c.u 0 - c.u x := by
  simp only [u, map_sub, map_neg, map_zero]
  ring

theorem v_neg (x : Pt) : c.v (-x) = 2 * c.v 0 - c.v x := by
  simp only [v, map_sub, map_neg, map_zero]
  ring

theorem z_neg (x : Pt) : c.z (-x) = 2 * c.z 0 - c.z x := by
  rw [z, u_neg, v_neg, z, z]
  ring

@[simp] theorem U_d : c.U c.d = 1 := by
  rw [show c.d = (c.a - c.p) - (c.b - c.p) by unfold d; abel, map_sub, c.ua, c.ub, sub_zero]

@[simp] theorem V_d : c.V c.d = -1 := by
  rw [show c.d = (c.a - c.p) - (c.b - c.p) by unfold d; abel, map_sub, c.va, c.vb, zero_sub]

def axes : Pt →ₗ[ℝ] Pt := LinearMap.pi ![c.U, c.V]

theorem axes_surj : Function.Surjective c.axes := by
  intro x
  refine ⟨x 0 • (c.a - c.p) + x 1 • (c.b - c.p), ?_⟩
  ext i
  fin_cases i
  · change c.U _ = x 0
    simp [map_add, map_smul, c.ua, c.ub]
  · change c.V _ = x 1
    simp [map_add, map_smul, c.va, c.vb]

theorem ext_uv {x y : Pt} (hu : c.u x = c.u y) (hv : c.v x = c.v y) : x = y := by
  suffices x - c.p = y - c.p from sub_left_inj.mp this
  apply LinearMap.injective_iff_surjective.mpr c.axes_surj
  ext i
  fin_cases i
  · exact hu
  · exact hv

theorem expand (t : ℝ) (x : Pt) :
    x = c.left t x • c.a + c.right t x • c.b + c.z x • c.tip t := by
  have h : c.left t x + c.right t x + c.z x = 1 := by unfold left right z; ring
  have e : c.left t x • c.a + c.right t x • c.b + c.z x • c.tip t - c.p =
      c.left t x • (c.a - c.p) + c.right t x • (c.b - c.p) + c.z x • (t • c.d) := by
    have eq := congrArg (fun r : ℝ => r • c.p) h
    simp only [add_smul, one_smul] at eq
    unfold tip
    rw [smul_add, smul_sub, smul_sub]
    linear_combination (norm := module) eq
  apply c.ext_uv
  · unfold u
    rw [e]
    simp only [map_add, map_smul, c.ua, c.ub, c.U_d, smul_eq_mul, left, u]
    ring
  · unfold v
    rw [e]
    simp only [map_add, map_smul, c.va, c.vb, c.V_d, smul_eq_mul, right, v]
    ring

end Corner

theorem neg_image_eq {S : Region} (hs : ∀ x ∈ S, -x ∈ S) :
    (LinearEquiv.neg ℝ : Pt ≃ₗ[ℝ] Pt) '' S = S := by
  exact Subset.antisymm (image_subset_iff.mpr hs) fun x hx => ⟨-x, hs x hx, neg_neg x⟩

theorem extreme_neg {K : Region} (hK : CubeLocal.Body K) :
    ∀ x ∈ K.extremePoints ℝ, -x ∈ K.extremePoints ℝ := by
  intro x hx
  have h := image_extremePoints (𝕜 := ℝ) (LinearEquiv.neg ℝ : Pt ≃ₗ[ℝ] Pt) K
  rw [neg_image_eq hK.symm] at h
  exact h.subset ⟨x, hx, rfl⟩

/-- Full dimensionality supplies a vertex off the kernel. -/
theorem exists_off {K S : Region} (hK : CubeLocal.Body K) (hS : convexHull ℝ S = K)
    (g : Pt →ₗ[ℝ] ℝ) (hg : g ≠ 0) : ∃ x ∈ S, g x ≠ 0 := by
  by_contra! h
  have sub : K ⊆ (LinearMap.ker g : Region) := by
    rw [← hS]
    exact convexHull_min (fun x hx => LinearMap.mem_ker.mpr (h x hx)) (LinearMap.ker g).convex
  exact hg (LinearMap.ker_eq_top.mp ((LinearMap.ker g).eq_top_of_nonempty_interior'
    (hK.interiorNonempty.mono (interior_mono sub))))

def energy (x : Pt) := (x 0)^2 + (x 1)^2

theorem energy_pos {x : Pt} (hx : x ≠ 0) : 0 < energy x := by
  unfold energy
  by_contra! h
  apply hx
  ext i
  fin_cases i
  · change x 0 = 0
    nlinarith [sq_nonneg (x 1)]
  · change x 1 = 0
    nlinarith [sq_nonneg (x 0)]

theorem exposed {K S : Region} (hK : CubeLocal.Body K) (hS : convexHull ℝ S = K)
    (hf : S.Finite) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ (p : Pt) (F G : Pt →ₗ[ℝ] ℝ), p ∈ S ∧ p ≠ 0 ∧
      (∀ x ∈ S, x ≠ p → 0 < F (x - p)) ∧ G p = 0 ∧ ∃ y ∈ S, 0 < G y := by
  obtain ⟨x, hx, hx0⟩ := exists_off hK hS (LinearMap.proj 0) (by
    intro e
    have := LinearMap.congr_fun e ![1, 0]
    change (1 : ℝ) = 0 at this
    exact one_ne_zero this)
  obtain ⟨p, hp, hm⟩ := Set.exists_min_image S (fun x => -energy x) hf ⟨x, hx⟩
  have ep : 0 < energy p := (energy_pos (x := x) (by
    intro e; rw [e, map_zero] at hx0; contradiction)).trans_le (neg_le_neg_iff.mp (hm x hx))
  have hp0 : p ≠ 0 := by intro e; simp [e, energy] at ep
  let F : Pt →ₗ[ℝ] ℝ := (-p 0) • LinearMap.proj 0 - p 1 • LinearMap.proj 1
  let G : Pt →ₗ[ℝ] ℝ := p 0 • LinearMap.proj 1 - p 1 • LinearMap.proj 0
  have hg : G ≠ 0 := by
    intro e
    have h := LinearMap.congr_fun e ![-p 1, p 0]
    simp [G] at h
    unfold energy at ep
    nlinarith
  obtain ⟨y, hy, hy0⟩ := exists_off hK hS G hg
  refine ⟨p, F, G, hp, hp0, ?_, by simp [G, mul_comm], ?_⟩
  · intro q hq hqp
    have eqp := energy_pos (sub_ne_zero.mpr hqp)
    have h := neg_le_neg_iff.mp (hm q hq)
    simp only [energy, Pi.sub_apply] at eqp h
    simp [F]
    nlinarith
  · rcases lt_or_gt_of_ne hy0 with h | h
    · exact ⟨-y, hs y hy, by rw [map_neg]; linarith⟩
    · exact ⟨y, hy, h⟩

def others (S : Region) (p : Pt) : Region := {x ∈ S | x ≠ p ∧ x ≠ -p}

/-- Choose the supporting rays by taking extrema of a signed slope.
The denominator is the gap from the supporting line at p. -/
theorem choose_corner {K S : Region} (hK : CubeLocal.Body K) (hS : convexHull ℝ S = K)
    (hf : S.Finite) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ c : Corner, c.p ∈ S ∧ c.p ≠ 0 ∧ c.a ∈ others S c.p ∧ c.b ∈ others S c.p ∧
      ∀ x ∈ others S c.p, 0 ≤ c.u x ∧ 0 ≤ c.v x := by
  obtain ⟨p, F, G, hp, hp0, hF, hG, y, hy, gy⟩ := exposed hK hS hf hs
  let R := others S p
  have yo : y ∈ R := ⟨hy, by intro e; rw [e, hG] at gy; exact lt_irrefl _ gy,
    by intro e; simp [e, hG] at gy⟩
  have mo : -y ∈ R := ⟨hs y hy, by intro e; apply yo.2.2; rw [← e, neg_neg],
    fun e => yo.2.1 (neg_injective e)⟩
  have fr : R.Finite := hf.subset fun _ h => h.1
  let slope (x : Pt) := G (x - p) / F (x - p)
  have pos : ∀ x ∈ R, 0 < F (x - p) := fun x hx => hF x hx.1 hx.2.1
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image R slope fr ⟨y, yo⟩
  obtain ⟨b, hb, hmax⟩ := Set.exists_min_image R (fun x => -slope x) fr ⟨y, yo⟩
  have lt : slope a < slope b := by
    have sy : 0 < slope y := div_pos (by rw [map_sub, hG, sub_zero]; exact gy) (pos y yo)
    have sm : slope (-y) < 0 := div_neg_of_neg_of_pos
      (by rw [map_sub, map_neg, hG, sub_zero]; exact neg_neg_of_pos gy) (pos _ mo)
    exact lt_of_le_of_lt (hmin _ mo) (sm.trans (sy.trans_le (neg_le_neg_iff.mp (hmax y yo))))
  let L := slope b • F - G
  let M := G - slope a • F
  have lval (x : Pt) (hx : x ∈ R) : L (x - p) = (slope b - slope x) * F (x - p) := by
    rw [sub_mul, show slope x * F (x - p) = G (x - p) from div_mul_cancel₀ _ (pos x hx).ne']
    rfl
  have mval (x : Pt) (hx : x ∈ R) : M (x - p) = (slope x - slope a) * F (x - p) := by
    rw [sub_mul, show slope x * F (x - p) = G (x - p) from div_mul_cancel₀ _ (pos x hx).ne']
    rfl
  have la : 0 < L (a - p) := by rw [lval a ha]; exact mul_pos (sub_pos.mpr lt) (pos a ha)
  have mb : 0 < M (b - p) := by rw [mval b hb]; exact mul_pos (sub_pos.mpr lt) (pos b hb)
  let U := (L (a - p))⁻¹ • L
  let V := (M (b - p))⁻¹ • M
  refine ⟨⟨p, a, b, U, V, ?_, ?_, ?_, ?_⟩, hp, hp0, ha, hb, ?_⟩
  · exact inv_mul_cancel₀ la.ne'
  · simp [U, lval b hb]
  · simp [V, mval a ha]
  · exact inv_mul_cancel₀ mb.ne'
  · intro x hx
    change 0 ≤ (L (a - p))⁻¹ * L (x - p) ∧ 0 ≤ (M (b - p))⁻¹ * M (x - p)
    rw [lval x hx, mval x hx]
    exact ⟨mul_nonneg (inv_nonneg.mpr la.le) (mul_nonneg (sub_nonneg.mpr
      (neg_le_neg_iff.mp (hmax x hx))) (pos x hx).le),
      mul_nonneg (inv_nonneg.mpr mb.le) (mul_nonneg (sub_nonneg.mpr (hmin x hx)) (pos x hx).le)⟩

end Fibers.Slide
