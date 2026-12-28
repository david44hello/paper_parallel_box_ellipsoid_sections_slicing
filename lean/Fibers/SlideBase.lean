-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideFrame
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # Removing the two apices

Extremality excludes every other vertex from the closed triangle and from
the continuations of its sides. Symmetry puts the origin on or below the
base line. In the equality case the only remaining vertices are the two
neighbors, and twice the coordinate map sends the polygon to the unit cube.
-/

namespace Corner

variable (c : Corner) {x : Pt} {t : ℝ}

@[simp] theorem tip_zero : c.tip 0 = c.p := by simp [tip]
@[simp] theorem u_tip : c.u (c.tip t) = t := by simp [u, tip]
@[simp] theorem v_tip : c.v (c.tip t) = -t := by simp [v, tip]
@[simp] theorem z_tip : c.z (c.tip t) = 1 := by simp [z]

theorem sum_coords (t : ℝ) (x : Pt) : c.left t x + c.right t x + c.z x = 1 := by
  unfold left right z
  ring

/-- The cap is exactly the portion of the wedge above its base line. -/
theorem cap_mem {D : Region} (hD : Convex ℝ D) (ha : c.a ∈ D) (hb : c.b ∈ D)
    (hp : c.tip t ∈ D) (hl : 0 ≤ c.left t x) (hr : 0 ≤ c.right t x) (hz : 0 ≤ c.z x) :
    x ∈ D := by
  have H := hD.sum_mem (t := Finset.univ) (w := ![c.left t x, c.right t x, c.z x])
    (z := ![c.a, c.b, c.tip t])
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three, add_assoc] using c.sum_coords t x)
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three, ← add_assoc, ← c.expand t x] using H

theorem base_mem {D : Region} (hD : Convex ℝ D) (ha : c.a ∈ D) (hb : c.b ∈ D)
    (hl : 0 ≤ c.left t x) (hr : 0 ≤ c.right t x) (hz : c.z x = 0) : x ∈ D := by
  have eq := c.expand t x
  rw [hz, zero_smul, add_zero] at eq
  exact eq.symm ▸ hD ha hb hl hr (by linarith [c.sum_coords t x])

theorem loss_segment {y : Pt} (hz : c.z x < 0)
    (h : x = (1 - c.z x) • y + c.z x • c.tip t) : y ∈ segment ℝ x (c.tip t) := by
  have pos : 0 < 1 - c.z x := by linarith
  refine ⟨(1 - c.z x)⁻¹, (1 - c.z x)⁻¹ * (-c.z x), by positivity,
    mul_nonneg (inv_nonneg.mpr pos.le) (neg_nonneg.mpr hz.le), ?_, ?_⟩
  · field_simp
    ring
  · have h' := congrArg (fun z : Pt => (1 - c.z x)⁻¹ • z) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ pos.ne', one_smul] at h'
    rw [h', mul_neg, neg_smul]
    abel

theorem lose_a (hz : c.z x < 0) (hr : c.right t x = 0) :
    c.a ∈ segment ℝ x (c.tip t) := by
  apply c.loss_segment hz
  have hl : c.left t x = 1 - c.z x := by linarith [c.sum_coords t x]
  simpa only [hl, hr, zero_smul, add_zero] using c.expand t x

theorem lose_b (hz : c.z x < 0) (hl : c.left t x = 0) :
    c.b ∈ segment ℝ x (c.tip t) := by
  apply c.loss_segment hz
  have hr : c.right t x = 1 - c.z x := by linarith [c.sum_coords t x]
  simpa only [hl, hr, zero_smul, zero_add] using c.expand t x

theorem strict_at_vertex {K : Region} (hK : CubeLocal.Body K)
    (hp : c.p ∈ K) (ha : c.a ∈ K.extremePoints ℝ) (hb : c.b ∈ K.extremePoints ℝ)
    (hx : x ∈ K.extremePoints ℝ) (hne : x ≠ c.p) (hu : 0 ≤ c.u x) (hv : 0 ≤ c.v x) :
    x = c.a ∨ x = c.b ∨ c.z x < 0 ∧ 0 < c.u x ∧ 0 < c.v x := by
  by_cases hz : 0 ≤ c.z x
  · have hs : {c.a, c.b, c.p} ⊆ K := by
      rintro y (rfl | rfl | hy)
      · exact ha.1
      · exact hb.1
      · exact (show y = c.p from hy).symm ▸ hp
    have hmem : x ∈ convexHull ℝ {c.a, c.b, c.p} := by
      have sub := subset_convexHull ℝ ({c.a, c.b, c.p} : Region)
      exact c.cap_mem (t := 0) (convex_convexHull _ _) (sub (by simp)) (sub (by simp))
        (sub (by simp)) (by simpa [left] using hu) (by simpa [right] using hv) hz
    have : x ∈ ({c.a, c.b, c.p} : Region) := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset (convexHull_min hs hK.convex) ⟨hmem, hx⟩)
    simp [hne] at this
    exact this.imp_right Or.inl
  · replace hz := lt_of_not_ge hz
    rcases hu.eq_or_lt with e | hu
    · have h := c.lose_b (t := 0) hz (by simp [left, ← e])
      rw [tip_zero] at h
      rcases (mem_extremePoints_iff_forall_segment.mp hb).2 x hx.1 c.p hp h with h | h
      · exact Or.inr (Or.inl h)
      · have H := congrArg c.z h
        simp at H
    rcases hv.eq_or_lt with e | hv
    · have h := c.lose_a (t := 0) hz (by simp [right, ← e])
      rw [tip_zero] at h
      rcases (mem_extremePoints_iff_forall_segment.mp ha).2 x hx.1 c.p hp h with h | h
      · exact Or.inl h
      · have H := congrArg c.z h
        simp at H
    exact Or.inr (Or.inr ⟨hz, hu, hv⟩)

def boxMap : Pt →ₗ[ℝ] Pt := (2 : ℝ) • c.axes

theorem box_inj : Function.Injective c.boxMap := by
  intro x y h
  exact LinearMap.injective_iff_surjective.mpr c.axes_surj
    (smul_right_injective Pt (by norm_num : (2 : ℝ) ≠ 0) h)

theorem cube_corners :
    cube 2 = convexHull ℝ ({![(-1 : ℝ), -1], ![1, 1], ![1, -1], ![-1, 1]} : Region) := by
  let D : Region := univ.pi fun _ => {(-1 : ℝ), 1}
  have e : D = {![(-1 : ℝ), -1], ![1, 1], ![1, -1], ![-1, 1]} := by
    ext x
    simp only [D, mem_univ_pi, Fin.forall_fin_two, mem_insert_iff, mem_singleton_iff,
      funext_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [← e]
  unfold D
  rw [convexHull_pi]
  ext x
  simp only [mem_univ_pi, convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    mem_Icc, cube, mem_ofPred_eq, abs_le]

theorem box_of_four {K : Region} (hk : convexHull ℝ {c.p, -c.p, c.a, c.b} = K)
    (hu : c.u 0 = 1/2) (hv : c.v 0 = 1/2) : CenteredBox K := by
  let A := LinearEquiv.ofInjectiveEndo c.boxMap c.box_inj
  have e (x : Pt) : c.boxMap x = ![2 * c.u x - 1, 2 * c.v x - 1] := by
    simp only [u, v, zero_sub, map_neg] at hu hv
    ext i
    fin_cases i
    · change 2 * c.U x = 2 * c.u x - 1
      rw [u, map_sub]
      linarith
    · change 2 * c.V x = 2 * c.v x - 1
      rw [v, map_sub]
      linarith
  have ee : c.boxMap '' K = cube 2 := by
    rw [← hk, LinearMap.image_convexHull, cube_corners]
    simp only [Set.image_insert_eq, Set.image_singleton, e, u_neg, v_neg, hu, hv, u_a, u_b, v_a,
      v_b, u_p, v_p]
    norm_num
  refine ⟨A.symm, ?_⟩
  change A '' K = cube 2 at ee
  rw [← ee, image_image]
  simp

end Corner
open Corner

/-- Data retained after deleting two opposite extreme points. The z-coordinate
is zero on the upper base and one at the original apex. -/
structure Base (c : Corner) (R : Finset Pt) : Prop where
  symm : ∀ x ∈ R, -x ∈ R
  a : c.a ∈ R
  b : c.b ∈ R
  depth : c.z 0 < 0
  wedge : ∀ x ∈ R, x = c.a ∨ x = c.b ∨ c.z x < 0 ∧ 0 < c.u x ∧ 0 < c.v x

def poly (c : Corner) (R : Finset Pt) (t : ℝ) : Region :=
  convexHull ℝ (insert (c.tip t) (insert (-c.tip t) (R : Region)))

theorem setup (n : ℕ) (K : Region) (hK : CubeLocal.Body K) (hpol : Polygon n K)
    (hbox : ¬ CenteredBox K) :
    ∃ (c : Corner) (R : Finset Pt), Base c R ∧ R.card + 2 ≤ n ∧ poly c R 0 = K := by
  obtain ⟨s, hs, he⟩ := hpol
  let S := K.extremePoints ℝ
  have sub : S ⊆ ↑s := by unfold S; rw [he]; exact extremePoints_convexHull_subset
  have hf := s.finite_toSet.subset sub
  have hk : convexHull ℝ S = K := by
    rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints hK.compact hK.convex
  have hs' : ∀ x ∈ S, -x ∈ S := extreme_neg hK
  obtain ⟨c, hp, hp0, ha, hb, hn⟩ := choose_corner hK hk hf hs'
  let R := (hf.toFinset.erase c.p).erase (-c.p)
  have mem (x : Pt) : x ∈ R ↔ x ∈ others S c.p := by
    simp only [R, Finset.mem_erase, hf.mem_toFinset, others, mem_ofPred_eq]
    tauto
  have symm : ∀ x ∈ R, -x ∈ R := by
    intro x hx
    obtain ⟨hx, hxp, hxn⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨hs' x hx, fun e => hxn (by rw [← e, neg_neg]), fun e => hxp (neg_injective e)⟩
  have wedge : ∀ x ∈ R, x = c.a ∨ x = c.b ∨ c.z x < 0 ∧ 0 < c.u x ∧ 0 < c.v x := by
    intro x hx
    have h := (mem x).mp hx
    exact c.strict_at_vertex hK hp.1 ha.1 hb.1 h.1 h.2.1 (hn x h).1 (hn x h).2
  have eq : insert c.p (insert (-c.p) (R : Region)) = S := by
    ext x
    simp only [mem_insert_iff, Finset.mem_coe, mem, others, mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | h)
      · exact hp
      · exact hs' _ hp
      · exact h.1
    · tauto
  have ar := (mem _).mpr ha
  have br := (mem _).mpr hb
  have depth : c.z 0 < 0 := by
    have hu := (hn _ ((mem _).mp (symm _ ar))).1
    have hv := (hn _ ((mem _).mp (symm _ br))).2
    rw [u_neg, u_a] at hu
    rw [v_neg, v_b] at hv
    by_contra! h
    have four : S = {c.p, -c.p, c.a, c.b} := by
      rw [← eq]
      apply congrArg (insert c.p)
      apply congrArg (insert (-c.p))
      ext x
      simp only [Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hx
        rcases wedge x hx with e | e | ⟨hz, _⟩
        · exact Or.inl e
        · exact Or.inr e
        · have hneg : c.z (-x) ≤ 0 := by
            rcases wedge _ (symm _ hx) with e | e | w
            · rw [e, z_a]
            · rw [e, z_b]
            · exact w.1.le
          rw [z_neg] at hneg
          linarith
      · rintro (rfl | rfl) <;> assumption
    unfold z at h
    exact hbox (c.box_of_four (four ▸ hk) (by linarith) (by linarith))
  refine ⟨c, R, ⟨symm, ar, br, depth, wedge⟩, ?_, by rw [poly, tip_zero, eq, hk]⟩
  have ne : -c.p ≠ c.p := by
    intro e
    exact hp0 (funext fun i => CharZero.neg_eq_self_iff.mp (congrFun e i))
  have h1 := Finset.card_erase_add_one (hf.mem_toFinset.mpr hp)
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne, hf.mem_toFinset.mpr (hs' _ hp)⟩)
  have hc : hf.toFinset.card ≤ s.card := Finset.card_le_card fun x hx => sub (hf.mem_toFinset.mp hx)
  unfold R
  omega

end Fibers.Slide
