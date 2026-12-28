-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlideBase
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! # The interval of admissible slides

A fixed vertex strictly below the base imposes the interval
`u / z ≤ t ≤ -v / z`. Intersecting these intervals gives a neighborhood
of zero. When equality holds, one neighbor belongs to the segment from
that vertex to the new apex and can be omitted from the generating set.
-/

variable {c : Corner} {R : Finset Pt} {n : ℕ} {t : ℝ}

/-- The two edge inequalities at the moved apex. -/
def Allowed (c : Corner) (R : Finset Pt) (t : ℝ) : Prop :=
  ∀ x ∈ R, 0 ≤ c.left t x ∧ 0 ≤ c.right t x

theorem Base.zero (B : Base c R) : Allowed c R 0 := by
  intro x hx
  simp only [Corner.left, Corner.right, zero_mul, sub_zero, add_zero]
  rcases B.wedge x hx with rfl | rfl | h
  · simp
  · simp
  · exact ⟨h.2.1.le, h.2.2.le⟩

theorem Base.below (B : Base c R) (x : Pt) (hx : x ∈ R) : c.z x ≤ 0 := by
  rcases B.wedge x hx with rfl | rfl | h
  · simp
  · simp
  · exact h.1.le

theorem Base.strict (B : Base c R) (x : Pt) (hx : x ∈ R) (hz : c.z x < 0) :
    0 < c.u x ∧ 0 < c.v x := by
  rcases B.wedge x hx with rfl | rfl | h
  · simp at hz
  · simp at hz
  · exact h.2

theorem fewer (hn : R.card + 2 ≤ n) {x y : Pt} (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (h : y ∈ segment ℝ x (c.tip t)) :
    ∃ m < n, Polygon m (poly c R t) := by
  let T := insert (c.tip t) (insert (-c.tip t) (R.erase y))
  have ht : (T : Region) = insert (c.tip t) (insert (-c.tip t) (↑(R.erase y) : Region)) := by
    simp [T]
  refine ⟨T.card, ?_, T, le_rfl, ?_⟩
  · have h1 := Finset.card_insert_le (-c.tip t) (R.erase y)
    have h2 := Finset.card_insert_le (c.tip t) (insert (-c.tip t) (R.erase y))
    have h3 := Finset.card_erase_add_one hy
    unfold T
    omega
  · rw [poly, ht]
    apply Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      have sub := subset_convexHull ℝ (insert (c.tip t) (insert (-c.tip t) (↑(R.erase y) : Region)))
      intro q hq
      simp only [mem_insert_iff, Finset.mem_coe] at hq
      rcases hq with rfl | rfl | hq
      · exact sub (by simp)
      · exact sub (by simp)
      · by_cases e : q = y
        · subst q
          exact (convex_convexHull ℝ _).segment_subset
            (sub (by simp [hne, hx])) (sub (by simp)) h
        · exact sub (by simp [e, hq])
    · apply convexHull_mono
      exact insert_subset_insert (insert_subset_insert (Finset.erase_subset y R))

/-- The parameter interval is bounded on both sides by the constraints
from the vertex opposite a. At each endpoint some constraint is tight. -/
theorem Base.bounds (B : Base c R) (hn : R.card + 2 ≤ n) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ (∀ t ∈ Icc l r, Allowed c R t) ∧
      (∃ m < n, Polygon m (poly c R l)) ∧ (∃ m < n, Polygon m (poly c R r)) := by
  let T := R.filter fun x => c.z x < 0
  have mem (x : Pt) : x ∈ T ↔ x ∈ R ∧ c.z x < 0 := Finset.mem_filter
  have ht : T.Nonempty := ⟨-c.a, (mem _).mpr ⟨B.symm _ B.a,
    by rw [c.z_neg, c.z_a]; linarith [B.depth]⟩⟩
  let lo (x : Pt) := c.u x / c.z x
  let hi (x : Pt) := -c.v x / c.z x
  obtain ⟨x, hx, hm⟩ := T.exists_max_image lo ht
  obtain ⟨y, hy, hM⟩ := T.exists_min_image hi ht
  obtain ⟨hxR, zx⟩ := (mem _).mp hx
  obtain ⟨hyR, zy⟩ := (mem _).mp hy
  refine ⟨lo x, hi y, div_neg_of_pos_of_neg (B.strict x hxR zx).1 zx,
    div_pos_of_neg_of_neg (neg_neg_of_pos (B.strict y hyR zy).2) zy, ?_, ?_, ?_⟩
  · intro t h q hq
    by_cases zq : c.z q < 0
    · have hqT := (mem q).mpr ⟨hq, zq⟩
      have u := (div_le_iff_of_neg zq).mp ((hm q hqT).trans h.1)
      have v := (le_div_iff_of_neg zq).mp (h.2.trans (hM q hqT))
      exact ⟨sub_nonneg.mpr u, by unfold Corner.right; linarith⟩
    · have h0 := B.zero q hq
      have ez := le_antisymm (B.below q hq) (le_of_not_gt zq)
      simpa [Corner.left, Corner.right, ez] using h0
  · exact fewer hn hxR B.b (by rintro rfl; simp at zx)
      (c.lose_b zx (by unfold Corner.left lo; rw [div_mul_cancel₀ _ zx.ne, sub_self]))
  · exact fewer hn hyR B.a (by rintro rfl; simp at zy)
      (c.lose_a zy (by unfold Corner.right hi; rw [div_mul_cancel₀ _ zy.ne, add_neg_cancel]))

theorem moving_poly (c : Corner) (R : Finset Pt) : Moving (poly c R) := by
  let I := Option (Option ↥R)
  let v : I → ℝ → Pt
    | none => c.tip
    | some none => fun s => -c.tip s
    | some (some x) => fun _ => x.1
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => v (e i), ?_, ?_⟩
  · intro i
    have cont : Continuous c.tip := by unfold Corner.tip; fun_prop
    change Continuous (v (e i))
    rcases e i with _ | (_ | x)
    · exact cont
    · exact cont.neg
    · exact continuous_const
  · intro u
    change poly c R u = convexHull ℝ (range ((fun j => v j u) ∘ e))
    rw [e.surjective.range_comp, poly]
    congr 1
    ext x
    simp only [mem_insert_iff, Finset.mem_coe, mem_range]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · exact ⟨some (some ⟨x, h⟩), rfl⟩
    · rintro ⟨(_ | (_ | y)), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr y.2)

theorem compact_poly (c : Corner) (R : Finset Pt) (t : ℝ) : IsCompact (poly c R t) :=
  ((R.finite_toSet.insert _).insert _).isCompact_convexHull ℝ

theorem Base.symm_poly (B : Base c R) (t : ℝ) : ∀ x ∈ poly c R t, -x ∈ poly c R t := by
  let A : Pt ≃ₗ[ℝ] Pt := LinearEquiv.neg ℝ
  let S := insert (c.tip t) (insert (-c.tip t) (R : Region))
  have hs : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, mem_insert_iff, Finset.mem_coe] at *
    rcases hx with rfl | rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg _)
    · exact Or.inr (Or.inr (B.symm _ h))
  have h : A '' poly c R t = poly c R t := by
    change A.toLinearMap '' convexHull ℝ S = convexHull ℝ S
    rw [LinearMap.image_convexHull]
    exact congrArg (convexHull ℝ) (neg_image_eq hs)
  exact fun x hx => h.subset ⟨x, hx, rfl⟩

end Fibers.Slide
