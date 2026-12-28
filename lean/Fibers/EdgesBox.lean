-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesVariation
@[expose] public section

noncomputable section
open NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

open scoped Pointwise

/-- Center plus the image of the closed unit cube. -/
def box (c : E) (a : ι → E) : Set E :=
  (fun z : ι → ℝ => c + ∑ i, z i • a i) '' Icc (fun _ => -1) (fun _ => 1)

theorem mem_box {c y : E} {a : ι → E} :
    y ∈ box c a ↔ ∃ z : ι → ℝ, (∀ i, |z i| ≤ 1) ∧ c + ∑ i, z i • a i = y := by
  unfold box
  simp only [mem_image, mem_Icc, Pi.le_def, abs_le, forall_and]

theorem center_mem (c : E) (a : ι → E) : c ∈ box c a :=
  mem_box.mpr ⟨fun _ => 0, by simp, by simp⟩

theorem tip_mem (c : E) (a : ι → E) (i : ι) : c + a i ∈ box c a := by
  classical
  refine mem_box.mpr ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split <;> norm_num
  · simp [ite_smul]

theorem box_compact (c : E) (a : ι → E) : IsCompact (box c a) :=
  isCompact_Icc.image (by fun_prop)

theorem box_convex (c : E) (a : ι → E) : Convex ℝ (box c a) := by
  have hc : Convex ℝ (Icc (fun _ : ι => (-1:ℝ)) (fun _ => 1)) := convex_Icc _ _
  rw [box, show (fun z : ι → ℝ => c + ∑ i, z i • a i) =
    (fun y => c + y) ∘ Fintype.linearCombination ℝ a by
      funext z; simp [Fintype.linearCombination_apply], Set.image_comp]
  exact (hc.linear_image _).translate c

/-- Full dimension of a limiting box rules out dependent generators. -/
theorem box_span {c : E} {a : ι → E} (hi : (interior (box c a)).Nonempty) :
    ⊤ ≤ Submodule.span ℝ (range a) := by
  let S := Submodule.span ℝ (range a)
  have hsub : (fun y => y - c) '' box c a ⊆ (S : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, _, rfl⟩ := mem_box.mp hy
    dsimp only
    rw [add_sub_cancel_left]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (mem_range_self _))
  have hn := (hi.image (fun y => y - c)).mono
    (((isOpenMap_sub_right c).image_interior_subset _).trans (interior_mono hsub))
  have : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
    simpa [isUnit_iff_ne_zero, Set.compl_def] using (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))
  exact (S.eq_top_of_nonempty_interior' hn).ge

/-- Support in the dual direction v. -/
def support (A : Set E) (v : E →ₗ[ℝ] ℝ) : ℝ := sSup (v '' A)

theorem support_box (c : E) (a : ι → E) (v : E →ₗ[ℝ] ℝ) :
    support (box c a) v = v c + width a v := by
  apply IsGreatest.csSup_eq
  constructor
  · let z (i : ι) : ℝ := if 0 ≤ v (a i) then 1 else -1
    refine ⟨c + ∑ i, z i • a i, mem_box.mpr ⟨z, ?_, rfl⟩, ?_⟩
    · intro i
      dsimp [z]
      split <;> norm_num
    · rw [map_add, map_sum]
      apply congrArg (v c + ·)
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
      dsimp [z]
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (lt_of_not_ge h)]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_box.mp hy
    rw [map_add, map_sum]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul, smul_eq_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hz i))

theorem width_neg (a : ι → E) (v : E →ₗ[ℝ] ℝ) : width a (-v) = width a v := by
  simp [width]

/-- Difference body support, divided by two so the generators are half-edges. -/
def halfWidth (A : Set E) (v : E →ₗ[ℝ] ℝ) := (2:ℝ)⁻¹ * (support A v + support A (-v))

theorem halfWidth_box (c : E) (a : ι → E) : halfWidth (box c a) = width a := by
  funext v
  rw [halfWidth, support_box, support_box, LinearMap.neg_apply, width_neg]
  ring

variable [FiniteDimensional ℝ E]

theorem support_max {A : Set E} (ha : IsCompact A) (hne : A.Nonempty) (v : E →ₗ[ℝ] ℝ) :
    IsGreatest (v '' A) (support A v) := by
  obtain ⟨z, hz, hmax⟩ := ha.exists_isMaxOn hne v.continuous_of_finiteDimensional.continuousOn
  have hg : IsGreatest (v '' A) (v z) := by
    refine ⟨mem_image_of_mem _ hz, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  rwa [support, hg.csSup_eq]

theorem subset_of_support {A B : Set E} (ha : IsCompact A) (hna : A.Nonempty)
    (hb : IsCompact B) (hnb : B.Nonempty) (hcv : Convex ℝ B)
    (he : ∀ v, support A v ≤ support B v) : A ⊆ B := by
  intro y hy
  by_contra hn
  obtain ⟨v, r, hlt, hr⟩ := geometric_hahn_banach_closed_point hcv hb.isClosed hn
  obtain ⟨z, hz, heq⟩ := (support_max hb hnb v.toLinearMap).1
  exact ((support_max ha hna v.toLinearMap).2 (mem_image_of_mem _ hy)).not_gt
    ((he _).trans_lt (heq ▸ (hlt z hz).trans hr))

theorem eq_box_of_support {A : Set E} (ha : IsCompact A) (hne : A.Nonempty) (hc : Convex ℝ A)
    {c : E} {a : ι → E} (he : ∀ v, support A v = v c + width a v) : A = box c a := by
  have h (v) := (he v).trans (support_box c a v).symm
  have hb : (box c a).Nonempty := ⟨c, center_mem _ _⟩
  exact le_antisymm (subset_of_support ha hne (box_compact c a) hb (box_convex c a)
    (fun v => (h v).le)) (subset_of_support (box_compact c a) hb ha hne hc
    (fun v => (h v).ge))

end Fibers.Edges
