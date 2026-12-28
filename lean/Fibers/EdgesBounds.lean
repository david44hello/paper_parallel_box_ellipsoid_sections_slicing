-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesBody
@[expose] public section

noncomputable section
open Metric NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : Set (X × E)} {S : Set X}

/-- For each point over x there is a nearby point over y. Extend the base
segment past y by δ and interpolate with any point of the resulting fiber. -/
theorem fiber_interpolate (hk : Convex ℝ K) (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (hs : cthickening δ S ⊆ base K)
    {x y : X} (hy : y ∈ S) {p : E} (hp : p ∈ fiber K x) :
    ∃ q ∈ fiber K y, dist p q ≤ diam (Prod.snd '' K) / δ * dist x y := by
  by_cases he : x = y
  · subst x
    exact ⟨p, hp, by simp⟩
  let d := ‖y - x‖
  have hd : 0 < d := norm_sub_pos_iff.mpr (Ne.symm he)
  let z := y + (δ / d) • (y - x)
  have hz : z ∈ base K := by
    apply hs
    apply mem_cthickening_of_dist_le z y δ S hy
    rw [dist_eq_norm_sub, show z - y = (δ / d) • (y - x) by unfold z; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < δ / d)]
    exact (div_mul_cancel₀ _ hd.ne').le
  obtain ⟨w, hw⟩ := fiber_nonempty hz
  let a := δ / (δ + d)
  let b := d / (δ + d)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; field_simp
  have eq : b * (δ / d) = a := by unfold a b; field_simp
  have hyz : a • x + b • z = y := by
    dsimp [z]
    rw [smul_add, smul_smul, eq, smul_sub]
    calc
      _ = (a+b) • y := by rw [add_smul]; abel
      _ = y := by rw [hab, one_smul]
  have hq : (a • x + b • z, a • p + b • w) ∈ K :=
    hk (show (x,p) ∈ K from hp) (show (z,w) ∈ K from hw) ha.le hb.le hab
  rw [hyz] at hq
  refine ⟨_, hq, ?_⟩
  have hdist : dist p w ≤ diam (Prod.snd '' K) :=
    dist_le_diam_of_mem (hK.image continuous_snd).isBounded ⟨(x,p), hp, rfl⟩ ⟨(z,w), hw, rfl⟩
  have hdiff : p - (a • p + b • w) = b • (p - w) := by
    rw [smul_sub, show a = 1-b from eq_sub_of_add_eq hab, sub_smul, one_smul]
    abel
  have hb' : b ≤ d / δ := div_le_div_of_nonneg_left hd.le hδ (le_add_of_nonneg_right hd.le)
  calc
    dist p (a • p + b • w) = b * dist p w := by
      rw [dist_eq_norm_sub, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hb, dist_eq_norm_sub]
    _ ≤ d / δ * diam (Prod.snd '' K) :=
      mul_le_mul hb' hdist dist_nonneg (by positivity)
    _ = _ := by rw [dist_comm, dist_eq_norm_sub]; unfold d; ring

variable [FiniteDimensional ℝ E]

/-- A single Lipschitz constant on each compact subset controls both the Hausdorff
distance and the support functions in all unit directions. -/
theorem uniform_bounds (hk : Convex ℝ K) (hK : IsCompact K)
    (hs : IsCompact S) (hsub : S ⊆ base K) :
    ∃ C : ℝ≥0, (∀ x ∈ S, ∀ y ∈ S, hausdorffDist (fiber K x) (fiber K y) ≤ C * dist x y) ∧
      ∀ v : E, ‖v‖ ≤ 1 →
        LipschitzOnWith C (fun x => support (fiber K x) (innerSL ℝ v).toLinearMap) S := by
  obtain ⟨δ, hδ, hu⟩ := hs.exists_cthickening_subset_open isOpen_interior hsub
  let C := (diam (Prod.snd '' K) / δ).toNNReal
  have hC : (C : ℝ) = diam (Prod.snd '' K) / δ :=
    Real.coe_toNNReal _ (div_nonneg diam_nonneg hδ.le)
  have near (x y : X) (hy : y ∈ S) (p : E) (hp : p ∈ fiber K x) :
      ∃ q ∈ fiber K y, dist p q ≤ C * dist x y := by
    rw [hC]
    exact fiber_interpolate hk hK hδ hu hy hp
  refine ⟨C, ?_, ?_⟩
  · intro x hx y hy
    apply hausdorffDist_le_of_mem_dist (by positivity) (near x y hy)
    rw [dist_comm x y]
    exact near y x hx
  intro v hv
  let l := (innerSL ℝ v).toLinearMap
  have bound (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      support (fiber K x) l - support (fiber K y) l ≤ C * dist x y := by
    obtain ⟨p, hp, he⟩ := (support_max (fiber_compact hK x) (fiber_nonempty (hsub hx)) l).1
    obtain ⟨q, hq, hd⟩ := near x y hy p hp
    have hq' := (support_max (fiber_compact hK y) (fiber_nonempty (hsub hy)) l).2
      (mem_image_of_mem l hq)
    calc
      _ ≤ l p - l q := sub_le_sub he.ge hq'
      _ = ⟪v, p-q⟫ := by rw [← map_sub]; rfl
      _ ≤ ‖v‖ * ‖p-q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ dist p q := by rw [dist_eq_norm_sub]; exact mul_le_of_le_one_left (norm_nonneg _) hv
      _ ≤ _ := hd
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound x hx y hy, (dist_comm y x) ▸ bound y hy x hx⟩

end Fibers.Edges
