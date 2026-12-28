-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesCore
public import Fibers.Profile
@[expose] public section

noncomputable section
open Set Module
namespace Fibers.Edges

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev vecMap (n : ℕ) : Euclid n ≃L[ℝ] Vec n := EuclideanSpace.equiv (Fin n) ℝ

variable {k n : ℕ}

/-- The change of norm on both factors is a linear homeomorphism. -/
def pull (K : Set (Vec k × Vec n)) : Set (Euclid k × Euclid n) :=
  (vecMap k).prodCongr (vecMap n) ⁻¹' K

theorem pull_body {K : Set (Vec k × Vec n)} (h : Body K) : Body (pull K) := by
  let T := (vecMap k).prodCongr (vecMap n)
  refine ⟨T.toHomeomorph.isCompact_preimage.mpr h.1, h.2.1.linear_preimage T.toLinearMap, ?_⟩
  change (interior (T.toHomeomorph ⁻¹' K)).Nonempty
  rw [← T.toHomeomorph.preimage_interior]
  exact h.2.2.preimage T.toHomeomorph.surjective

theorem base_pull (K : Set (Vec k × Vec n)) :
    base (pull K) = vecMap k ⁻¹' interior (Prod.fst '' K) := by
  have hp : Prod.fst '' pull K = vecMap k ⁻¹' (Prod.fst '' K) := by
    ext x
    constructor
    · rintro ⟨⟨x,y⟩, h, rfl⟩
      exact ⟨(vecMap k x, vecMap n y), h, rfl⟩
    · rintro ⟨⟨u,v⟩, h, he⟩
      change u = vecMap k x at he
      subst u
      refine ⟨(x, (vecMap n).symm v), ?_, rfl⟩
      change (vecMap k x, vecMap n ((vecMap n).symm v)) ∈ K
      rwa [ContinuousLinearEquiv.apply_symm_apply]
  rw [base, hp]
  exact ((vecMap k).toHomeomorph.preimage_interior _).symm

/-- Translate a cube image into half-edge coordinates by expanding the input
in its ordinary coordinate basis. -/
theorem translated_box {D : Set (Vec n)} {z : Vec n} (h : TranslateOf (cube n) D z) :
    ∃ (c : Euclid n) (a : Fin n → Euclid n), vecMap n ⁻¹' D = box c a := by
  obtain ⟨A, rfl⟩ := h
  let L := A.trans (vecMap n).symm.toLinearEquiv
  let a (i : Fin n) := L (Pi.basisFun ℝ (Fin n) i)
  have hl (s : Vec n) : L s = ∑ i, s i • a i := by
    have ht := congrArg L ((Pi.basisFun ℝ (Fin n)).sum_repr s)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, a] using ht.symm
  refine ⟨(vecMap n).symm z, a, ?_⟩
  ext y
  rw [mem_preimage, mem_image, mem_box]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← hl]
  change z + A s = vecMap n y ↔
    (vecMap n).symm z + (vecMap n).symm (A s) = y
  rw [← map_add, ContinuousLinearEquiv.symm_apply_eq]

theorem pull_dense {K : Set (Vec k × Vec n)}
    (hd : interior (Prod.fst '' K) ⊆ closure
      {x ∈ interior (Prod.fst '' K) | ∃ c, TranslateOf (cube n) {y | (x,y) ∈ K} c}) :
    DenseBoxes (Fin n) (pull K) := by
  let e := (vecMap k).toHomeomorph
  unfold DenseBoxes
  rw [base_pull]
  refine (preimage_mono (f := e) hd).trans ?_
  rw [e.preimage_closure]
  apply closure_mono
  rintro x ⟨hx, c, hc⟩
  exact ⟨hx, translated_box hc⟩

theorem push_concave {K : Set (Vec k × Vec n)} {g : Euclid k → ℝ}
    (hg : ConcaveOn ℝ (base (pull K)) g) :
    ConcaveOn ℝ (interior (Prod.fst '' K)) (fun x => g ((vecMap k).symm x)) := by
  have h := hg.comp_affineMap (vecMap k).symm.toLinearMap.toAffineMap
  have he : (vecMap k).symm ⁻¹' base (pull K) = interior (Prod.fst '' K) := by
    rw [base_pull]
    ext x
    rw [mem_preimage, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  change ConcaveOn ℝ ((vecMap k).symm ⁻¹' base (pull K)) (fun x => g ((vecMap k).symm x)) at h
  rwa [he] at h

theorem push_fiber (K : Set (Vec k × Vec n)) (x : Vec k) :
    {y | (x,y) ∈ K} = vecMap n '' fiber (pull K) ((vecMap k).symm x) := by
  have h : fiber (pull K) ((vecMap k).symm x) = vecMap n ⁻¹' {y | (x,y) ∈ K} := by
    ext y
    change (vecMap k ((vecMap k).symm x), vecMap n y) ∈ K ↔ (x, vecMap n y) ∈ K
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [h, image_preimage_eq _ (vecMap n).surjective]

/-- Section 4 in the coordinate conventions of Fibers.Definitions. -/
theorem edgeClaim : Fibers.EdgeClaim := by
  intro k n _ _ K hK
  dsimp only
  intro hd
  obtain ⟨hc, hv, hi⟩ := pull_body hK
  obtain ⟨b, c, f, hbox, hpos, hplus, hminus⟩ :=
    common_edges hv hc hi (pull_dense hd) finrank_euclideanSpace.symm
  let A : Vec n ≃ₗ[ℝ] Vec n := b.equivFun.symm.trans (vecMap n).toLinearEquiv
  refine ⟨A, fun x i => f i ((vecMap k).symm x), fun x i => c i ((vecMap k).symm x),
    fun i => ⟨push_concave (hplus i), push_concave (hminus i)⟩, ?_⟩
  intro x hx
  have hx' : (vecMap k).symm x ∈ base (pull K) := by
    rw [base_pull, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  refine ⟨fun i => hpos i _ hx', ?_⟩
  rw [push_fiber, hbox _ hx']
  let F (s : Vec n) : Vec n :=
    fun i => c i ((vecMap k).symm x) + s i * f i ((vecMap k).symm x)
  have he : {y | ∃ s : Vec n, (∀ i, |s i| ≤ 1) ∧ ∑ i, F s i • b i = y} =
      (fun s => b.equivFun.symm (F s)) '' cube n := by
    ext y
    simp only [mem_ofPred_eq, mem_image, cube, Basis.equivFun_symm_apply]
  change vecMap n '' {y | ∃ s : Vec n, (∀ i, |s i| ≤ 1) ∧ ∑ i, F s i • b i = y} =
    (fun s => A (F s)) '' cube n
  rw [he, Set.image_image]
  rfl

end Fibers.Edges
