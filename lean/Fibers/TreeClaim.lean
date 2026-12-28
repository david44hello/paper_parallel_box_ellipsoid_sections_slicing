-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TreeSumModel

@[expose] public section
/-! # Planar tree quotients
Transfer from the model to every surjective quotient.
-/
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.TreeSum
open Fibers.Sums

/-- Surjections with the same kernel give linearly equivalent quotient images.
This also determines the dimension of the target of an arbitrary presentation. -/
theorem equivalent_quotients {E : Type} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
    (P : E →ₗ[ℝ] Vec m) (Q : E →ₗ[ℝ] Vec n)
    (hp : Function.Surjective P) (hq : Function.Surjective Q)
    (he : LinearMap.ker P = LinearMap.ker Q) :
    ∃ A : Vec m ≃ₗ[ℝ] Vec n, (∀ x, A (P x) = Q x) ∧ ∀ X, Q '' X = A '' (P '' X) := by
  let A := (P.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (Q.quotKerEquivOfSurjective hq))
  have hA (x : E) : A (P x) = Q x := by
    unfold A
    rw [LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, LinearEquiv.trans_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨A,hA,fun X => ?_⟩
  rw [Set.image_image]
  exact congrArg (fun f : E → Vec n => f '' X) (funext hA).symm

/-- The conclusion for an arbitrary finite vertex type, with the extra embedding
and symmetry facts that are useful if this quotient is glued again. -/
theorem quotient_tree
    {V : Type} [Fintype V] [DecidableEq V] {N : ℕ}
    (T : SimpleGraph V) (ht : T.IsTree) {d : V → ℕ}
    (K : ∀ i, Set (Space d i)) (a : Dirs d)
    (Q : Family d →ₗ[ℝ] Vec N)
    (hK : ∀ i, Ready (incident T a i) (K i)) (ha : ∀ i j, T.Adj i j → a i j ≠ 0)
    (hq : Function.Surjective Q) (hker : LinearMap.ker Q = relations T a) :
    N = (∑ i, d i) + 1 ∧ Body (Q '' Set.univ.pi K) ∧ Sharp (Q '' Set.univ.pi K) ∧
      Fibers.Symmetric (Q '' Set.univ.pi K) ∧
      ∀ i x, x ≠ 0 → Q (Pi.single i x) ≠ 0 := by
  obtain ⟨P,hP⟩ := model_bounded (Fintype.card V) T a le_rfl ht ha
  obtain ⟨A,hA,himg⟩ := equivalent_quotients P Q hP.onto hq (hP.kernel.trans hker.symm)
  obtain ⟨hb,hs⟩ := hP.bodies K hK
  have hsym := image_symm P (K := K) (fun i => (hK i).2.1)
  rw [himg]
  refine ⟨(dim_eq A).symm, body_image A hb, (sharp_image_iff A hb hsym).mpr hs,
    symm_image A hsym, ?_⟩
  intro i x hx
  rw [← hA]
  exact (map_ne_zero_iff A A.injective).mpr (hP.embeds i x hx)

/-- All finite segment additions preserve a planar symmetric convex body. -/
theorem plane_ready (h : PlaneClaim) {K D : Set (Vec 2)}
    (hk : Body K) (hs : Fibers.Symmetric K) : Ready D K := by
  obtain ⟨_,_,hp⟩ := h
  refine ⟨hk,hs,fun L hL => ?_⟩
  have hbody : Body L ∧ Fibers.Symmetric L := by
    induction hL with
    | start => exact ⟨hk,hs⟩
    | next _ _ ht ih => exact ⟨segmentAdd_body ih.1 _ ht,segmentAdd_symm ih.2 _ _⟩
  exact (hp L hbody.1 hbody.2).1

end Fibers.TreeSum

namespace Fibers

/-- The planar case of the tree theorem, with no restrictions on the
relative directions of the edges at a vertex. -/
theorem treeClaim_of_planeClaim (hplane : PlaneClaim) : TreeClaim := by
  intro k N T ht K a Q hK ha hq hker
  have h := TreeSum.quotient_tree (d := fun _ => 1) T ht K a Q
    (fun i => TreeSum.plane_ready hplane (hK i).1 (hK i).2) ha hq hker
  have he : {z | ∀ i, z i ∈ K i} = Set.univ.pi K :=
    Set.ext fun _ => Set.mem_univ_pi.symm
  dsimp only
  rw [he]
  exact ⟨by simpa using h.1, h.2.1, h.2.2.1⟩

end Fibers
