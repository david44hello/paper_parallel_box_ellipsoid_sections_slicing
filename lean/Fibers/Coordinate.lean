-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TreeClaim
public import Fibers.CoordinateAux
public import Fibers.CoordinateSum

@[expose] public section
/-! # The coordinate tree example following Theorem 7.2
Sharpness and rigidity in the original coordinates.
-/
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.Coordinate
open Fibers.Sums Fibers.TreeSum

variable {V : Type}

/-- A tree on one vertex has no summands. -/
theorem sumBody_singleton [Fintype V] [Subsingleton V]
    (T : SimpleGraph V) (K : V → V → Set (Vec 2)) :
    sumBody T K = {0} := by
  have h (i j : V) : ¬ T.Adj i j := fun hij => hij.ne (Subsingleton.elim i j)
  have hz (Y : V → V → ℝ) : total T Y = 0 := by
    funext i
    simp [total,h]
  ext x
  constructor
  · rintro ⟨Y,_,rfl⟩
    exact hz Y
  · rintro rfl
    exact ⟨0,fun i j hij => (h i j hij).elim,hz _⟩

variable [DecidableEq V] {N n : ℕ}

/-- The directions retained for future gluings are exactly the coordinate axes. -/
def axes (A : (V → ℝ) ≃ₗ[ℝ] Vec N) : Set (Vec N) :=
  Set.range (fun i : V => A (Pi.single i 1))

section Plane
variable (l : V) (r : Others l) [Subsingleton (Others l)]

/-- When only the neighbor remains, the leaf plane is all of the ambient space. -/
def planeEquiv : Vec 2 ≃ₗ[ℝ] (V → ℝ) :=
  LinearEquiv.ofBijective ((attach l r).comp (LinearMap.inl ℝ (Vec 2) (Others l → ℝ))) (by
    constructor
    · intro x y h
      change attach l r (x,0) = attach l r (y,0) at h
      funext k
      fin_cases k
      · simpa using congrFun h l
      · simpa using congrFun h r.val
    · intro x
      refine ⟨![x l,x r.val],?_⟩
      change attach l r (![x l,x r.val],0) = x
      funext i
      by_cases hi : i = l
      · subst i; simp
      · have he : i = r.val := congrArg Subtype.val (Subsingleton.elim (⟨i,hi⟩ : Others l) r)
        rw [he,attach_other]
        simp)

theorem ready_plane (hp : PlaneClaim) (A : (V → ℝ) ≃ₗ[ℝ] Vec N)
    {S : Set (Vec 2)} (hs : Body S ∧ Fibers.Symmetric S) :
    Ready (axes A) (A '' (attach l r '' (S ×ˢ {0}))) := by
  let e := (planeEquiv l r).trans A
  have he : A '' (attach l r '' (S ×ˢ {0})) = e '' S := by
    ext z
    constructor
    · rintro ⟨_,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,rfl⟩
      change y = 0 at hy
      subst y
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨(x,0),⟨hx,rfl⟩,rfl⟩,rfl⟩
  rw [he]
  obtain rfl := dim_eq e
  exact plane_ready hp (body_image e hs.1) (symm_image e hs.2)

end Plane

section Glue
variable (l : V) (r : Others l) (A : (V → ℝ) ≃ₗ[ℝ] Vec N)
    (B : (Others l → ℝ) ≃ₗ[ℝ] Vec (n+1))

/-- Build the gluing in the charts used by the sharp inequality. -/
def joinMap : Vec 2 × Vec (n+1) →ₗ[ℝ] Vec N :=
  A.toLinearMap.comp ((attach l r).comp
    ((LinearEquiv.refl ℝ (Vec 2)).prodCongr B.symm).toLinearMap)

theorem join_apply (z : Vec 2) (x : Vec (n+1)) :
    joinMap l r A B (z,x) = A (attach l r (z,B.symm x)) := rfl

theorem join_image (S : Set (Vec 2)) (L : Set (Others l → ℝ)) :
    A '' (attach l r '' (S ×ˢ L)) = joinMap l r A B '' (S ×ˢ (B '' L)) := by
  ext z
  constructor
  · rintro ⟨_,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,rfl⟩
    refine ⟨(x,B y),⟨hx,⟨y,hy,rfl⟩⟩,?_⟩
    rw [join_apply,LinearEquiv.symm_apply_apply]
  · rintro ⟨⟨x,_⟩,⟨hx,⟨y,hy,rfl⟩⟩,rfl⟩
    rw [join_apply,LinearEquiv.symm_apply_apply]
    exact ⟨_,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩

theorem join_old (i : Others l) :
    joinMap l r A B (0,B (Pi.single i 1)) = A (Pi.single i.val 1) := by
  rw [join_apply,LinearEquiv.symm_apply_apply,attach_old]

/-- The old coordinate axis of the neighbor coincides with the second
axis of the plane. Every target coordinate comes from one of the inputs. -/
theorem ready_attach (hp : PlaneClaim) (hN : N = 1 + n + 1)
    {S : Set (Vec 2)} {L : Set (Others l → ℝ)}
    (hs : Body S ∧ Fibers.Symmetric S) (ht : Ready (axes B) (B '' L)) :
    Ready (axes A) (A '' (attach l r '' (S ×ˢ L))) := by
  rw [join_image l r A B]
  have hq : Function.Surjective (joinMap l r A B) :=
    A.surjective.comp ((attach_surjective l r).comp
      ((LinearEquiv.refl ℝ (Vec 2)).prodCongr B.symm).surjective)
  have hu : (![0,1] : Vec 2) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 1)
  have hv : B (Pi.single r 1) ≠ 0 := by
    apply (map_ne_zero_iff B B.injective).mpr
    intro h
    have he := congrFun h r
    simp at he
  have he : joinMap l r A B (![0,1],0) = joinMap l r A B (0,B (Pi.single r 1)) := by
    rw [join_old,join_apply,map_zero,attach_second]
  refine ready_glue (m := 1) (n := n) (D := Set.univ) (E := axes B)
    hN _ hq hu hv he (Set.mem_univ _) ⟨r,rfl⟩
    (plane_ready hp hs.1 hs.2) ht ?_
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = l
  · subst i
    left
    refine ⟨![1,0],Set.mem_univ _,?_⟩
    rw [join_apply,map_zero,attach_first]
  · let j : Others l := ⟨i,hi⟩
    exact Or.inr ⟨_,⟨j,rfl⟩,(join_old l r A B j).symm⟩

end Glue

/-- Keep the induced tree on the actual remaining vertices. The coordinate
chart in the induction statement is arbitrary, so the final chart can be
the identity. -/
theorem ready_bounded (hp : PlaneClaim) (b : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {d : ℕ}
      (A : (W → ℝ) ≃ₗ[ℝ] Vec d) (T : SimpleGraph W) (K : W → W → Set (Vec 2)),
      2 ≤ Fintype.card W → Fintype.card W ≤ b → T.IsTree → SwapConsistent T K →
      (∀ i j, T.Adj i j → Body (K i j) ∧ Fibers.Symmetric (K i j)) →
      Ready (axes A) (A '' sumBody T K) := by
  induction b with
  | zero =>
    intro W _ _ d A T K hmin hmax
    omega
  | succ b ih =>
    intro W _ _ d A T K hmin hmax ht hs hk
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hmin
    obtain ⟨l,hdeg⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨j,hlj,ho⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    let r : Others l := ⟨j,hlj.symm.ne⟩
    rw [sumBody_attach l r hs hlj ho]
    rcases subsingleton_or_nontrivial (Others l) with hsmall | hbig
    · rw [sumBody_singleton]
      exact ready_plane l r hp A (hk l j hlj)
    have ht' : (T.induce {l}ᶜ).IsTree :=
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hdeg,ht.isAcyclic.induce _⟩
    have hs' : SwapConsistent (T.induce {l}ᶜ) (onRest l K) :=
      fun i k h => hs i.val k.val (SimpleGraph.induce_adj.mp h)
    have hcard := others_card l
    have htwo : 2 ≤ Fintype.card (Others l) := Fintype.one_lt_card_iff_nontrivial.mpr hbig
    let m := Fintype.card (Others l) - 1
    have hm : Fintype.card (Others l) = m + 1 := by unfold m; omega
    have hd : Fintype.card W = d := by simpa [Vec] using A.finrank_eq
    let B : (Others l → ℝ) ≃ₗ[ℝ] Vec (m+1) :=
      LinearEquiv.ofFinrankEq _ _ (by simpa [Vec] using hm)
    have hold := ih B (T.induce {l}ᶜ) (onRest l K) htwo (by omega) ht' hs'
      (fun i k h => hk i.val k.val (SimpleGraph.induce_adj.mp h))
    exact ready_attach l r A B hp (by omega) (hk l j hlj) hold

/-- The coordinate tree example after Theorem 7.2. The two darts of each
edge specify the same planar body in opposite coordinate orders. The sum
is taken in the original coordinates, with no extra segment summands. -/
theorem sharp (hp : PlaneClaim) {d : ℕ} (hd : 2 ≤ d)
    (T : SimpleGraph (Fin d)) (ht : T.IsTree) (K : Fin d → Fin d → Set (Vec 2))
    (hs : SwapConsistent T K)
    (hk : ∀ i j, T.Adj i j → Body (K i j) ∧ Fibers.Symmetric (K i j)) :
    Body (sumBody T K) ∧ Fibers.Symmetric (sumBody T K) ∧ Sharp (sumBody T K) := by
  have h := ready_bounded hp d (LinearEquiv.refl ℝ (Vec d)) T K
    (by simpa using hd) (by simp) ht hs hk
  have he : (LinearEquiv.refl ℝ (Vec d)) '' sumBody T K = sumBody T K := Set.image_id _
  rw [he] at h
  exact ⟨h.1,h.2.1,h.2.2 _ .start⟩

section OrderedEdges
variable {d : ℕ} (T : SimpleGraph (Fin d)) (K : Fin d → Fin d → Set (Vec 2))

def swapAxes : Vec 2 ≃ₗ[ℝ] Vec 2 where
  toFun x := ![x 1,x 0]
  invFun x := ![x 1,x 0]
  left_inv x := by funext k; fin_cases k <;> rfl
  right_inv x := by funext k; fin_cases k <;> rfl
  map_add' x y := by funext k; fin_cases k <;> rfl
  map_smul' a x := by funext k; fin_cases k <;> rfl

/-- Use only the body in increasing coordinate order on each edge. -/
def bothOrders (i j : Fin d) : Set (Vec 2) :=
  if i < j then K i j else swapAxes '' K j i

theorem bothOrders_swap : SwapConsistent T (bothOrders K) := by
  have up {i j : Fin d} (h : i < j) (a b : ℝ) :
      ![a,b] ∈ bothOrders K i j ↔ ![b,a] ∈ bothOrders K j i := by
    simp only [bothOrders,h,h.not_gt,ite_true,ite_false]
    constructor
    · intro hx
      exact ⟨![a,b],hx,rfl⟩
    · rintro ⟨x,hx,he⟩
      have he' : x = ![a,b] := swapAxes.injective he
      exact he' ▸ hx
  intro i j hij a b
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact (up h a b).mp
  · exact (up h b a).mpr

/-- The coordinate sum with one independent choice for each edge i < j. -/
def edgeSum : Set (Vec d) := sumBody T (bothOrders K)

theorem mem_edgeSum {x : Vec d} : x ∈ edgeSum T K ↔
    ∃ Y : Fin d → Fin d → ℝ,
      (∀ i j, i < j → T.Adj i j → ![Y i j,Y j i] ∈ K i j) ∧
      ∀ i, x i = ∑ j, if T.Adj i j then Y i j else 0 := by
  rw [edgeSum,mem_sumBody]
  constructor
  · rintro ⟨Y,h,hx⟩
    refine ⟨Y,fun i j hlt hij => ?_,hx⟩
    simpa only [bothOrders,hlt,ite_true] using h i j hij
  · rintro ⟨Y,h,hx⟩
    refine ⟨Y,fun i j hij => ?_,hx⟩
    rcases lt_or_gt_of_ne hij.ne with hlt | hgt
    · simpa only [bothOrders,hlt,ite_true] using h i j hlt hij
    · apply bothOrders_swap T K j i hij.symm
      simpa only [bothOrders,hgt,ite_true] using h j i hgt hij.symm

/-- One arbitrary full symmetric planar body per edge suffices.
Values of K on nonedges and in decreasing order are unused. -/
theorem sharp_edges (hp : PlaneClaim) (hd : 2 ≤ d) (ht : T.IsTree)
    (hk : ∀ i j, i < j → T.Adj i j → Body (K i j) ∧ Fibers.Symmetric (K i j)) :
    Body (edgeSum T K) ∧ Fibers.Symmetric (edgeSum T K) ∧ Sharp (edgeSum T K) := by
  apply sharp hp hd T ht (bothOrders K) (bothOrders_swap T K)
  intro i j hij
  rcases lt_or_gt_of_ne hij.ne with h | h
  · simpa only [bothOrders,h,ite_true] using hk i j h hij
  · obtain ⟨hb,hs⟩ := hk j i h hij.symm
    simp only [bothOrders,h.not_gt,ite_false]
    exact ⟨body_image swapAxes hb,symm_image swapAxes hs⟩

end OrderedEdges
end Fibers.Coordinate
