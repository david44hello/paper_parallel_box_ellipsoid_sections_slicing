-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TreeClaim

@[expose] public section
/-! # Minkowski sums in coordinate edge planes
Exact decomposition at a leaf.
-/
noncomputable section
open Set
open scoped Classical
namespace Fibers.Coordinate
open Fibers.TreeSum

variable {V : Type}

/-- An edge contributes one real number at each of its two endpoints. The
two orientations read the very same pair of numbers in opposite orders. -/
def feasible (T : SimpleGraph V) (K : V → V → Set (Vec 2)) : Set (V → V → ℝ) :=
  {Y | ∀ i j, T.Adj i j → ![Y i j, Y j i] ∈ K i j}

/-- The contribution at a vertex is the sum over its incident edges. -/
def total [Fintype V] (T : SimpleGraph V) (Y : V → V → ℝ) (i : V) : ℝ :=
  ∑ j, if T.Adj i j then Y i j else 0

/-- The coordinate Minkowski sum. For every unoriented edge, choose a point
of its planar body and add its two coordinates at the two endpoints. -/
def sumBody [Fintype V] (T : SimpleGraph V) (K : V → V → Set (Vec 2)) : Set (V → ℝ) :=
  total T '' feasible T K

/-- Reversing an edge just exchanges the two coordinates of its body.
There is no hypothesis on the sets assigned to nonedges. -/
def SwapConsistent (T : SimpleGraph V) (K : V → V → Set (Vec 2)) : Prop :=
  ∀ i j, T.Adj i j → ∀ a b : ℝ, ![a,b] ∈ K i j → ![b,a] ∈ K j i

theorem mem_sumBody [Fintype V] {T : SimpleGraph V} {K : V → V → Set (Vec 2)}
    {x : V → ℝ} : x ∈ sumBody T K ↔
    ∃ Y : V → V → ℝ, (∀ i j, T.Adj i j → ![Y i j,Y j i] ∈ K i j) ∧
      ∀ i, x i = ∑ j, if T.Adj i j then Y i j else 0 := by
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y,hY,fun _ => rfl⟩
  · rintro ⟨Y,hY,hx⟩
    exact ⟨Y,hY,(funext hx).symm⟩

section Leaf
variable [DecidableEq V] (l : V) (r : Others l)

/-- Insert the leaf coordinate and add the second planar coordinate at its
old endpoint. The two input axes at that endpoint are identified. -/
def attach : Vec 2 × (Others l → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun p i := if hi : i = l then p.1 0
    else p.2 ⟨i,hi⟩ + if i = r.val then p.1 1 else 0
  map_add' p q := by
    funext i
    by_cases hi : i = l
    · simp [hi]
    by_cases hr : i = r.val <;>
      simp [hi,hr,show r.val ≠ l from r.property,add_add_add_comm]
  map_smul' a p := by
    funext i
    by_cases hi : i = l
    · simp [hi]
    by_cases hr : i = r.val <;>
      simp [hi,hr,show r.val ≠ l from r.property,mul_add]

@[simp] theorem attach_self (z : Vec 2) (x : Others l → ℝ) :
    attach l r (z,x) l = z 0 := by simp [attach]

@[simp] theorem attach_other (z : Vec 2) (x : Others l → ℝ) (i : Others l) :
    attach l r (z,x) i.val = x i + if i.val = r.val then z 1 else 0 := by
  simp [attach,show i.val ≠ l from i.property]

theorem attach_surjective : Function.Surjective (attach l r) := by
  intro x
  refine ⟨(![x l,0],fun i => x i.val),?_⟩
  funext i
  by_cases hi : i = l
  · subst i; simp
  · simpa using attach_other l r ![x l,0] (fun j => x j.val) ⟨i,hi⟩

theorem attach_first :
    attach l r (![1,0],0) = Pi.single l 1 := by
  funext i
  by_cases hi : i = l
  · subst i; simp
  · simpa [Pi.single_eq_of_ne hi] using attach_other l r ![1,0] 0 ⟨i,hi⟩

theorem attach_second :
    attach l r (![0,1],0) = Pi.single r.val 1 := by
  funext i
  by_cases hi : i = l
  · subst i; simp [Pi.single_eq_of_ne (Ne.symm (show r.val ≠ l from r.property))]
  · rw [attach_other l r _ _ (⟨i,hi⟩ : Others l)]
    by_cases hr : i = r.val
    · simp [hr]
    · simp [hr]

theorem attach_old (j : Others l) :
    attach l r (0,Pi.single j 1) = Pi.single j.val 1 := by
  funext i
  by_cases hi : i = l
  · subst i; simp [Pi.single_eq_of_ne (Ne.symm (show j.val ≠ l from j.property))]
  · rw [attach_other l r _ _ (⟨i,hi⟩ : Others l)]
    by_cases hj : i = j.val
    · subst i; simp
    · have hne : (⟨i,hi⟩ : Others l) ≠ j := fun h => hj (congrArg Subtype.val h)
      simp [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hne]

/-- Restriction to the pairs in the induced graph. -/
def onRest {α : Type} (Y : V → V → α) (i j : Others l) := Y i.val j.val

variable {T : SimpleGraph V} {K : V → V → Set (Vec 2)}

theorem feasible_iff (hs : SwapConsistent T K) (hlr : T.Adj l r.val)
    (ho : ∀ i, T.Adj l i → i = r.val) (Y : V → V → ℝ) :
    Y ∈ feasible T K ↔ ![Y l r.val,Y r.val l] ∈ K l r.val ∧
      onRest l Y ∈ feasible (T.induce {l}ᶜ) (onRest l K) := by
  constructor
  · intro h
    exact ⟨h _ _ hlr,fun i j hij => h i.val j.val (SimpleGraph.induce_adj.mp hij)⟩
  · rintro ⟨h,h'⟩ i j hij
    by_cases hi : i = l
    · subst i
      rw [ho j hij]
      exact h
    by_cases hj : j = l
    · subst j
      rw [ho i hij.symm]
      exact hs l _ hlr _ _ h
    exact h' ⟨i,hi⟩ ⟨j,hj⟩ (SimpleGraph.induce_adj.mpr hij)

variable [Fintype V]

theorem total_attach (hlr : T.Adj l r.val) (ho : ∀ i, T.Adj l i → i = r.val)
    (Y : V → V → ℝ) :
    total T Y = attach l r (![Y l r.val,Y r.val l],total (T.induce {l}ᶜ) (onRest l Y)) := by
  funext i
  by_cases hi : i = l
  · subst i
    rw [attach_self,total,Finset.sum_eq_single_of_mem r.val (Finset.mem_univ _)]
    · simp [hlr]
    · intro j _ hj
      exact ite_eq_right (fun h => hj (ho j h))
  · let k : Others l := ⟨i,hi⟩
    change total T Y k.val = attach l r _ k.val
    rw [attach_other,total,Fintype.sum_eq_add_sum_compl l,add_comm]
    congr 1
    · exact Finset.sum_subtype _ (by intro j; simp) (fun j => if T.Adj k.val j then Y k.val j else 0)
    · have he : T.Adj k.val l ↔ k.val = r.val :=
        ⟨fun h => ho k.val h.symm,fun h => h.symm ▸ hlr.symm⟩
      by_cases h : k.val = r.val
      · simp [h,hlr.symm]
      · simp [he,h]

/-- Leaf deletion splits the actual set of coordinate sums into a linear
image of a product. In particular, choices on the two sides are independent. -/
theorem sumBody_attach (hs : SwapConsistent T K) (hlr : T.Adj l r.val)
    (ho : ∀ i, T.Adj l i → i = r.val) :
    sumBody T K = attach l r '' (K l r.val ×ˢ sumBody (T.induce {l}ᶜ) (onRest l K)) := by
  ext x
  constructor
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨hp,hq⟩ := (feasible_iff l r hs hlr ho Y).mp hY
    exact ⟨_,⟨hp,⟨_,hq,rfl⟩⟩,(total_attach l r hlr ho Y).symm⟩
  · rintro ⟨⟨z,_⟩,⟨hz,⟨Z,hZ,rfl⟩⟩,rfl⟩
    let Y : V → V → ℝ := fun i j =>
      if hi : i = l then z 0 else if hj : j = l then z 1 else Z ⟨i,hi⟩ ⟨j,hj⟩
    have hp : ![Y l r.val,Y r.val l] = z := by
      funext k
      fin_cases k <;> simp [Y,show r.val ≠ l from r.property]
    have hq : onRest l Y = Z := by
      funext i j
      simp [onRest,Y,show i.val ≠ l from i.property,show j.val ≠ l from j.property]
    refine ⟨Y,(feasible_iff l r hs hlr ho Y).mpr ?_,?_⟩
    · rw [hp,hq]
      exact ⟨hz,hZ⟩
    · rw [total_attach l r hlr ho,hp,hq]

end Leaf
end Fibers.Coordinate
