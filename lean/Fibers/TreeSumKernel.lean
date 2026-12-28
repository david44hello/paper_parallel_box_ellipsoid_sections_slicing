-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurGlue

@[expose] public section
/-! # The kernel after adding a leaf
Each vertex has its own positive dimension.
-/
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.TreeSum
open Fibers.Sums

abbrev Space {V : Type} (d : V → ℕ) (i : V) := Vec (d i+1)
abbrev Family {V : Type} (d : V → ℕ) := ∀ i, Space d i
abbrev Dirs {V : Type} (d : V → ℕ) := ∀ i, V → Space d i
abbrev Others {V : Type} (l : V) := ↥({l}ᶜ : Set V)

abbrev cut {V : Type} (l : V) (d : V → ℕ) (j : Others l) := d j.val

section Split
variable {V : Type} [DecidableEq V] {d : V → ℕ} {n : ℕ}

def edge (a : Dirs d) (i j : V) : Family d :=
  Pi.single i (a i j) - Pi.single j (a j i)

def relations (T : SimpleGraph V) (a : Dirs d) : Submodule ℝ (Family d) :=
  Submodule.span ℝ {x | ∃ i j, T.Adj i j ∧ x = edge a i j}

def smaller (l : V) (a : Dirs d) : Dirs (cut l d) :=
  fun i j => a i.val j.val

def tailAt (l : V) : Family d →ₗ[ℝ] Family (cut l d) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fill (l : V) (x : Space d l) (y : Family (cut l d)) (i : V) : Space d i :=
  if h : i = l then h.symm ▸ x else y ⟨i,h⟩

@[simp] theorem fill_self (l : V) (x : Space d l) (y : Family (cut l d)) : fill (d := d) l x y l = x := by
  simp [fill]

@[simp] theorem tail_fill (l : V) (x : Space d l) (y : Family (cut l d)) :
    tailAt (d := d) l (fill (d := d) l x y) = y := by
  funext i
  change fill (d := d) l x y i.val = _
  simp [fill, show i.val ≠ l from i.property]

def pad (l : V) : Family (cut l d) →ₗ[ℝ] Family d where
  toFun := fill (d := d) l 0
  map_add' x y := by
    funext i
    by_cases h : i = l
    · subst i; simp
    · simp [fill,h]
  map_smul' c x := by
    funext i
    by_cases h : i = l
    · subst i; simp
    · simp [fill,h]

theorem pad_tail (l : V) (x : Family d) (hx : x l = 0) : pad (d := d) l (tailAt (d := d) l x) = x := by
  funext i
  change fill (d := d) l 0 (tailAt (d := d) l x) i = x i
  by_cases h : i = l
  · subst i; simp [hx]
  · simp [fill,h,tailAt]

theorem pad_single (l : V) (i : Others l) (v : Space d i.val) :
    pad (d := d) l (Pi.single i v) = Pi.single i.val v := by
  funext j
  change fill (d := d) l 0 (Pi.single i v) j = _
  by_cases hj : j = l
  · subst j
    simp [Pi.single_eq_of_ne (Ne.symm (show i.val ≠ l from i.property))]
  by_cases hi : j = i.val
  · subst j; simp [fill,hj]
  · have hne : (⟨j,hj⟩ : Others l) ≠ i := fun h => hi (congrArg Subtype.val h)
    simp [fill,hj,Pi.single_eq_of_ne hne,Pi.single_eq_of_ne hi]

theorem tail_single_leaf (l : V) (v : Space d l) : tailAt (d := d) l (Pi.single l v) = 0 := by
  funext j
  change (Pi.single l v : Family d) j.val = 0
  rw [Pi.single_eq_of_ne (show j.val ≠ l from j.property)]

theorem tail_single (l : V) (i : Others l) (v : Space d i.val) :
    tailAt (d := d) l (Pi.single i.val v) = Pi.single i v := by
  rw [← pad_single]
  exact tail_fill _ _ _

def splitLeaf (l : V) (P : Family (cut l d) →ₗ[ℝ] Vec n) :
    Family d →ₗ[ℝ] Space d l × Vec n :=
  (LinearMap.proj l).prod (P.comp (tailAt (d := d) l))

variable {l : V} {P : Family (cut l d) →ₗ[ℝ] Vec n}

theorem split_surjective (hP : Function.Surjective P) : Function.Surjective (splitLeaf (d := d) l P) := by
  rintro ⟨x,y⟩
  obtain ⟨z,rfl⟩ := hP y
  exact ⟨fill (d := d) l x z, Prod.ext (fill_self _ _ _) (congrArg P (tail_fill _ _ _))⟩

@[simp] theorem split_self (v : Space d l) :
    splitLeaf (d := d) l P (Pi.single l v) = (v, 0) := by
  change ((Pi.single l v : Family d) l, P (tailAt (d := d) l (Pi.single l v))) = _
  rw [Pi.single_eq_same, tail_single_leaf, map_zero]

@[simp] theorem split_other (i : Others l) (v : Space d i.val) :
    splitLeaf (d := d) l P (Pi.single i.val v) = (0, P (Pi.single i v)) := by
  change ((Pi.single i.val v : Family d) l, P (tailAt (d := d) l (Pi.single i.val v))) = _
  rw [Pi.single_eq_of_ne (Ne.symm (show i.val ≠ l from i.property)), tail_single]

end Split

section Relations
variable {V : Type} [DecidableEq V] {d : V → ℕ} {n N : ℕ} {l : V} {T : SimpleGraph V}
    {a : Dirs d} {P : Family (cut l d) →ₗ[ℝ] Vec n}

theorem edge_mem {i j : V} (hij : T.Adj i j) : edge a i j ∈ relations T a :=
  Submodule.subset_span ⟨i,j,hij,rfl⟩

theorem pad_relations (T : SimpleGraph V) (a : Dirs d) (l : V) :
    (relations (T.induce {l}ᶜ) (smaller l a)).map (pad (d := d) l) ≤ relations T a := by
  unfold relations
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,j,hij,rfl⟩,rfl⟩
  exact ⟨i.val,j.val,SimpleGraph.induce_adj.mp hij,by rw [edge,map_sub,pad_single,pad_single]; rfl⟩

theorem split_kernel_le (hP : LinearMap.ker P = relations (T.induce {l}ᶜ) (smaller l a)) :
    LinearMap.ker (splitLeaf (d := d) l P) ≤ relations T a := by
  intro x hx
  have hz := LinearMap.mem_ker.mp hx
  have hl : x l = 0 := congrArg Prod.fst hz
  have ht : P (tailAt (d := d) l x) = 0 := congrArg Prod.snd hz
  apply pad_relations T a l
  exact ⟨tailAt (d := d) l x,hP ▸ LinearMap.mem_ker.mpr ht,pad_tail l x hl⟩

/-- The old internal relations plus the one leaf relation generate exactly
the kernel of the composite quotient. Both orientations are included. -/
theorem leaf_kernel (r : Others l) (hlr : T.Adj l r.val)
    (honly : ∀ i, T.Adj l i → i = r.val)
    (hP : LinearMap.ker P = relations (T.induce {l}ᶜ) (smaller l a))
    {R : Space d l × Vec n →ₗ[ℝ] Vec N}
    (hR : LinearMap.ker R = Submodule.span ℝ
      {(a l r.val, -P (Pi.single r (a r.val l)))}) :
    LinearMap.ker (R.comp (splitLeaf (d := d) l P)) = relations T a := by
  let D := edge a l r.val
  let S := splitLeaf (d := d) l P
  have hd : S D = (a l r.val, -P (Pi.single r (a r.val l))) := by
    unfold S D edge
    rw [map_sub, split_self, split_other]
    simp
  have hz : R (S D) = 0 := by
    rw [← LinearMap.mem_ker,hR,hd]
    exact Submodule.mem_span_singleton_self _
  apply le_antisymm
  · intro x hx
    have h : S x ∈ LinearMap.ker R := hx
    rw [hR, ← hd, Submodule.mem_span_singleton] at h
    obtain ⟨t,ht⟩ := h
    have h0 : x - t • D ∈ LinearMap.ker S := by
      rw [LinearMap.mem_ker,map_sub,map_smul,ht,sub_self]
    have h1 := split_kernel_le hP h0
    have h2 : t • D ∈ relations T a := (relations T a).smul_mem t (edge_mem hlr)
    simpa using (relations T a).add_mem h1 h2
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hij,rfl⟩
    change R (S (edge a i j)) = 0
    by_cases hi : i = l
    · subst i; rw [honly j hij]; exact hz
    by_cases hj : j = l
    · subst j
      rw [honly i hij.symm, show edge a r.val l = -D from (neg_sub _ _).symm,
        map_neg, map_neg, hz, neg_zero]
    let i' : Others l := ⟨i,hi⟩
    let j' : Others l := ⟨j,hj⟩
    have ho : P (edge (smaller l a) i' j') = 0 := by
      rw [← LinearMap.mem_ker,hP]
      exact edge_mem (SimpleGraph.induce_adj.mpr hij)
    have he : edge a i j = pad (d := d) l (edge (smaller l a) i' j') := by
      unfold edge
      rw [map_sub,pad_single,pad_single]
      rfl
    have hs (x) : S (pad (d := d) l x) = (0,P x) :=
      Prod.ext (fill_self _ _ _) (congrArg P (tail_fill _ _ _))
    rw [he,hs,ho]
    exact map_zero R

end Relations

section OneRelation
variable {m n : ℕ}

/-- Pick coordinates for the quotient by a single nonzero relation. -/
theorem single_quotient {u : Vec (m+1)} (hu : u ≠ 0) (v : Vec (n+1)) :
    ∃ R : Vec (m+1) × Vec (n+1) →ₗ[ℝ] Vec (m+n+1), Function.Surjective R ∧
      LinearMap.ker R = Submodule.span ℝ {(u, -v)} := by
  let D := Submodule.span ℝ {(u, -v)}
  have hne : (u, -v) ≠ (0 : Vec (m+1) × Vec (n+1)) := fun h => hu (congrArg Prod.fst h)
  have hd : finrank ℝ D = 1 := finrank_span_singleton hne
  have hq : finrank ℝ ((Vec (m+1) × Vec (n+1)) ⧸ D) = finrank ℝ (Vec (m+n+1)) := by
    have h := D.finrank_quotient_add_finrank
    rw [hd, finrank_prod] at h
    simp only [Vec, finrank_pi, Fintype.card_fin] at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hq
  refine ⟨e.toLinearMap.comp D.mkQ, e.surjective.comp D.mkQ_surjective, ?_⟩
  ext z
  change e (D.mkQ z) = 0 ↔ z ∈ D
  rw [map_eq_zero_iff e e.injective, ← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- A surviving vertex space is injected by the new quotient. -/
theorem injects_vertices {V : Type} [DecidableEq V] {d : V → ℕ} {l : V}
    {P : Family (cut l d) →ₗ[ℝ] Vec n}
    (hp : ∀ i x, x ≠ 0 → P (Pi.single i x) ≠ 0)
    {R : Space d l × Vec n →ₗ[ℝ] Vec m}
    {u : Space d l} {v : Vec n} (hu : u ≠ 0) (hv : v ≠ 0)
    (hR : LinearMap.ker R = Submodule.span ℝ {(u,-v)}) :
    ∀ i x, x ≠ 0 → R.comp (splitLeaf (d := d) l P) (Pi.single i x) ≠ 0 := by
  intro i x hx h
  rw [LinearMap.comp_apply, ← LinearMap.mem_ker, hR, Submodule.mem_span_singleton] at h
  obtain ⟨t,ht⟩ := h
  by_cases hi : i = l
  · subst i
    rw [split_self] at ht
    have he : t • (-v) = 0 := congrArg Prod.snd ht
    have ht0 := (smul_eq_zero_iff_left (neg_ne_zero.mpr hv)).mp he
    exact hx (by simpa [ht0] using (congrArg Prod.fst ht).symm)
  · let j : Others l := ⟨i,hi⟩
    rw [show splitLeaf (d := d) l P (Pi.single i x) = (0,P (Pi.single j x)) from split_other j x] at ht
    have he : t • u = 0 := congrArg Prod.fst ht
    have ht0 := (smul_eq_zero_iff_left hu).mp he
    exact hp j x hx (by simpa [ht0] using (congrArg Prod.snd ht).symm)

end OneRelation

end Fibers.TreeSum
