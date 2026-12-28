-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TreeSumKernel

@[expose] public section
/-! # Realizing the quotient of a finite tree
Any positive vertex dimensions may occur in the same tree.
-/
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.TreeSum
open Fibers.Sums

/-- A finite sequence of symmetric segment additions in a given set of directions. -/
inductive Added {k : ℕ} (D : Set (Vec k)) (K : Set (Vec k)) : Set (Vec k) → Prop where
  | start : Added D K K
  | next {L : Set (Vec k)} {u : Vec k} {t : ℝ} :
      Added D K L → u ∈ D → 0 ≤ t → Added D K (segmentAdd L u t)

def Ready {k : ℕ} (D : Set (Vec k)) (K : Set (Vec k)) :=
  Body K ∧ Fibers.Symmetric K ∧ ∀ L, Added D K L → Sharp L

theorem Ready.add {k : ℕ} {D K : Set (Vec k)} (h : Ready D K) {u : Vec k}
    (hu : u ∈ D) {t : ℝ} (ht : 0 ≤ t) : Ready D (segmentAdd K u t) := by
  refine ⟨segmentAdd_body h.1 _ ht, segmentAdd_symm h.2.1 _ _,fun L hL => h.2.2 L ?_⟩
  induction hL with
  | start => exact .next .start hu ht
  | next _ hv hr ih => exact .next ih hv hr

def incident {V : Type} {d : V → ℕ} (T : SimpleGraph V) (a : Dirs d) (i : V) : Set (Space d i) :=
  {u | ∃ j, T.Adj i j ∧ u = a i j}

theorem Ready.restrict {k : ℕ} {D E K : Set (Vec k)} (h : Ready D K) (he : E ⊆ D) :
    Ready E K := by
  refine ⟨h.1,h.2.1,fun L hL => h.2.2 L ?_⟩
  induction hL with
  | start => exact .start
  | next _ hv hr ih => exact .next ih (he hv) hr

/-- The induction data include injectivity on each vertex space and a result
uniform over all choices of the bodies, so an endpoint may be enlarged later. -/
structure Model {V : Type} [DecidableEq V] {d : V → ℕ} (T : SimpleGraph V) (a : Dirs d)
    {n : ℕ} (P : Family d →ₗ[ℝ] Vec (n+1)) : Prop where
  onto : Function.Surjective P
  kernel : LinearMap.ker P = relations T a
  embeds : ∀ i x, x ≠ 0 → P (Pi.single i x) ≠ 0
  bodies : ∀ K : ∀ i, Set (Space d i), (∀ i, Ready (incident T a i) (K i)) →
    Body (P '' Set.univ.pi K) ∧ Sharp (P '' Set.univ.pi K)

def Realized {V : Type} [DecidableEq V] {d : V → ℕ} (T : SimpleGraph V) (a : Dirs d) (n : ℕ) :=
  ∃ P : Family d →ₗ[ℝ] Vec (n+1), Model T a P

section Bodies
variable {V : Type} {d : V → ℕ} {n N : ℕ}

theorem image_symm (P : Family d →ₗ[ℝ] Vec n) {K : ∀ i, Set (Space d i)}
    (hs : ∀ i, Fibers.Symmetric (K i)) : Fibers.Symmetric (P '' Set.univ.pi K) := by
  have h : ∀ z ∈ P '' Set.univ.pi K, -z ∈ P '' Set.univ.pi K := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,Set.mem_univ_pi.mpr (fun i => (hs i _).mp (Set.mem_univ_pi.mp hx i)),
      map_neg P x⟩
  exact fun z => ⟨h z, fun hz => neg_neg z ▸ h (-z) hz⟩

variable [DecidableEq V] {l : V} {T : SimpleGraph V} {a : Dirs d}
    {P : Family d →ₗ[ℝ] Vec (n+1)}

theorem split_image (P : Family (cut l d) →ₗ[ℝ] Vec n) (K : ∀ i, Set (Space d i)) :
    splitLeaf (d := d) l P '' Set.univ.pi K =
      K l ×ˢ (P '' Set.univ.pi (fun i : Others l => K i.val)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Set.mem_univ_pi.mp hx l,
      ⟨tailAt (d := d) l x,Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mp hx i.val,rfl⟩⟩
  · rcases z with ⟨x,y⟩
    rintro ⟨hx,hy⟩
    change x ∈ K l at hx
    change y ∈ P '' _ at hy
    obtain ⟨z,hz,rfl⟩ := hy
    refine ⟨fill (d := d) l x z,Set.mem_univ_pi.mpr ?_,Prod.ext (fill_self _ _ _) (congrArg P
      (tail_fill _ _ _))⟩
    intro i
    by_cases hi : i = l
    · subst i; simpa using hx
    · simpa [fill,hi] using (Set.mem_univ_pi.mp hz (⟨i,hi⟩ : Others l))

end Bodies

section Induction
variable {V : Type} [DecidableEq V] {d : V → ℕ} {T : SimpleGraph V} {a : Dirs d}

/-- The projection to the single plane is already the desired quotient. -/
theorem singleton_model [Subsingleton V] (v : V) :
    Realized T a (d v) := by
  let P : Family d →ₗ[ℝ] Space d v := LinearMap.proj v
  refine ⟨P,fun x => ⟨Pi.single v x,Pi.single_eq_same _ _⟩,?_,?_,?_⟩
  · apply le_antisymm
    · intro x hx
      have hv : x v = 0 := LinearMap.mem_ker.mp hx
      have he : x = 0 := funext fun i => by obtain rfl := Subsingleton.elim i v; exact hv
      rw [he]; exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,hij,_⟩
      exact (hij.ne (Subsingleton.elim i j)).elim
  · intro i x hx
    change (Pi.single i x : Family d) v ≠ 0
    obtain rfl := Subsingleton.elim i v
    rwa [Pi.single_eq_same]
  · intro K hK
    have he : P '' Set.univ.pi K = K v := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact Set.mem_univ_pi.mp hy v
      · intro hx
        refine ⟨Pi.single v x,Set.mem_univ_pi.mpr ?_,Pi.single_eq_same _ _⟩
        intro i; obtain rfl := Subsingleton.elim i v; simpa using hx
    rw [he]
    exact ⟨(hK v).1,(hK v).2.2 _ .start⟩

/-- Glue the leaf space to the old quotient along its unique incident edge. -/
theorem add_leaf (ha : ∀ i j, T.Adj i j → a i j ≠ 0)
    {l : V} (r : Others l) (hlr : T.Adj l r.val) (honly : ∀ i, T.Adj l i → i = r.val)
    {n : ℕ} (ih : Realized (T.induce {l}ᶜ) (smaller l a) n) :
    Realized T a (d l+n) := by
  obtain ⟨P,hP⟩ := ih
  let u := a l r.val
  let v := P (Pi.single r (a r.val l))
  have hu : u ≠ 0 := ha _ _ hlr
  have hv : v ≠ 0 := hP.embeds r _ (ha _ _ hlr.symm)
  obtain ⟨R,hR,hker⟩ := single_quotient hu v
  refine ⟨R.comp (splitLeaf (d := d) l P),hR.comp (split_surjective hP.onto),
    leaf_kernel r hlr honly hP.kernel hker,injects_vertices hP.embeds hu hv hker,?_⟩
  intro K hK
  let L := fun i : Others l => K i.val
  have hL (i : Others l) : Ready (incident (T.induce {l}ᶜ) (smaller l a) i) (L i) := by
    refine (hK i.val).restrict ?_
    rintro _ ⟨j,hij,rfl⟩
    exact ⟨j.val,SimpleGraph.induce_adj.mp hij,rfl⟩
  have hold := hP.bodies L hL
  have hsym : Fibers.Symmetric (P '' Set.univ.pi L) :=
    image_symm P (fun i => (hL i).2.1)
  have hleft (t : ℝ) (ht : 0 ≤ t) : Sharp (segmentAdd (K l) u t) := by
    exact (hK l).2.2 _ (.next .start ⟨r.val,hlr,rfl⟩ ht)
  have hright (t : ℝ) (ht : 0 ≤ t) : Sharp (segmentAdd (P '' Set.univ.pi L) v t) := by
    unfold v
    rw [segmentAdd_endpoint]
    refine (hP.bodies _ ?_).2
    intro j
    by_cases hj : j = r
    · subst j
      rw [Function.update_self]
      refine ((hK r.val).add (u := a r.val l) ⟨l,hlr.symm,rfl⟩ ht).restrict ?_
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨k.val,SimpleGraph.induce_adj.mp hk,rfl⟩
    · rw [Function.update_of_ne hj]
      exact hL j
  have hglue := Sums.sharp_binary_of_kernel (m := d l) (n := n) R hR hu hv hker
    ⟨(hK l).1,(hK l).2.1⟩ ⟨hold.1,hsym⟩ hleft hright
  have he : R.comp (splitLeaf (d := d) l P) '' Set.univ.pi K =
      R '' (K l ×ˢ (P '' Set.univ.pi L)) := by
    rw [← split_image, Set.image_image]
    rfl
  rw [he]
  exact ⟨hglue.2.1, hglue.2.2.2⟩

theorem others_card [Fintype V] (l : V) : Fintype.card (Others l) = Fintype.card V - 1 := by
  change Fintype.card {x : V // ¬x = l} = _
  rw [Fintype.card_subtype_compl (fun x : V => x = l), Fintype.card_subtype_eq]

/-- Induct on a cardinality bound, retaining the induced graph as a graph on
the actual remaining vertices. -/
theorem model_bounded (b : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) {d : V → ℕ} (a : Dirs d),
      Fintype.card V ≤ b → T.IsTree → (∀ i j, T.Adj i j → a i j ≠ 0) →
      Realized T a (∑ i, d i) := by
  induction b with
  | zero =>
    intro V _ _ T d a hb ht _
    have hV := ht.connected.nonempty
    exact False.elim (Nat.not_lt_of_ge hb (Fintype.card_pos (α := V)))
  | succ b ih =>
    intro V _ _ T d a hb ht ha
    rcases subsingleton_or_nontrivial V with hs | htV
    · obtain ⟨v⟩ := ht.connected.nonempty
      have he : ∑ i, d i = d v := Finset.sum_eq_single_of_mem v (Finset.mem_univ _)
        (fun i _ hi => (hi (Subsingleton.elim i v)).elim)
      rw [he]
      exact singleton_model v
    obtain ⟨l,hdeg⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨r,hlr,honly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have ht' : (T.induce {l}ᶜ).IsTree :=
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hdeg, ht.isAcyclic.induce _⟩
    have ha' : ∀ i j : Others l, (T.induce {l}ᶜ).Adj i j → smaller l a i j ≠ 0 :=
      fun i j hij => ha i.val j.val (SimpleGraph.induce_adj.mp hij)
    have hcard := others_card l
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hsmaller := ih (T.induce {l}ᶜ) (smaller l a)
      (show Fintype.card (Others l) ≤ b by omega) ht' ha'
    have he : ∑ i, d i = d l + ∑ i : Others l, cut l d i := by
      rw [Fintype.sum_eq_add_sum_compl l d]
      congr 1
      exact Finset.sum_subtype _ (by intro i; simp) d
    rw [he]
    exact add_leaf ha (⟨r, hlr.symm.ne⟩ : Others l) hlr honly hsmaller

end Induction

end Fibers.TreeSum
