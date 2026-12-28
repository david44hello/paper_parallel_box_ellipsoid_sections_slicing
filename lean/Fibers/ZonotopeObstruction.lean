-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeDirections

@[expose] public section
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.Zonotope

variable {ι : Type} {d : ℕ} {v : ι → Vec d}

theorem Reduced.part (h : Reduced v) (P : ι → Prop) :
    Reduced (Zonotope.part v P) :=
  ⟨fun i => h.1 i, fun _ _ he => Subtype.ext (h.2 he)⟩

variable [Fintype ι]

theorem Reduced.two (h : Reduced v) (hc : 2 ≤ Fintype.card ι) : 2 ≤ rank v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  by_contra! hl
  have he (a : ι) : line (v a) = space v := by
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (mem_space v a)))
    rw [finrank_span_singleton (h.1 a)]
    exact Nat.le_of_lt_succ hl
  exact hij (h.2 ((he i).trans (he j).symm))

/-- Minimality refers only to the dimension. There is no restriction on how
many generators a lower-dimensional test body may have. -/
structure MinimalFailure (v : ι → Vec d) : Prop where
  full : space v = ⊤
  fails : ¬Sharp (zone v)
  smaller : ∀ n < d, ∀ {K : Set (Vec n)} {k : ℕ}, Generated K k → Sharp K

namespace MinimalFailure

variable (h : MinimalFailure v)
include h

theorem many (plane : PlaneClaim) : d+2 ≤ (directions v).ncard := by
  by_contra! hc
  exact h.fails (few_directions plane v h.full (by omega))

theorem dimension (plane : PlaneClaim) : 3 ≤ d := by
  by_contra! hd
  have hb := zone_body h.full
  have hs := zone_symm v
  apply h.fails
  interval_cases d
  · exact sharp_zero hb
  · exact sharp_one hb hs
  · exact sharp_two plane hb hs

theorem cut (P : ι → Prop)
    (ha : 0 < rank (part v P) ∧ rank (part v P) < d)
    (hb : 0 < rank (part v (fun i => ¬ P i)) ∧ rank (part v (fun i => ¬ P i)) < d) :
    d+2 ≤ rank (part v P) + rank (part v (fun i => ¬ P i)) := by
  by_contra! hh
  obtain ⟨S,T,hS,hT,hl,hr,he⟩ := rank_reduction v P h.full ha hb (by omega)
  exact h.fails (he (h.smaller _ hl hS) (h.smaller _ hr hT))

theorem partition (hr : Reduced v) (P : ι → Prop)
    (ha : 2 ≤ Fintype.card {i // P i}) (hb : 2 ≤ Fintype.card {i // ¬ P i}) :
    d+2 ≤ rank (part v P) + rank (part v (fun i => ¬ P i)) := by
  have hl := (hr.part P).two ha
  have ht := (hr.part (fun i => ¬P i)).two hb
  by_contra! hh
  exact hh.not_ge (h.cut P ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)

/-- Deleting a single slot cannot lower rank. -/
theorem delete (plane : PlaneClaim) (i : ι) : rank (erase v i) = d := by
  let P := fun j => j = i
  have hl : rank (part v P) ≤ 1 := by
    apply (rank_card _).trans
    simp [P]
  have hf := dim_formula ((space_partition v P).trans h.full)
  change rank (part v (fun j => ¬ P j)) = d
  have hr := rank_le (part v (fun j => ¬ P j))
  have hd := h.dimension plane
  by_contra hn
  have hh := h.cut P ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  omega

end MinimalFailure

/-- Starting from any counterexample, minimize dimension over actual spanning
families, then remove all zeros and combine parallel slots in that dimension. -/
theorem exists_minimal (hv : space v = ⊤) (hf : ¬Sharp (zone v)) :
    ∃ n ≤ d, ∃ (J : Type) (_ : Fintype J) (w : J → Vec n), Reduced w ∧ MinimalFailure w := by
  let bad := fun n => ∃ (K : Set (Vec n)) (k : ℕ), Generated K k ∧ ¬ Sharp K
  have hd : bad d := ⟨_,_,generated hv,hf⟩
  have h : ∃ n, bad n := ⟨d,hd⟩
  obtain ⟨K,_,⟨I,fi,x,_,hx,rfl⟩,hn⟩ := Nat.find_spec h
  obtain ⟨J,fj,w,hr,he,_⟩ := compress (Nat.find h) _ x rfl
  refine ⟨_,Nat.find_min' h hd,J,fj,w,hr,?_,?_,?_⟩
  · rw [← span_zone,he,span_zone,hx]
  · rwa [he]
  · intro m hm S l hs
    by_contra hbad
    exact Nat.find_min h hm ⟨S,l,hs,hbad⟩

end Fibers.Zonotope
