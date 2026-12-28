-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TreeClaim

@[expose] public section
/-! # Segment additions on the two sides of a line gluing
Stability in the inherited directions.
-/
noncomputable section
open Set
open scoped Classical
namespace Fibers.Coordinate
open Fibers.Sums Fibers.TreeSum

section Product
variable {m n N : ℕ} (Q : Vec m × Vec n →ₗ[ℝ] Vec N)
    (S : Set (Vec m)) (T : Set (Vec n))

theorem segment_left (u : Vec m) (t : ℝ) :
    segmentAdd (Q '' (S ×ˢ T)) (Q (u,0)) t = Q '' (segmentAdd S u t ×ˢ T) := by
  rw [segmentAdd_image]
  apply congrArg (Set.image Q)
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,a,ha,rfl⟩
    exact ⟨⟨x,hx,a,ha,rfl⟩,by simpa using hy⟩
  · rintro ⟨⟨x,hx,a,ha,hz⟩,hy⟩
    refine ⟨(x,z.2),⟨hx,hy⟩,a,ha,Prod.ext hz ?_⟩
    simp

theorem segment_right (v : Vec n) (t : ℝ) :
    segmentAdd (Q '' (S ×ˢ T)) (Q (0,v)) t = Q '' (S ×ˢ segmentAdd T v t) := by
  rw [segmentAdd_image]
  apply congrArg (Set.image Q)
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,a,ha,rfl⟩
    exact ⟨by simpa using hx,⟨y,hy,a,ha,rfl⟩⟩
  · rintro ⟨hx,⟨y,hy,a,ha,hz⟩⟩
    refine ⟨(z.1,y),⟨hx,hy⟩,a,ha,Prod.ext ?_ hz⟩
    simp

/-- A sequence of additions in inherited directions can be performed before
taking the image. Each step changes only one of the two summands. -/
theorem split_added {D : Set (Vec m)} {E : Set (Vec n)} {F : Set (Vec N)}
    (hdir : ∀ w ∈ F, (∃ x ∈ D, w = Q (x,0)) ∨ (∃ y ∈ E, w = Q (0,y)))
    (hS : Ready D S) (hT : Ready E T) {L : Set (Vec N)}
    (hL : Added F (Q '' (S ×ˢ T)) L) :
    ∃ S' T', Ready D S' ∧ Ready E T' ∧ L = Q '' (S' ×ˢ T') := by
  induction hL with
  | start => exact ⟨S,T,hS,hT,rfl⟩
  | next _ hw ht ih =>
    obtain ⟨S',T',hs,ht',rfl⟩ := ih
    rcases hdir _ hw with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · exact ⟨_,_,hs.add hx ht,ht',segment_left Q S' T' x _⟩
    · exact ⟨_,_,hs,ht'.add hy ht,segment_right Q S' T' y _⟩
end Product

/-- The line gluing theorem, strengthened to keep all inherited directions
available for later gluings. -/
theorem ready_glue {m n N : ℕ} (hN : N = m + n + 1)
    (Q : Vec (m+1) × Vec (n+1) →ₗ[ℝ] Vec N) (hq : Function.Surjective Q)
    {D S : Set (Vec (m+1))} {E T : Set (Vec (n+1))} {F : Set (Vec N)}
    {u : Vec (m+1)} {v : Vec (n+1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hedge : Q (u,0) = Q (0,v))
    (hud : u ∈ D) (hve : v ∈ E) (hS : Ready D S) (hT : Ready E T)
    (hdir : ∀ w ∈ F, (∃ x ∈ D, w = Q (x,0)) ∨ (∃ y ∈ E, w = Q (0,y))) :
    Ready F (Q '' (S ×ˢ T)) := by
  have glue {S' T'} (hs : Ready D S') (ht : Ready E T') :
      Body (Q '' (S' ×ˢ T')) ∧ Fibers.Symmetric (Q '' (S' ×ˢ T')) ∧
      Sharp (Q '' (S' ×ˢ T')) :=
    sharp_binary_glue hN Q hq hu hv hedge ⟨hs.1,hs.2.1⟩ ⟨ht.1,ht.2.1⟩
      (fun _ ha => hs.2.2 _ (.next .start hud ha))
      (fun _ ha => ht.2.2 _ (.next .start hve ha))
  have hb := glue hS hT
  refine ⟨hb.1,hb.2.1,fun L hL => ?_⟩
  obtain ⟨_,_,hs,ht,rfl⟩ := split_added Q S T hdir hS hT hL
  exact (glue hs ht).2.2

end Fibers.Coordinate
