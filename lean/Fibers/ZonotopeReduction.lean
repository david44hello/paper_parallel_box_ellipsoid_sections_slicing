-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeBasic
public import Fibers.ZonotopeLine
public import Fibers.ZonotopeProduct

@[expose] public section
noncomputable section
open Set Module
open scoped Pointwise Classical
namespace Fibers.Zonotope
open Fibers.Sums

variable {ι κ : Type} {d m n : ℕ}

/-- A full dimensional zonotope presented with exactly k slots. -/
def Generated (K : Set (Vec d)) (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Vec d),
    Fintype.card I = k ∧ space v = ⊤ ∧ K = zone v

variable [Fintype ι] [Fintype κ] {v : ι → Vec d} {w : κ → Vec d}

theorem generated (hv : space v = ⊤) : Generated (zone v) (Fintype.card ι) :=
  ⟨ι,inferInstance,v,rfl,hv,rfl⟩

theorem generated_add (hv : space v = ⊤) (u : Vec d) {a : ℝ} (ha : 0 < a) :
    Generated (segmentAdd (zone v) u a) (Fintype.card ι + 1) :=
  ⟨Option ι,inferInstance,addGen v (a • u),Fintype.card_option,addGen_full hv _,
    (zone_addGen v u ha).symm⟩

theorem join_range {A : Vec m →ₗ[ℝ] Vec d} {B : Vec n →ₗ[ℝ] Vec d}
    (hr : LinearMap.range A ⊔ LinearMap.range B = ⊤) :
    Function.Surjective (A.coprod B) := by
  intro z
  have hz : z ∈ LinearMap.range A ⊔ LinearMap.range B := by rw [hr]; trivial
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  exact ⟨(x,y),rfl⟩

theorem join_image (A : Vec m →ₗ[ℝ] Vec d) (B : Vec n →ₗ[ℝ] Vec d)
    (S : Set (Vec m)) (T : Set (Vec n)) :
    A.coprod B '' (S ×ˢ T) = (A '' S) + (B '' T) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

/-- Two full-dimensional factors in intrinsic coordinates. The cost in generator
count on each side is exactly the dimension of the intersection (zero or one). -/
theorem two_tests (hs : space v ⊔ space w = ⊤)
    (hm : rank v = m+1) (hn : rank w = n+1) (hd : rank v + rank w ≤ d+1) :
    ∃ S : Set (Vec (m+1)), ∃ T : Set (Vec (n+1)),
      Generated S (Fintype.card ι + (rank v + rank w - d)) ∧
      Generated T (Fintype.card κ + (rank v + rank w - d)) ∧
      (Sharp S → Sharp T → Sharp (zone v + zone w)) := by
  obtain ⟨a,A,ha,_,hA,ea⟩ := chart v hm
  obtain ⟨b,B,hb,_,hB,eb⟩ := chart w hn
  have hq : Function.Surjective (A.coprod B) := join_range (by rw [hA,hB,hs])
  have he : zone v + zone w = A.coprod B '' (zone a ×ˢ zone b) := by
    rw [join_image, ← zone_map, ← zone_map, ea, eb]
  rw [he]
  have hf := dim_formula hs
  by_cases h : rank v + rank w = d
  · rw [h, Nat.sub_self, add_zero, add_zero]
    exact ⟨zone a,zone b,generated ha,generated hb,
      sharp_direct (zone_body ha) (zone_symm a) (zone_body hb) (zone_symm b)
        (by omega) _ hq⟩
  have hp : 0 < finrank ℝ ↥(space v ⊓ space w) := by omega
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hz' : z.val ≠ 0 := fun h0 => hz (Subtype.ext h0)
  have hl : z.val ∈ LinearMap.range A := by rw [hA]; exact z.property.1
  have hr : z.val ∈ LinearMap.range B := by rw [hB]; exact z.property.2
  obtain ⟨u,hu⟩ := hl
  obtain ⟨t,ht⟩ := hr
  have hu0 : u ≠ 0 := fun h0 => hz' (by rw [← hu,h0,map_zero])
  have ht0 : t ≠ 0 := fun h0 => hz' (by rw [← ht,h0,map_zero])
  obtain ⟨x,y,hx,hy,hh⟩ := line_tests (by omega : d = m+n+1) (A.coprod B) hq hu0 ht0
    (by simp [hu,ht]) ⟨zone_body ha,zone_symm a⟩ ⟨zone_body hb,zone_symm b⟩
  rw [show rank v + rank w - d = 1 by omega]
  exact ⟨_,_,generated_add ha u hx,generated_add hb t hy,hh⟩

theorem reduction (hs : space v ⊔ space w = ⊤)
    (hv : 0 < rank v ∧ rank v < d) (hw : 0 < rank w ∧ rank w < d)
    (hd : rank v + rank w ≤ d+1) :
    ∃ S : Set (Vec (rank v)), ∃ T : Set (Vec (rank w)),
      Generated S (Fintype.card ι + (rank v + rank w - d)) ∧
      Generated T (Fintype.card κ + (rank v + rank w - d)) ∧
      rank v < d ∧ rank w < d ∧
      (Sharp S → Sharp T → Sharp (zone v + zone w)) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hv.1.ne'
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hw.1.ne'
  obtain ⟨S,T,hs',ht',he⟩ := two_tests hs hm hn hd
  generalize rank v = r, rank w = s at *
  subst r s
  exact ⟨S,T,hs',ht',hv.2,hw.2,he⟩

section Partition
variable (v : ι → Vec d) (P : ι → Prop)

def part (v : ι → Vec d) (P : ι → Prop) (i : {i // P i}) := v i.val

omit [Fintype ι] in
theorem space_partition :
    space (part v P) ⊔ space (part v (fun i => ¬ P i)) = space v := by
  rw [← space_sum, ← space_equiv v (Equiv.sumCompl P)]
  congr 1
  funext i
  cases i <;> rfl

theorem zone_partition :
    zone (part v P) + zone (part v (fun i => ¬ P i)) = zone v := by
  rw [← zone_sum, ← zone_equiv v (Equiv.sumCompl P)]
  congr 1
  funext i
  cases i <;> rfl

/-- Section 7 rank reduction for a partition of an actual generator family. -/
theorem rank_reduction (h : space v = ⊤)
    (ha : 0 < rank (part v P) ∧ rank (part v P) < d)
    (hb : 0 < rank (part v (fun i => ¬ P i)) ∧ rank (part v (fun i => ¬ P i)) < d)
    (hd : rank (part v P) + rank (part v (fun i => ¬ P i)) ≤ d+1) :
    let r := rank (part v P)
    let s := rank (part v (fun i => ¬ P i))
    ∃ S : Set (Vec r), ∃ T : Set (Vec s),
      Generated S (Fintype.card {i // P i} + (r+s-d)) ∧
      Generated T (Fintype.card {i // ¬ P i} + (r+s-d)) ∧
      r < d ∧ s < d ∧ (Sharp S → Sharp T → Sharp (zone v)) := by
  have ht := reduction ((space_partition v P).trans h) ha hb hd
  rwa [zone_partition] at ht

end Partition

end Fibers.Zonotope
