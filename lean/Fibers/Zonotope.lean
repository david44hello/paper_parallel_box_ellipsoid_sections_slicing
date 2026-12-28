-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeObstruction
public import Fibers.ZonotopeSplit
public import Fibers.ZonotopeFactor

@[expose] public section
noncomputable section
open Set Module
open scoped Classical Pointwise

namespace Fibers.Zonotope

/-! Section 7. Statements for Minkowski sums in the original coordinates.
`PlaneClaim` is used only through the sign and rigidity in dimension two. -/

variable {ι : Type} {d : ℕ}

theorem mem_segment {x z : Vec d} :
    z ∈ segment ℝ (-x) x ↔ ∃ t : ℝ, |t| ≤ 1 ∧ t • x = z := by
  constructor
  · rintro ⟨a,b,ha,hb,he,rfl⟩
    refine ⟨b-a,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [sub_smul,smul_neg,sub_eq_add_neg,add_comm]
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    refine ⟨(1-t)/2,(1+t)/2,by linarith,by linarith,by ring,?_⟩
    rw [smul_neg,add_comm,← sub_eq_add_neg,← sub_smul,
      show (1+t)/2-(1-t)/2 = t by ring]

def rankOn (v : ι → Vec d) (A : Set ι) := finrank ℝ (Submodule.span ℝ (v '' A))

theorem rankOn_eq (v : ι → Vec d) (A : Set ι) :
    rankOn v A = rank (part v (fun i => i ∈ A)) := by
  have he : v '' A = range (part v (fun i => i ∈ A)) := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
  rw [rankOn,he]
  rfl

variable [Fintype ι] {K : Set (Vec d)} {v : ι → Vec d}

theorem zone_eq_sum (v : ι → Vec d) :
    zone v = ∑ i, segment ℝ (-v i) (v i) := by
  ext z
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨fun i => t i • v i,fun i => mem_segment.mpr ⟨_,ht i,rfl⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose t ht he using fun i => mem_segment.mp (hg i)
    exact ⟨t,ht,Finset.sum_congr rfl (fun i _ => he i)⟩

theorem full_of_body (h : Body (zone v)) : space v = ⊤ := by
  rw [← span_zone]
  apply Submodule.eq_top_of_nonempty_interior'
  exact h.2.2.mono (interior_mono Submodule.subset_span)

theorem Generated.body {k : ℕ} (h : Generated K k) : Body K ∧ Fibers.Symmetric K := by
  obtain ⟨_,_,w,_,hw,rfl⟩ := h
  exact ⟨zone_body hw,zone_symm w⟩

/-- The smaller tests live in dimensions r(A) and r(Aᶜ). Their presentations
have one additional slot per side exactly in the common-line case. -/
theorem reduce_sum (hK : Body K) (hz : K = ∑ i, segment ℝ (-v i) (v i)) (A : Set ι)
    (ha : 0 < rankOn v A ∧ rankOn v A < d)
    (hb : 0 < rankOn v Aᶜ ∧ rankOn v Aᶜ < d)
    (hd : rankOn v A + rankOn v Aᶜ ≤ d+1) :
    let r := rankOn v A
    let s := rankOn v Aᶜ
    ∃ S : Set (Vec r), ∃ T : Set (Vec s),
      Generated S (A.ncard + (r+s-d)) ∧ Generated T ((Aᶜ).ncard + (r+s-d)) ∧
      r < d ∧ s < d ∧ (Sharp S → Sharp T → Sharp K) := by
  rw [← zone_eq_sum] at hz
  subst K
  rw [rankOn_eq v A, rankOn_eq v Aᶜ]
  simp only [rankOn_eq] at ha hb hd
  have he := rank_reduction v (fun i => i ∈ A) (full_of_body hK) ha hb hd
  simp only [← Nat.card_eq_fintype_card] at he
  exact he

theorem sharp_of_directions (plane : PlaneClaim) (hK : Body K)
    (hz : K = ∑ i, segment ℝ (-v i) (v i)) (hc : (directions v).ncard ≤ d+1) :
    Sharp K := by
  rw [← zone_eq_sum] at hz
  subst K
  exact few_directions plane v (full_of_body hK) hc

/-- Successive constructions with actual generator families in `Vec d`.
The direct sum maps may be arbitrary complementary coordinate embeddings. -/
inductive Built : {I : Type} → [Fintype I] → {n : ℕ} → (I → Vec n) → Prop
  | segment (x : Vec 1) (hx : x ≠ 0) : Built (fun _ : Unit => x)
  | reindex {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {a : I → Vec n}
      (h : Built a) (e : J ≃ I) : Built (a ∘ e)
  | change {I : Type} [Fintype I] {m n : ℕ} {a : I → Vec m}
      (h : Built a) (E : Vec m ≃ₗ[ℝ] Vec n) : Built (E ∘ a)
  | parallel {I : Type} [Fintype I] {n : ℕ} {a : I → Vec n} (h : Built a)
      (i : I) (r : ℝ) : Built (addGen a (r • a i))
  | direct {I J : Type} [Fintype I] [Fintype J] {m n N : ℕ} {a : I → Vec m} {b : J → Vec n}
      (h : Built a) (k : Built b) (A : Vec m →ₗ[ℝ] Vec N) (B : Vec n →ₗ[ℝ] Vec N)
      (hd : N = m+n) (hr : LinearMap.range A ⊔ LinearMap.range B = ⊤) :
      Built (Sum.elim (A ∘ a) (B ∘ b))
  | split {I : Type} [Fintype I] {n : ℕ} {a : I → Vec n} (h : Built a) (i : I)
      {E : Vec n →ₗ[ℝ] Vec (n+1)} {u w : Vec (n+1)}
      (hE : Function.Injective E) (hi : a i ≠ 0) (hu : u ∉ LinearMap.range E)
      (he : u+w = E (a i)) : Built (addGen (addGen (E ∘ erase a i) u) w)

theorem Built.good (h : Built v) (plane : PlaneClaim) : Good v := by
  induction h with
  | segment x hx => exact Good.segment x hx
  | reindex _ e ih => exact ih.reindex e
  | change _ E ih => exact ih.change E
  | parallel _ i r ih => exact ih.parallel i r
  | direct _ _ A B hd hr ih ik => exact ih.direct ik A B hd hr
  | split _ i hE hi hu he ih => exact ih.split_at plane i hE hi hu he

theorem Built.sharp (h : Built v) (plane : PlaneClaim) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) :
    Sharp (∑ i, _root_.segment ℝ (-(c i • v i)) (c i • v i)) := by
  simpa only [zone_eq_sum,scale] using (h.good plane).lengths c hc

end Fibers.Zonotope
