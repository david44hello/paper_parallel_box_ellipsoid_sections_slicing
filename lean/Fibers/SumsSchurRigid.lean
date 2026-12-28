-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurBox

@[expose] public section
/-! # The edge direction of a segment summand
The cube-corner argument and removal of the segment.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section Direction
variable {n : ℕ} {K : Set (Vec (n+1))} {a : ℝ}

/-- The common line in the coordinates used by `alongLine`. -/
def axialUnit (n : ℕ) : Vec (n+1) := Fin.cons 1 0

theorem axial_ne_zero (n : ℕ) : axialUnit n ≠ 0 := by
  intro h
  have he := congrFun h 0
  exact one_ne_zero (show (1 : ℝ) = 0 from he)

theorem shift_cons (v : Vec (n+1)) (r : ℝ) :
    v + r • axialUnit n = Fin.cons (head v + r) (rest v) := by
  ext j
  cases j using Fin.cases <;> simp [axialUnit, head, rest]

theorem mem_enlarge {z : Vec (n+1)} :
    z ∈ Fibers.enlarge K a ↔ ∃ v ∈ K, ∃ t : ℝ, |t| ≤ a ∧ z = v + t • axialUnit n := by
  constructor
  · rintro ⟨v,hv,hr,ht⟩
    refine ⟨v,hv,head z - head v,ht,?_⟩
    rw [shift_cons, show head v + (head z - head v) = head z by ring, ← hr, cons_head_rest]
  · rintro ⟨v,hv,t,ht,rfl⟩
    rw [shift_cons]
    exact ⟨v,hv,rest_cons _ _,by rwa [head_cons, add_sub_cancel_left]⟩

theorem enlarge_zero (K : Set (Vec (n+1))) : Fibers.enlarge K 0 = K := by
  ext z
  simp [mem_enlarge]

/-- Eroding the enlarged body by its segment recovers the original body. -/
theorem mem_iff_shifts (hk : Convex ℝ K) (ha : 0 ≤ a) (v : Vec (n+1)) :
    v ∈ K ↔ ∀ t : ℝ, |t| ≤ a → v + t • axialUnit n ∈ Fibers.enlarge K a := by
  constructor
  · exact fun hv t ht => mem_enlarge.mpr ⟨v,hv,t,ht,rfl⟩
  intro h
  have hp := h a (le_of_eq (abs_of_nonneg ha))
  have hm := h (-a) (by rw [abs_neg, abs_of_nonneg ha])
  rw [shift_cons] at hp hm
  obtain ⟨u,hu,hur,htu⟩ := hp
  obtain ⟨w,hw,hwr,htw⟩ := hm
  rw [rest_cons] at hur hwr
  rw [head_cons, abs_le] at htu htw
  have hu' : head u ∈ slice K (rest v) := by
    rw [hur]
    change (Fin.cons (head u) (rest u) : Vec (n+1)) ∈ K
    simpa using hu
  have hw' : head w ∈ slice K (rest v) := by
    rw [hwr]
    change (Fin.cons (head w) (rest w) : Vec (n+1)) ∈ K
    simpa using hw
  have hx : head v ∈ slice K (rest v) :=
    (slice_convex hk _).ordConnected.out hw' hu' ⟨by linarith, by linarith⟩
  change (Fin.cons (head v) (rest v) : Vec (n+1)) ∈ K at hx
  simpa using hx

private def side (x : ℝ) := if 0 < x then (1:ℝ) else -1

private theorem side_bound {x t : ℝ} (hx : x ≠ 0) (h : |side x + t * x| ≤ 1) :
    t ≤ 0 := by
  rw [abs_le] at h
  by_contra! ht
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [side, ite_eq_right hx.not_gt] at h
    linarith [mul_neg_of_pos_of_neg ht hx]
  · rw [side, ite_eq_left hx] at h
    linarith [mul_pos ht hx]

/-- At a cube corner chosen with opposite signs on two proposed nonzero
coordinates, a nontrivial line segment cannot extend in either direction. -/
theorem axial_support (ha : 0 < a) (A : Vec (n+1) ≃ₗ[ℝ] Vec (n+1))
    (hA : Fibers.enlarge K a = A '' Fibers.cube (n+1)) :
    ∃ i, A.symm (axialUnit n) i ≠ 0 ∧ ∀ j, j ≠ i → A.symm (axialUnit n) j = 0 := by
  let b := A.symm (axialUnit n)
  have hb : b ≠ 0 := (map_ne_zero_iff A.symm A.symm.injective).mpr (axial_ne_zero n)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  refine ⟨i,hi,?_⟩
  intro j hij
  change b j = 0
  by_contra hj
  let u : Vec (n+1) := fun l => if l = i then side (b l) else -side (b l)
  have hu : u ∈ Fibers.cube (n+1) := by
    intro l
    unfold u side
    split_ifs <;> norm_num
  obtain ⟨v,hv,t,_,he⟩ := mem_enlarge.mp (show A u ∈ Fibers.enlarge K a by
    rw [hA]; exact ⟨u,hu,rfl⟩)
  have hbound (s : ℝ) (hs : |s| ≤ a) (l : Fin (n+1)) :
      |u l + (s - t) * b l| ≤ 1 := by
    have hz : v + s • axialUnit n ∈ Fibers.enlarge K a :=
      mem_enlarge.mpr ⟨v,hv,s,hs,rfl⟩
    rw [hA] at hz
    obtain ⟨y,hy,hy'⟩ := hz
    have eq : y = u + (s - t) • b := by
      apply A.injective
      rw [hy', map_add, map_smul, he]
      simp only [b, LinearEquiv.apply_symm_apply, sub_smul]
      abel
    rw [eq] at hy
    exact hy l
  have h₁ := hbound a (by rw [abs_of_pos ha]) i
  have h₂ := hbound (-a) (by rw [abs_neg, abs_of_pos ha]) j
  simp only [u, ite_eq_left rfl] at h₁
  simp only [u, ite_eq_right hij] at h₂
  rw [show -side (b j) + (-a - t) * b j = -(side (b j) + (a + t) * b j) by ring,
    abs_neg] at h₂
  have ht := side_bound (show b i ≠ 0 from hi) h₁
  have ht' := side_bound hj h₂
  linarith

end Direction

section Removal
variable {n : ℕ} {K : Set (Vec (n+1))} {a : ℝ}

/-- Move the distinguished cube coordinate to the first slot. -/
theorem straighten (ha : 0 < a) (hbox : CenteredBox (Fibers.enlarge K a)) :
    ∃ (P : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) (c : ℝ), c ≠ 0 ∧
      P (axialUnit n) = c • axialUnit n ∧
      ∀ z, z ∈ Fibers.enlarge K a ↔ P z ∈ Fibers.cube (n+1) := by
  obtain ⟨A,hA⟩ := hbox
  obtain ⟨i,hi,hzero⟩ := axial_support ha A hA
  let e := Equiv.swap (0 : Fin (n+1)) i
  let P := A.symm.trans (LinearEquiv.funCongrLeft ℝ ℝ e)
  refine ⟨P, A.symm (axialUnit n) i, hi, ?_, ?_⟩
  · ext j
    change A.symm (axialUnit n) (e j) = _ * axialUnit n j
    cases j using Fin.cases with
    | zero => simp [e, axialUnit]
    | succ j =>
      have hne : e j.succ ≠ i :=
        fun h => j.succ_ne_zero (e.injective (h.trans (by simp [e])))
      rw [hzero _ hne]
      simp [axialUnit]
  · intro z
    rw [hA]
    constructor
    · rintro ⟨x,hx,rfl⟩ j
      change |A.symm (A x) (e j)| ≤ 1
      rw [A.symm_apply_apply]
      exact hx _
    · intro h
      refine ⟨A.symm z, ?_, A.apply_symm_apply _⟩
      intro j
      obtain ⟨l,rfl⟩ := e.surjective j
      exact h l

private theorem shrink_scalar {c : ℝ} (hc : c ≠ 0) (ha : 0 ≤ a) (t : ℝ) :
    (∀ s : ℝ, |s| ≤ a → |(t + s) * c| ≤ 1) ↔ |t| ≤ 1 / |c| - a := by
  have hp := abs_pos.mpr hc
  simp only [abs_mul, ← le_div_iff₀ hp]
  constructor
  · intro h
    have h₁ := (abs_le.mp (h a (by rw [abs_of_nonneg ha]))).2
    have h₂ := (abs_le.mp (h (-a) (by rw [abs_neg, abs_of_nonneg ha]))).1
    rw [abs_le]
    constructor <;> linarith
  · intro ht s hs
    exact (abs_add_le t s).trans (by linarith)

def zeroCons (n : ℕ) : Vec n →ₗ[ℝ] Vec (n+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext j; cases j using Fin.cases <;> simp
  map_smul' c x := by ext j; cases j using Fin.cases <;> simp

/-- Parameterization by a transverse cube and an independent axial interval. -/
def Prism (K : Set (Vec (n+1))) (L : Vec n →ₗ[ℝ] Vec (n+1)) (q : ℝ) : Prop :=
  ∀ z, z ∈ K ↔ ∃ x ∈ Fibers.cube n, ∃ t : ℝ, |t| ≤ q ∧ z = L x + t • axialUnit n

theorem prism_of_enlarge (hk : Body K) (ha : 0 < a)
    (hbox : CenteredBox (Fibers.enlarge K a)) :
    ∃ (L : Vec n →ₗ[ℝ] Vec (n+1)) (q : ℝ), 0 ≤ q ∧ Prism K L q := by
  obtain ⟨P,c,hc,hax,hP⟩ := straighten ha hbox
  let L := P.symm.toLinearMap.comp (zeroCons n)
  let q := 1 / |c| - a
  have hiff (z : Vec (n+1)) : z ∈ K ↔ rest (P z) ∈ Fibers.cube n ∧ |head (P z) / c| ≤ q := by
    rw [mem_iff_shifts hk.2.1 ha.le]
    have equiv (s : ℝ) : z + s • axialUnit n ∈ Fibers.enlarge K a ↔
        rest (P z) ∈ Fibers.cube n ∧ |(head (P z) / c + s) * c| ≤ 1 := by
      rw [hP, map_add, map_smul, hax, smul_smul, shift_cons, add_mul, div_mul_cancel₀ _ hc]
      simp [Fibers.cube, Fin.forall_fin_succ, and_comm]
    simp_rw [equiv]
    rw [show q = 1 / |c| - a from rfl, ← shrink_scalar hc ha.le]
    exact ⟨fun h => ⟨(h 0 (by simpa using ha.le)).1, fun s hs => (h s hs).2⟩,
      fun ⟨h,h'⟩ s hs => ⟨h,h' s hs⟩⟩
  obtain ⟨v,hv⟩ := hk.2.2
  refine ⟨L,q,(abs_nonneg _).trans ((hiff v).mp (interior_subset hv)).2,?_⟩
  have project (x : Vec n) (t : ℝ) :
      P (L x + t • axialUnit n) = Fin.cons (t * c) x := by
    have he : P (L x) = (Fin.cons 0 x : Vec (n+1)) := P.apply_symm_apply _
    rw [map_add, he, map_smul, hax, smul_smul, shift_cons, head_cons, rest_cons, zero_add]
  intro z
  rw [hiff]
  constructor
  · rintro ⟨hx,ht⟩
    refine ⟨_,hx,_,ht,P.injective ?_⟩
    rw [project, div_mul_cancel₀ _ hc, cons_head_rest]
  · rintro ⟨x,hx,t,ht,rfl⟩
    rw [project, rest_cons, head_cons, mul_div_cancel_right₀ _ hc]
    exact ⟨hx,ht⟩

end Removal

end Fibers.Sums
