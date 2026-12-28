-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeProduct

@[expose] public section
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.Zonotope

variable {d m n : ℕ} {S : Set (Vec m)} {T : Set (Vec n)}

/-- A projection which can exchange the two components of any pair of cube
points must be a coordinate projection. Compare two corners differing only
in the j-th coordinate. -/
private theorem diagonal_projection (P : Vec d →ₗ[ℝ] Vec d)
    (hp : ∀ x, P (P x) = P x)
    (hc : ∀ x ∈ cube d, ∀ y ∈ cube d, x + P (y-x) ∈ cube d) :
    ∃ A : Set (Fin d), ∀ x i, P x i = if i ∈ A then x i else 0 := by
  let b := Pi.basisFun ℝ (Fin d)
  have hoff (i j : Fin d) (hij : i ≠ j) : P (b j) i = 0 := by
    let x : Vec d := fun _ => 1
    let y := x - b j
    have hx : x ∈ cube d := fun _ => by simp [x]
    have hy : y ∈ cube d := by
      intro k
      by_cases h : k = j
      · subst k
        simp [y,x,b,Pi.basisFun_apply]
      simp [y,x,b,Pi.basisFun_apply,Pi.single_eq_of_ne h]
    have hu := (abs_le.mp (hc x hx y hy i)).2
    have hl := (abs_le.mp (hc y hy x hx i)).2
    rw [show y-x = -(b j) by unfold y; abel, map_neg, Pi.add_apply, Pi.neg_apply] at hu
    rw [show x-y = b j by unfold y; abel, Pi.add_apply] at hl
    have hyi : y i = x i := by simp [y,b,Pi.basisFun_apply,Pi.single_eq_of_ne hij]
    rw [hyi] at hl
    change 1 + -P (b j) i ≤ 1 at hu
    change 1 + P (b j) i ≤ 1 at hl
    linarith
  have diag (x : Vec d) (i : Fin d) : P x i = x i * P (b i) i := by
    have he := congrArg (fun z => P z i) (b.sum_repr x)
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at he
    rw [← he,Finset.sum_eq_single i]
    · simp [b]
    · intro j _ hji
      rw [hoff i j (Ne.symm hji),mul_zero]
    · simp
  refine ⟨{i | P (b i) i ≠ 0},fun x i => ?_⟩
  split
  · next hi =>
      apply mul_right_cancel₀ (show P (b i) i ≠ 0 from hi)
      rw [← diag, ← diag, hp]
  · next hi =>
      have h0 : P (b i) i = 0 := not_not.mp hi
      rw [diag, h0, mul_zero]

/-- A product linearly equivalent to a cube has a parallelepiped as its first
factor. No regularity of either factor is assumed. -/
theorem box_factor (L : Vec d ≃ₗ[ℝ] (Vec m × Vec n))
    (he : L '' cube d = S ×ˢ T) : CenteredBox S := by
  let B : Vec m →ₗ[ℝ] Vec d := L.symm.toLinearMap.comp (LinearMap.inl ℝ _ _)
  let P := B.comp ((LinearMap.fst ℝ _ _).comp L.toLinearMap)
  have hB (s : Vec m) : L (B s) = (s,0) := L.apply_symm_apply _
  have hP (z : Vec d) : L (P z) = ((L z).1,0) := hB _
  have hm (z : Vec d) : z ∈ cube d ↔ L z ∈ S ×ˢ T := by
    rw [← he,L.injective.mem_set_image]
  have hp (z : Vec d) : P (P z) = P z := by apply L.injective; rw [hP,hP]
  have hc (x : Vec d) (hx : x ∈ cube d) (y : Vec d) (hy : y ∈ cube d) :
      x + P (y-x) ∈ cube d := by
    rw [hm,map_add,hP,map_sub]
    simpa only [mem_prod,Prod.fst_add,Prod.snd_add,Prod.fst_sub,add_zero,add_sub_cancel]
      using And.intro ((hm y).mp hy).1 ((hm x).mp hx).2
  obtain ⟨A,hA⟩ := diagonal_projection P hp hc
  have hfix (s : Vec m) : P (B s) = B s := by apply L.injective; rw [hP,hB]
  have ho (s : Vec m) (i : Fin d) (hi : i ∉ A) : B s i = 0 := by
    have hh := hA (B s) i
    rwa [hfix,ite_eq_right hi] at hh
  let R : Vec m →ₗ[ℝ] (A → ℝ) := (LinearMap.funLeft ℝ ℝ ((↑) : A → Fin d)).comp B
  have hi : Function.Injective R := by
    intro s t h
    have hb : B s = B t := by
      ext i
      by_cases hi : i ∈ A
      · exact congrFun h ⟨i,hi⟩
      rw [ho s i hi,ho t i hi]
    simpa only [hB,Prod.mk.injEq,and_true] using congrArg L hb
  have hs : Function.Surjective R := by
    intro f
    let z : Vec d := fun i => if h : i ∈ A then f ⟨i,h⟩ else 0
    refine ⟨(L z).1,?_⟩
    funext i
    change P z i.val = _
    rw [hA,ite_eq_left i.property]
    simp [z]
  let C := LinearEquiv.ofBijective R ⟨hi,hs⟩
  let e : Fin m ≃ A := Fintype.equivOfCardEq (by simpa [Vec] using C.finrank_eq)
  let D := C.trans (LinearEquiv.funCongrLeft ℝ ℝ e)
  have h0 : (0 : Vec n) ∈ T := by
    have hh := (hm 0).mp (by simp [cube])
    rw [map_zero] at hh
    exact hh.2
  refine ⟨D.symm,?_⟩
  ext s
  have hs' : s ∈ D.symm '' cube m ↔ D s ∈ cube m := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    exact fun h => ⟨_,h,D.symm_apply_apply _⟩
  rw [hs']
  constructor
  · intro h i
    have hh : B s ∈ cube d := (hm _).mpr (by rw [hB]; exact ⟨h,h0⟩)
    exact hh (e i)
  · intro h
    have hh : B s ∈ cube d := by
      intro i
      by_cases ha : i ∈ A
      · obtain ⟨j,hj⟩ := e.surjective ⟨i,ha⟩
        have hu : |B s (e j)| ≤ 1 := h j
        rwa [hj] at hu
      simp [ho s i ha]
    have hh' := (hm _).mp hh
    rw [hB] at hh'
    exact hh'.1

theorem pack_box_iff (e : (Fin m ⊕ Fin n) ≃ Fin d) :
    CenteredBox (pack e '' (S ×ˢ T)) ↔ CenteredBox S ∧ CenteredBox T := by
  refine ⟨?_,fun h => pack_box e h.1 h.2⟩
  rintro ⟨A,hA⟩
  let L := A.trans (pack e).symm
  have he : L '' cube d = S ×ˢ T := by
    change (fun x => (pack e).symm (A x)) '' cube d = _
    rw [← image_image (pack e).symm A (cube d),← hA,image_image]
    simp
  refine ⟨box_factor L he,box_factor (T := S) (L.trans (LinearEquiv.prodComm ℝ _ _)) ?_⟩
  change (fun x => Prod.swap (L x)) '' cube d = _
  rw [← image_image Prod.swap L (cube d),he]
  ext z
  simp

end Fibers.Zonotope
