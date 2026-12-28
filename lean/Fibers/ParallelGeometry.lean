-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.Edges
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Fibers.Edges

/-- Separate the axial slot from the remaining coordinates. -/
def pack (n : ℕ) : (ℝ × Vec n) ≃ₗ[ℝ] Vec (n+1) where
  toEquiv := Fin.consEquiv (fun _ => ℝ)
  map_add' p q := by
    funext i
    cases i using Fin.cases <;> simp [Fin.consEquiv_apply]
  map_smul' a p := by
    funext i
    cases i using Fin.cases <;> simp [Fin.consEquiv_apply]

theorem unpack (z : Vec (n+1)) : (pack n).symm z = (head z, rest z) := rfl

def shear (v : Vec n) : (ℝ × Vec n) ≃ₗ[ℝ] (ℝ × Vec n) where
  toFun p := (p.1, p.1 • v + p.2)
  invFun p := (p.1, p.2 - p.1 • v)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_smul]; abel
  map_smul' r p := by simp [smul_add, mul_smul]

/-- Undo the shear and use Euclidean coordinates to apply the common-edge theorem. -/
def join (v : Vec n) : (ℝ × Euclid n) ≃ₗ[ℝ] Vec (n+1) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (vecMap n).toLinearEquiv).trans
    ((shear v).trans (pack n))

theorem join_apply (v : Vec n) (x : ℝ) (y : Euclid n) :
    join v (x,y) = Fin.cons x (x • v + vecMap n y) := rfl

def straight (K : Set (Vec (n+1))) (v : Vec n) := join v ⁻¹' K

theorem straight_body (hK : Body K) (v : Vec n) : Body (straight K v) := by
  let e := (join v).toContinuousLinearEquiv.toHomeomorph
  refine ⟨e.isCompact_preimage.mpr hK.1, hK.2.1.linear_preimage (join v).toLinearMap, ?_⟩
  change (interior (e ⁻¹' K)).Nonempty
  rw [← e.preimage_interior]
  exact hK.2.2.preimage e.surjective

theorem straight_base (hK : Axial K b V) (v : Vec n) :
    Edges.base (straight K v) = Ioo (-b) b := by
  have he : Prod.fst '' straight K v = head '' K := by
    ext x
    constructor
    · rintro ⟨⟨x,y⟩, h, rfl⟩
      exact ⟨join v (x,y), h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨x,y⟩, rfl⟩ := (join v).surjective z
      exact ⟨(x,y), hz, rfl⟩
  rw [Edges.base, he, hK.projection, interior_Icc]

theorem straight_symm (hK : Symmetric K) (v : Vec n) : Symmetric (straight K v) := by
  intro p
  change join v p ∈ K ↔ join v (-p) ∈ K
  rw [map_neg, ← hK]

/-- In straightened coordinates the specified affine center is a fixed c.
Keep the center in the conclusion so it can be recovered by support values. -/
theorem straight_box {c v : Vec n} {x : ℝ}
    (h : TranslateOf (cube n) (sectionAt K x) (c + x • v)) :
    ∃ a : Fin n → Euclid n, fiber (straight K v) x = box ((vecMap n).symm c) a := by
  obtain ⟨A, hA⟩ := h
  let L := A.trans (vecMap n).symm.toLinearEquiv
  let a (i : Fin n) := L (Pi.basisFun ℝ (Fin n) i)
  have hl (s : Vec n) : L s = ∑ i, s i • a i := by
    have ht := congrArg L ((Pi.basisFun ℝ (Fin n)).sum_repr s)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, a] using ht.symm
  refine ⟨a, ?_⟩
  ext y
  change x • v + vecMap n y ∈ sectionAt K x ↔ _
  rw [hA, mem_image, mem_box]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← hl]
  change c + x • v + A s = x • v + vecMap n y ↔
    (vecMap n).symm c + (vecMap n).symm (A s) = y
  rw [← map_add, ContinuousLinearEquiv.symm_apply_eq, add_comm c (x • v), add_assoc,
    add_right_inj]

theorem dense_straight (hK : Axial K b V) {c v : Vec n}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-b) b), TranslateOf (cube n) (sectionAt K x) (c + x • v)) :
    DenseBoxes (Fin n) (straight K v) := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict h)
  unfold DenseBoxes
  rw [straight_base hK]
  intro x hx
  refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hx, hd x⟩)
  rintro t ⟨ht, hbox⟩
  exact ⟨ht, _, straight_box (hbox ht)⟩

variable {D : Set (ℝ × Euclid n)}

theorem support_flip (hs : Symmetric D) (x : ℝ) (u : Euclid n →ₗ[ℝ] ℝ) :
    support (fiber D (-x)) u = support (fiber D x) (-u) := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-y, ?_, by simp⟩
    have hm := (hs (-x,y)).mp hy
    simpa [fiber] using hm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, (hs (x,y)).mp hy, by simp⟩

theorem width_even (hs : Symmetric D) (x : ℝ) :
    halfWidth (fiber D |x|) = halfWidth (fiber D x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx]
  funext u
  rw [halfWidth, halfWidth, support_flip hs, support_flip hs, neg_neg, add_comm]

/-- Continuity propagates the a.e. center to every interior parameter. Symmetry
at the middle fiber then eliminates the constant intercept. -/
theorem center_zero (hK : Axial K b V) {c v : Vec n}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-b) b), TranslateOf (cube n) (sectionAt K x) (c + x • v))
    (u : Euclid n →ₗ[ℝ] ℝ) (x : ℝ) (hx : x ∈ Ioo (-b) b) :
    centerCoord (fiber (straight K v) x) u = 0 := by
  let D := straight K v
  have hb := straight_body hK.body v
  have hc (w : Euclid n →ₗ[ℝ] ℝ) :
      ContinuousOn (fun t => support (fiber D t) w) (Ioo (-b) b) := by
    rw [← straight_base hK v]
    exact (concave_support hb.2.1 hb.1 w).continuousOn isOpen_interior
  have hae : (fun t => centerCoord (fiber D t) u) =ᵐ[volume.restrict (Ioo (-b) b)]
      (fun _ => u ((vecMap n).symm c)) := by
    filter_upwards [h] with t ht
    obtain ⟨a, ha⟩ := straight_box ht
    exact (congrArg (fun s => centerCoord s u) ha).trans (centerCoord_box _ _ _)
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
    (((hc u).sub (hc (-u))).div_const 2) continuousOn_const
  have h0 : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hK.pos, hK.pos⟩
  have hf := support_flip (straight_symm hK.symmetric v) 0 u
  rw [neg_zero] at hf
  calc
    _ = centerCoord (fiber D 0) u := (he hx).trans (he h0).symm
    _ = 0 := by unfold D; rw [centerCoord, hf, sub_self, zero_div]

end Fibers.Parallel
