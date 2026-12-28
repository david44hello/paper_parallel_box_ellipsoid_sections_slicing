-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawCov
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

/-- The determinant contribution from scaling the individual blocks. -/
def widthDet (p : Profile d) (f : ℝ → Vec m) (dims : Fin m → ℕ) :=
  ∏ i, (p.avg 0 (fun t => f t i ^ 2)) ^ dims i

def tag (dims : Fin m → ℕ) : Slots dims → Fin (m+1)
  | none => 0
  | some ij => ij.1.succ

theorem onto (h : ∀ i, 0 < dims i) : Function.Surjective (tag dims) := by
  intro x
  cases x using Fin.cases with
  | zero => exact ⟨none, rfl⟩
  | succ i => exact ⟨some ⟨i, ⟨0,h i⟩⟩, rfl⟩

def axialSlot (dims : Fin m → ℕ) : Fin 1 ≃ {a // tag dims a = 0} :=
  Equiv.ofBijective (fun _ => ⟨none, rfl⟩) (by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    rintro ⟨a,ha⟩
    cases a with
    | none => exact ⟨0, rfl⟩
    | some ij => exact (Fin.succ_ne_zero _ ha).elim)

def factorSlots (dims : Fin m → ℕ) (i : Fin m) :
    Fin (dims i) ≃ {a // tag dims a = i.succ} :=
  Equiv.ofBijective (fun j => ⟨some ⟨i,j⟩, rfl⟩) (by
    constructor
    · intro a b h
      have he : (⟨i,a⟩ : Σ i, Fin (dims i)) = ⟨i,b⟩ := Option.some.inj (congrArg Subtype.val h)
      simpa using he
    · rintro ⟨a,ha⟩
      cases a with
      | none => exact (Fin.succ_ne_zero i ha.symm).elim
      | some ij =>
        obtain ⟨k,j⟩ := ij
        have e : k = i := Fin.succ_injective _ ha
        subst k
        exact ⟨j, rfl⟩)

namespace Input
variable (H : Input p f dims) (R : Factors ρ) (e : Slots dims ≃ Fin N)
include H R

theorem triangular : (C p f ρ e).BlockTriangular (tag dims) := by
  intro a b h
  cases a with
  | none => exact (not_lt_of_ge (Fin.zero_le _) h).elim
  | some ij =>
    cases b with
    | none => exact H.cov_cross_axis R e ij.1 ij.2
    | some lk =>
      have hne : ij.1 ≠ lk.1 := by
        intro he
        exact h.ne (congrArg Fin.succ he.symm)
      exact H.cov_cross R e _ _ hne ij.2 lk.2

theorem det_axis : ((C p f ρ e).toSquareBlock (tag dims) 0).det =
    p.avg 0 (fun t => t^2) := by
  rw [← Matrix.det_submatrix_equiv_self (axialSlot dims), Matrix.det_fin_one]
  exact H.cov_axis R e

theorem det_factor (i : Fin m) :
    ((C p f ρ e).toSquareBlock (tag dims) i.succ).det =
      (p.avg 0 (fun t => f t i ^ 2)) ^ dims i * (Affine.cov (ρ i)).det := by
  rw [← Matrix.det_submatrix_equiv_self (factorSlots dims i)]
  have he : ((C p f ρ e).toSquareBlock (tag dims) i.succ).submatrix
      (factorSlots dims i) (factorSlots dims i) =
      p.avg 0 (fun t => f t i ^ 2) • Affine.cov (ρ i) := by
    ext j k
    exact H.cov_block R e i j k
  rw [he, Matrix.det_smul, Fintype.card_fin]

theorem determinant :
    (Affine.cov (productDensity p.L p.V f dims ρ e)).det =
    p.avg 0 (fun t => t^2) * widthDet p f dims * ∏ i, (Affine.cov (ρ i)).det := by
  rw [← Matrix.det_submatrix_equiv_self e]
  change (C p f ρ e).det = _
  rw [(H.triangular R e).det, Finset.image_univ_of_surjective (onto H.scales.dimensions),
    Fin.prod_univ_succ, H.det_axis R e]
  simp_rw [H.det_factor R e, Finset.prod_mul_distrib, ← mul_assoc]
  rfl

omit R in
theorem avg_width_pos (i : Fin m) : 0 < p.avg 0 (fun t => f t i ^ 2) :=
  H.avg_pos (H.widthInt i) fun t ht _ => pow_pos ((H.scales.widths i).2.1 t ht) _

omit R in
theorem avg_sq_pos : 0 < p.avg 0 (fun t => t ^ 2) :=
  H.avg_pos H.second fun _ _ ht => sq_pos_of_ne_zero ht

omit R in
theorem widthDet_pos : 0 < widthDet p f dims :=
  Finset.prod_pos fun i _ => pow_pos (H.avg_width_pos i) _

theorem finite : FiniteLaw (productDensity p.L p.V f dims ρ e) := by
  have hl := (H.product_entropy R e).1
  have hm := H.second_moments R e
  refine ⟨hl, hm, (cov_psd hl hm).posDef_iff_det_ne_zero.mpr ?_⟩
  rw [H.determinant R e]
  exact (mul_pos (mul_pos H.avg_sq_pos H.widthDet_pos)
    (Finset.prod_pos fun i _ => (R i).1.2.2.det_pos)).ne'

end Input

end Fibers.BlocksLaw
