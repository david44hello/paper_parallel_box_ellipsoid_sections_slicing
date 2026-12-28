-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterMoments

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

open Matrix
namespace Data
variable (d : Data n) (a η : Vec n)

def cross (i : Fin n) := a i*d.Q + η i*d.U
def second (i j : Fin n) :=
  a i * a j * d.Q + (a i * η j + a j * η i) * d.U + η i * η j * d.T +
    (if i = j then d.A i / 3 else 0)
def baseMat : Matrix Unit Unit ℝ := of fun _ _ => d.Q
def col : Matrix (Fin n) Unit ℝ := replicateCol Unit (d.cross a η)
def row : Matrix Unit (Fin n) ℝ := replicateRow Unit (d.cross a η)
def lower : Mat n := of (d.second a η)
def blocks := fromBlocks d.baseMat (d.row a η) (d.col a η) (d.lower a η)
def diagA : Mat n := diagonal fun i => d.A i / 3
def schur : Mat n := d.diagA + of (fun i j => d.r * η i * η j)

theorem complement [Invertible d.baseMat] :
    d.lower a η - d.col a η * ⅟d.baseMat * d.row a η = d.schur η := by
  have h : (⅟d.baseMat) () () * d.Q = 1 := by
    have e := congrArg (fun M : Matrix Unit Unit ℝ => M () ()) (invOf_mul_self d.baseMat)
    simpa [Matrix.mul_apply, baseMat] using e
  have hv := (eq_div_iff d.Q_pos.ne').mpr h
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, lower, col, row,
    replicateCol_apply, replicateRow_apply, of_apply, schur, diagA, diagonal_apply,
    Matrix.add_apply, second, cross, r]
  change _ - (_ * (⅟d.baseMat) () () * _) = _
  rw [hv]
  have := d.Q_pos
  field_simp
  ring

theorem det_schur :
    (d.schur η).det = ((∏ i, d.A i) / 3^n) * (1 + 3*d.r*d.B η) := by
  let u : Vec n := fun i => 3*d.r*η i / d.A i
  have h : d.schur η = d.diagA * (1 + replicateCol Unit u * replicateRow Unit η) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    unfold schur
    congr 1
    ext i j
    rw [diagA, diagonal_mul]
    simp [Matrix.mul_apply, u]
    have := d.A_pos i
    field_simp
  rw [h, det_mul, det_one_add_replicateCol_mul_replicateRow, diagA, det_diagonal,
    Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, B, dotProduct, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold u
  ring

theorem det_blocks :
    (d.blocks a η).det = d.Q * (((∏ i, d.A i) / 3^n) * (1 + 3*d.r*d.B η)) := by
  let := Matrix.invertibleOfIsUnitDet d.baseMat
    (by rw [det_unique]; exact isUnit_iff_ne_zero.mpr d.Q_pos.ne')
  rw [blocks, det_fromBlocks₁₁, complement, det_schur, det_unique]
  rfl

theorem B_nonneg : 0 ≤ d.B η :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (d.A_pos i).le

theorem det_pos : 0 < (d.blocks a η).det := by
  rw [det_blocks]
  exact mul_pos d.Q_pos (mul_pos (div_pos (Finset.prod_pos (fun i _ => d.A_pos i))
    (by positivity)) (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg (by norm_num) d.r_nonneg) (d.B_nonneg η))))

theorem R_le (hη : ∀ i, |η i| ≤ d.b i) : d.R η ≤ d.R d.b := by
  have hB : d.B η ≤ d.B d.b := Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (sq_le_sq.mpr ((hη i).trans (le_abs_self _))) (d.A_pos i).le
  have := d.r_nonneg
  have := d.Q_pos
  have hp : 0 < ∏ i, d.A i := Finset.prod_pos fun i _ => d.A_pos i
  unfold R
  gcongr

theorem R_lt (ht : 0 < d.t) (hη : ∀ i, |η i| ≤ d.b i)
    {i : Fin n} (hi : |η i| < d.b i) : d.R η < d.R d.b := by
  have hB : d.B η < d.B d.b := Finset.sum_lt_sum
    (fun j _ => div_le_div_of_nonneg_right
      (sq_le_sq.mpr ((hη j).trans (le_abs_self _))) (d.A_pos j).le)
    ⟨i, Finset.mem_univ _, div_lt_div_of_pos_right
      (sq_lt_sq.mpr (hi.trans_le (le_abs_self _))) (d.A_pos i)⟩
  have := d.r_pos ht
  have := d.Q_pos
  have := d.p_pos
  have hp : 0 < ∏ i, d.A i := Finset.prod_pos fun i _ => d.A_pos i
  unfold R
  gcongr

end Data

end Fibers.BendCenter
