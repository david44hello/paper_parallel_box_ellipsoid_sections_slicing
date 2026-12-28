-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

def box (m w : Vec n) := {y : Vec n | ∀ i, |y i - m i| ≤ w i}

theorem in_box (m w y : Vec n) :
    y ∈ box m w ↔ ∀ i, y i ∈ Icc (m i-w i) (m i+w i) := by
  unfold box
  simp only [mem_ofPred_eq, abs_le, mem_Icc]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem box_prod (m w : Vec n) (hw : ∀ i, 0 ≤ w i) (f : Fin n → ℝ → ℝ) :
    (∫ y : Vec n, (box m w).indicator (fun u => ∏ i, f i (u i)) y) =
      ∏ i, ∫ x in (m i-w i)..(m i+w i), f i x := by
  let g (i : Fin n) := (Icc (m i-w i) (m i+w i)).indicator (f i)
  have e (y : Vec n) : (box m w).indicator (fun u => ∏ i, f i (u i)) y =
      ∏ i, g i (y i) := by
    by_cases h : y ∈ box m w
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem ((in_box m w y).mp h i) _).symm)
    rw [indicator_of_notMem h]
    rw [in_box] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) g]
  apply Finset.prod_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (by linarith [hw i]), ← integral_Icc_eq_integral_Ioc]
  exact integral_indicator measurableSet_Icc

def boxInt (m w : Vec n) (f : Vec n → ℝ) := ∫ y, (box m w).indicator f y
def boxVol (w : Vec n) := ∏ i, 2 * w i

theorem box_one (m w : Vec n) (hw : ∀ i, 0 ≤ w i) :
    boxInt m w (fun _ => 1) = boxVol w := by
  have e := box_prod m w hw (fun _ _ => 1)
  simp only [Finset.prod_const_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at e
  apply e.trans
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem box_linear (m w : Vec n) (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    boxInt m w (fun y => y i) = boxVol w * m i := by
  have e := box_prod m w hw (fun k x => if k = i then x else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
  apply e.trans
  have h (k : Fin n) : (∫ x in (m k-w k)..(m k+w k), if k = i then x else (1:ℝ)) =
      (2*w k) * (if k = i then m k else 1) := by
    by_cases hk : k = i
    · simp only [hk, ite_true, integral_id]; ring
    · simp [hk]; ring
  simp_rw [h]
  simp only [boxVol, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem box_square (m w : Vec n) (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    boxInt m w (fun y => y i * y i) = boxVol w * (m i * m i + w i ^ 2 / 3) := by
  have e := box_prod m w hw (fun k x => if k = i then x^2 else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
  simp_rw [← sq]
  apply e.trans
  have h (k : Fin n) : (∫ x in (m k-w k)..(m k+w k), if k = i then x^2 else (1:ℝ)) =
      (2*w k) * (if k = i then m k ^ 2 + w k ^ 2 / 3 else 1) := by
    by_cases hk : k = i
    · simp only [hk, ite_true, integral_pow]; push_cast; ring
    · simp [hk]; ring
  simp_rw [h]
  simp only [boxVol, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem box_quadratic (m w : Vec n) (hw : ∀ i, 0 ≤ w i) (i j : Fin n) :
    boxInt m w (fun y => y i * y j) =
      boxVol w * (m i * m j + if i = j then w i ^ 2 / 3 else 0) := by
  by_cases hij : i = j
  · subst j
    simpa using box_square m w hw i
  let f (k : Fin n) (x : ℝ) := (if k = i then x else 1) * (if k = j then x else 1)
  have e := box_prod m w hw f
  have ep (y : Vec n) : (∏ k, f k (y k)) = y i * y j := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [ep] at e
  apply e.trans
  have h (k : Fin n) : (∫ x in (m k-w k)..(m k+w k), f k x) = (2*w k)*f k (m k) := by
    by_cases hi : k = i
    · subst k; simp [f, hij, integral_id]; ring
    by_cases hj : k = j
    · subst k; simp [f, Ne.symm hij, integral_id]; ring
    simp [f,hi,hj]; ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ep, ite_eq_right hij, add_zero]
  rfl

end Fibers.BendCenter
