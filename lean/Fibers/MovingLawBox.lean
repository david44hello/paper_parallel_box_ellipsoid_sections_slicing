-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import LogConcaveEntropy278.Box

@[expose] public section
noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278

namespace Fibers.MovingLaw

variable {n : ℕ}

/-- Lebesgue disintegration in the base-first coordinates of `movingSet`. -/
theorem integral_cons {g : Vec (n+1) → ℝ} (hg : Integrable g) :
    (∫ z, g z) = ∫ x : ℝ, ∫ y : Vec n, g (Fin.cons x y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have h (x : ℝ) (y : Vec n) : e (x,y) = Fin.cons x y := by
    exact Fin.insertNth_zero' x y
  rw [← he.integral_comp' g]
  refine (integral_prod (fun z : ℝ × Vec n => g (e z)) (he.integrable_comp_of_integrable hg)).trans ?_
  simp only [h]

theorem integrable_slice {g : Vec (n+1) → ℝ} (hg : Integrable g) :
    Integrable (fun x : ℝ => ∫ y : Vec n, g (Fin.cons x y)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have h (x : ℝ) (y : Vec n) : e (x,y) = Fin.cons x y := Fin.insertNth_zero' x y
  have hi : Integrable (fun z : ℝ × Vec n => g (e z)) (volume.prod volume) :=
    he.integrable_comp_of_integrable hg
  simpa only [h] using hi.integral_prod_left

/-- Section with center c and coordinate radii r. -/
def box (c r : Vec n) := {y : Vec n | ∀ i, |y i - c i| ≤ r i}

private theorem line_first (c r : ℝ) (hr : 0 ≤ r) :
    (∫ u : ℝ, u * (Icc (c-r) (c+r)).indicator (fun _ => (1:ℝ)) u) = c * (2*r) := by
  simp_rw [← indicator_mul_right _ (fun t : ℝ => t), mul_one]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_id]
  ring

private theorem line_second (c r : ℝ) (hr : 0 ≤ r) :
    (∫ u : ℝ, u * u * (Icc (c-r) (c+r)).indicator (fun _ => (1:ℝ)) u) =
      (r^2 / 3 + c*c) * (2*r) := by
  simp_rw [← indicator_mul_right _ (fun t : ℝ => t * t), mul_one, ← sq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  norm_num
  ring

private theorem line_mass (c r : ℝ) (hr : 0 ≤ r) :
    (∫ u : ℝ, (Icc (c-r) (c+r)).indicator (fun _ => (1:ℝ)) u) = 2*r := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem box_prod (c r : Vec n) (w : ℝ) (g : Fin n → ℝ → ℝ) :
    (∫ y : Vec n, (∏ i, g i (y i)) * (box c r).indicator (fun _ => w) y) =
      (∏ i, ∫ u : ℝ, g i u * (Icc (c i - r i) (c i + r i)).indicator (fun _ => (1:ℝ)) u) * w := by
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
    (fun i u => g i u * (Icc (c i - r i) (c i + r i)).indicator (fun _ => (1:ℝ)) u),
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have iff_mem (i : Fin n) : y i ∈ Icc (c i - r i) (c i + r i) ↔ |y i - c i| ≤ r i := by
    rw [mem_Icc, abs_le]
    constructor <;> rintro ⟨a,d⟩ <;> constructor <;> linarith
  by_cases hy : y ∈ box c r
  · have hm (i : Fin n) := (iff_mem i).mpr (hy i)
    simp only [indicator_of_mem hy, indicator_of_mem (hm _), mul_one]
  · obtain ⟨i,hi⟩ := not_forall.mp hy
    rw [indicator_of_notMem hy, mul_zero, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [indicator_of_notMem (mt (iff_mem i).mp hi), mul_zero]), zero_mul]

variable (c r : Vec n) (w : ℝ) (hr : ∀ i, 0 ≤ r i)
include hr

theorem box_mass :
    (∫ y, (box c r).indicator (fun _ => w) y) = 2^n * (∏ i, r i) * w := by
  simpa only [Finset.prod_const_one, one_mul, line_mass _ _ (hr _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    box_prod c r w (fun _ _ => 1)

theorem box_second (i j : Fin n) :
    (∫ y, y i * y j * (box c r).indicator (fun _ => w) y) =
      ((if i = j then r i ^ 2 / 3 else 0) + c i * c j) * (2^n * (∏ k, r k) * w) := by
  have h := box_prod c r w (fun l u => (if l = i then u else 1) * (if l = j then u else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  have he (l : Fin n) :
      (∫ u : ℝ, (if l = i then u else 1) * (if l = j then u else 1) *
        (Icc (c l - r l) (c l + r l)).indicator (fun _ => (1:ℝ)) u) =
      ((if l = i then (if i = j then r i ^ 2 / 3 + c i * c i else c i) else 1) *
        (if l = j then (if i = j then 1 else c j) else 1)) * (2 * r l) := by
    by_cases hi : l = i
    · subst l
      by_cases hj : i = j
      · subst j
        simpa using line_second (c i) (r i) (hr i)
      · simpa [hj] using line_first (c i) (r i) (hr i)
    by_cases hj : l = j
    · subst l
      simpa [hi, Ne.symm hi] using line_first (c j) (r j) (hr j)
    · simpa [hi, hj] using line_mass (c l) (r l) (hr l)
  simp_rw [he]
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  by_cases hij : i = j <;> simp [hij, mul_assoc]

theorem box_first (i : Fin n) :
    (∫ y, y i * (box c r).indicator (fun _ => w) y) = c i * (2^n * (∏ k, r k) * w) := by
  have h := box_prod c r w (fun j u => if j = i then u else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  have he (j : Fin n) :
      (∫ u : ℝ, (if j = i then u else 1) *
        (Icc (c j - r j) (c j + r j)).indicator (fun _ => (1:ℝ)) u) =
      (if j = i then c i else 1) * (2 * r j) := by
    by_cases hj : j = i
    · subst j
      simpa using line_first (c i) (r i) (hr i)
    · simpa [hj] using line_mass (c j) (r j) (hr j)
  simp_rw [he]
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

end Fibers.MovingLaw
