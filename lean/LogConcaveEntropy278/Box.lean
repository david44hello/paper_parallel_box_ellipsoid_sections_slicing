-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Affine
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LogConcaveEntropy278.Cube

open LogConcaveEntropy278.Affine

variable {n k : ℕ}

theorem integral_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, (Icc (-a) a).indicator (fun _ => c) y) = 2 * max a 0 * c := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  by_cases ha : 0 ≤ a
  · rw [Real.volume_real_Icc_of_le (by linarith), max_eq_left ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [Icc_eq_empty (by linarith), measureReal_empty, max_eq_right ha'.le]
    ring

theorem integral_mul_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, y * (Icc (-a) a).indicator (fun _ => c) y) = 0 := by
  set h : ℝ → ℝ := fun y => y * (Icc (-a) a).indicator (fun _ => c) y
  have hodd : ∀ y : ℝ, h (-y) = -h y := by
    intro y
    dsimp only [h]
    by_cases hy : y ∈ Icc (-a) a
    · have hny : -y ∈ Icc (-a) a := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp [indicator, hy, hny]
    · have hny : -y ∉ Icc (-a) a := fun h' => hy ⟨by linarith [h'.2], by linarith [h'.1]⟩
      simp [indicator, hy, hny]
  have hrefl : (∫ y : ℝ, h (-y)) = ∫ y : ℝ, h y :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding h
  have hneg : (∫ y : ℝ, h (-y)) = -(∫ y : ℝ, h y) := by
    simp_rw [hodd, integral_neg]
  linarith

theorem integral_sq_mul_indicator_Icc_const (a c : ℝ) :
    (∫ y : ℝ, (y * y) * (Icc (-a) a).indicator (fun _ => c) y) =
      (2 * (max a 0) ^ 3 / 3) * c := by
  have heq : (fun y : ℝ => (y * y) * (Icc (-a) a).indicator (fun _ => c) y) =
      (Icc (-a) a).indicator (fun y => y ^ 2 * c) := by
    ext y
    by_cases hy : y ∈ Icc (-a) a <;> simp [indicator, hy, sq]
  rw [heq, integral_indicator measurableSet_Icc]
  by_cases ha : 0 ≤ a
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_mul_const, integral_pow, max_eq_left ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [Icc_eq_empty (by linarith), setIntegral_empty, max_eq_right ha'.le]
    ring


def box (k : ℕ) (r : ℝ) : Set (Vec k) := {y | ∀ i, |y i| ≤ r}

theorem box_prod (r c : ℝ) (g : Fin k → ℝ → ℝ) :
    (∫ y : Vec k, (∏ i, g i (y i)) * (box k r).indicator (fun _ => c) y) =
      (∏ i, ∫ u : ℝ, g i u * (Icc (-r) r).indicator (fun _ => (1:ℝ)) u) * c := by
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i u => g i u * (Icc (-r) r).indicator (fun _ => (1:ℝ)) u), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : y ∈ box k r
  · have hm (i : Fin k) : y i ∈ Icc (-r) r := abs_le.mp (hy i)
    simp only [indicator_of_mem hy, indicator_of_mem (hm _), mul_one]
  · obtain ⟨i,hi⟩ := not_forall.mp hy
    have hm : y i ∉ Icc (-r) r := mt abs_le.mpr hi
    rw [indicator_of_notMem hy, mul_zero, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [indicator_of_notMem hm, mul_zero]), zero_mul]

theorem box_mass (k : ℕ) (r c : ℝ) :
    (∫ y : Vec k, (box k r).indicator (fun _ => c) y) = (2 * max r 0)^k * c := by
  simpa only [Finset.prod_const_one, one_mul, integral_indicator_Icc_const, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    box_prod (k := k) r c (fun _ _ => 1)

theorem box_first (r c : ℝ) (i : Fin k) :
    (∫ y : Vec k, y i * (box k r).indicator (fun _ => c) y) = 0 := by
  have h := box_prod r c (fun j u => if j = i then u else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h, Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [integral_mul_indicator_Icc_const]), zero_mul]

theorem box_second (r c : ℝ) (i j : Fin k) :
    (∫ y : Vec k, y i * y j * (box k r).indicator (fun _ => c) y) =
      (if i = j then r^2 / 3 else 0) * ((2 * max r 0)^k * c) := by
  have h := box_prod r c (fun l u => (if l = i then u else 1) * (if l = j then u else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    have he (l : Fin k) :
        (∫ u : ℝ, (if l = i then u else 1) * (if l = i then u else 1) *
          (Icc (-r) r).indicator (fun _ => (1:ℝ)) u) =
          (if l = i then r^2 / 3 else 1) * (2 * max r 0) := by
      by_cases hl : l = i
      · simp only [hl, ite_true, integral_sq_mul_indicator_Icc_const]
        rcases le_total 0 r with hr | hr
        · rw [max_eq_left hr]
          ring
        · simp [max_eq_right hr]
      · simp only [ite_eq_right hl, one_mul, integral_indicator_Icc_const, mul_one]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp only [Fintype.prod_ite_eq', Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ite_true, mul_assoc]
  · rw [ite_eq_right hij, zero_mul, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hij, integral_mul_indicator_Icc_const]), zero_mul]


/-- A signed half-width. Negative values give empty sections in positive dimension. -/
def roof (f : Vec n → ℝ) (M : ℝ) (k : ℕ) (x : Vec n) : ℝ :=
  if 0 < f x then 1 - (Real.log M - Real.log (f x)) / (k : ℝ) else -1

def region (r : Vec n → ℝ) (k : ℕ) : Set (Vec n × Vec k) := {z | z.2 ∈ box k (r z.1)}

def weight (r : Vec n → ℝ) (k : ℕ) (x : Vec n) : ℝ := (max (r x) 0) ^ k

def mass (r : Vec n → ℝ) (k : ℕ) : ℝ := ∫ x, weight r k x

def horizontal (r : Vec n → ℝ) (k : ℕ) (x : Vec n) : ℝ := weight r k x / mass r k

def widthSq (r : Vec n → ℝ) (k : ℕ) : ℝ :=
  ∫ x, (max (r x) 0) ^ 2 * horizontal r k x

def joint (r : Vec n → ℝ) (k : ℕ) : Vec n × Vec k → ℝ :=
  uniform (volume.prod volume) (region r k)

end LogConcaveEntropy278.Cube
