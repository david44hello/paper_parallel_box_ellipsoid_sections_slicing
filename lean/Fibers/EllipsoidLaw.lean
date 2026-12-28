-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock
variable {A : ℝ → Frame n}

def Z (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) := ∫ z, raw K b V z

def density (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) := Fibers.normalize (raw K b V)

theorem density_apply (z : Vec (n+1)) : density K b V z = raw K b V z / Z K b V := rfl

theorem reg (hk : Axial K b V) (hs : Sliced K b A) : (profile A b V).Regular :=
  regular hk.dimension hk.pos hk.body.2.1 hs hk.weight

theorem comparison (hk : Axial K b V) (hs : Sliced K b A) : (profile A b V).Comparison :=
  (concave_radii n _ (reg hk hs) (radial hk.body.2.1 hs hk.weight)).2

theorem int_raw (hk : Axial K b V) : Integrable (raw K b V) :=
  (integrable_indicator_iff (ms_strip hk.body.1 b)).mpr (raw_int hk.body.1 hk.pos hk.weight)

theorem normalizer (hk : Axial K b V) (hs : Sliced K b A) :
    Z K b V = 2 * volume.real (ball n) * (profile A b V).mass 0 := by
  have he := raw_formula (V := V) hk.dimension hs (f := fun _ => 1) (g := fun _ => 1)
    (by simpa using int_raw hk) (fun x _ => by simpa using (disk_law hk.dimension (A |x|)).mass)
  simp only [one_mul, mul_one] at he
  exact he

theorem Z_pos (hk : Axial K b V) (hs : Sliced K b A) : 0 < Z K b V := by
  rw [normalizer hk hs]
  exact mul_pos (mul_pos (by norm_num) (vol_pos hk.dimension)) (mass_pos (reg hk hs) (reg hk hs).interval)

/-- Normalization cancels the common factor twice the unit ball volume. -/
theorem expectation (hk : Axial K b V) (hs : Sliced K b A)
    {f : Vec (n+1) → ℝ} {g : ℝ → ℝ}
    (hf : Integrable (fun z => f z * raw K b V z))
    (hg : ∀ x : ℝ, |x| < b →
      (∫ y, f (Fin.cons x y) * Fibers.uniform (disk (A |x|)) y) = g |x|) :
    (∫ z, f z * density K b V z) = (profile A b V).avg 0 g := by
  simp_rw [density_apply, ← mul_div_assoc]
  rw [integral_div, raw_formula hk.dimension hs hf hg, normalizer hk hs,
    mul_div_mul_left _ _ (mul_pos two_pos (vol_pos hk.dimension)).ne']
  rfl

theorem cost (hk : Axial K b V) (hs : Sliced K b A) :
    (∫ z, potential V z * density K b V z) = (profile A b V).avg 0 V := by
  apply expectation hk hs (int_cost hk.body.1 hk.pos hk.weight)
  intro x hx
  simp only [potential, head, Fin.cons_zero, integral_const_mul, (disk_law hk.dimension _).mass, mul_one]

theorem log_density (hk : Axial K b V) (hs : Sliced K b A) :
    (fun z => density K b V z * Real.log (density K b V z)) =
    fun z => -(potential V z * density K b V z) - density K b V z * Real.log (Z K b V) := by
  funext z
  by_cases hz : z ∈ strip K b
  · rw [density_apply, raw, indicator_of_mem hz, Real.log_div (Real.exp_pos _).ne'
      (Z_pos hk hs).ne', Real.log_exp]
    ring
  · simp [density_apply, raw, hz]

theorem int_density (hk : Axial K b V) : Integrable (density K b V) :=
  (int_raw hk).div_const (Z K b V)

theorem int_potential (hk : Axial K b V) :
    Integrable (fun z => potential V z * density K b V z) := by
  simp_rw [density_apply, ← mul_div_assoc]
  exact (int_cost hk.body.1 hk.pos hk.weight).div_const _

theorem law (hk : Axial K b V) (hs : Sliced K b A) : Law volume (density K b V) := by
  refine ⟨fun z => div_nonneg (show 0 ≤ raw K b V z from
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z) (Z_pos hk hs).le, int_density hk, ?_, ?_⟩
  · simp_rw [density_apply]
    rw [integral_div]
    exact div_self (Z_pos hk hs).ne'
  · rw [log_density hk hs]
    exact (int_potential hk).neg.sub ((int_density hk).mul_const _)

theorem joint_entropy (hk : Axial K b V) (hs : Sliced K b A) :
    entropy volume (density K b V) = Real.log (Z K b V) + (profile A b V).avg 0 V := by
  have hi : Integrable (fun z => -(potential V z * density K b V z)) volume :=
    (int_potential hk).neg
  have hj : Integrable (fun z => density K b V z * Real.log (Z K b V)) volume :=
    (int_density hk).mul_const _
  rw [entropy, log_density hk hs, integral_sub hi hj, integral_neg, cost hk hs, integral_mul_const, (law hk hs).mass]
  ring

theorem finite_moments (hk : Axial K b V) : Affine.FiniteSecondMoments (density K b V) := by
  intro i
  simp_rw [density_apply, ← mul_div_assoc]
  exact (int_mul hk.body.1 hk.pos hk.weight (f := fun z => z i ^ 2) (by fun_prop)).div_const _

theorem joint_mean (hk : Axial K b V) : Affine.mean (density K b V) = 0 := by
  have he (z : Vec (n+1)) : density K b V (-z) = density K b V z := by
    have hm : -z ∈ strip K b ↔ z ∈ strip K b := by
      simp [strip, head, ← hk.symmetric z]
    simp only [density_apply, raw, Set.indicator, hm, potential, head, Pi.neg_apply, abs_neg]
  funext i
  have hn := integral_neg_eq_self (fun z => z i * density K b V z) volume
  simp only [Pi.neg_apply, he, neg_mul, integral_neg] at hn
  change (∫ z, z i * density K b V z) = 0
  linarith

theorem covariance (hk : Axial K b V) (hs : Sliced K b A)
    (i j : Fin (n+1)) (g : ℝ → ℝ) (hg : ∀ x : ℝ, |x| < b →
      (∫ y, (Fin.cons x y : Vec (n+1)) i * (Fin.cons x y : Vec (n+1)) j *
        Fibers.uniform (disk (A |x|)) y) = g |x|) :
    Affine.cov (density K b V) i j = (profile A b V).avg 0 g := by
  simp only [Affine.cov, Matrix.of_apply, joint_mean hk, sub_zero]
  exact expectation hk hs (int_mul hk.body.1 hk.pos hk.weight (by fun_prop)) hg

theorem cov_head (hk : Axial K b V) (hs : Sliced K b A) :
    Affine.cov (density K b V) 0 0 = (profile A b V).avg 0 (fun t => t^2) := by
  apply covariance hk hs
  intro x _
  simp [integral_const_mul, (disk_law hk.dimension _).mass, sq_abs, ← sq]

theorem cov_mixed (hk : Axial K b V) (hs : Sliced K b A) (i : Fin n) :
    Affine.cov (density K b V) 0 i.succ = 0 := by
  have he : (profile A b V).avg 0 (fun _ => 0) = 0 := by simp [Profile.avg]
  refine (covariance hk hs 0 i.succ (fun _ => 0) ?_).trans he
  intro x _
  have hm : (∫ y, y i * Fibers.uniform (disk (A |x|)) y) = 0 :=
    congrFun (disk_mean hk.dimension (A |x|)) i
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, integral_const_mul, hm, mul_zero]

theorem cov_tail (hk : Axial K b V) (hs : Sliced K b A) (i j : Fin n) :
    Affine.cov (density K b V) i.succ j.succ =
      (((n:ℝ)+2)⁻¹ • (profile A b V).A 0) i j := by
  rw [covariance hk hs i.succ j.succ (fun t => ((n:ℝ)+2)⁻¹ * shape (A t) i j)
    (by intro x _; simpa only [Fin.cons_succ] using disk_second hk.dimension (A |x|) i j),
    Matrix.smul_apply, smul_eq_mul, Profile.A, Matrix.of_apply, Profile.avg, Profile.avg]
  simp_rw [mul_left_comm ((profile A b V).h _) (((n:ℝ)+2)⁻¹), integral_const_mul]
  rw [mul_div_assoc]
  rfl

theorem avg_sq_pos (hk : Axial K b V) (hs : Sliced K b A) :
    0 < (profile A b V).avg 0 (fun t => t^2) := by
  apply div_pos _ (mass_pos (reg hk hs) (reg hk hs).interval)
  have hi := (comparison hk hs).1
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem (measurableSet_axis (profile A b V).L)] with t ht
    exact mul_nonneg ((reg hk hs).hpos t ht).le (sq_nonneg _)
  · have hm : 0 < volume (Ioo 0 b) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_zero]
      exact hk.pos
    refine hm.trans_le (measure_mono fun t ht => ?_)
    have ht' : t ∈ (profile A b V).L.axis := ⟨ht.1.le,ht.2⟩
    exact ⟨(mul_pos ((reg hk hs).hpos t ht') (pow_pos ht.1 2)).ne',ht'⟩

theorem block_det {X : Mat (n+1)} {Y : Mat n} {a : ℝ} (hh : X 0 0 = a)
    (hm : ∀ i : Fin n, X 0 i.succ = 0) (ht : ∀ i j : Fin n, X i.succ j.succ = Y i j) :
    X.det = a * Y.det := by
  have he : X.submatrix Fin.succ Fin.succ = Y := Matrix.ext ht
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hh, hm, he]

theorem block_pos {X : Mat (n+1)} {Y : Mat n} {a : ℝ} (hh : X 0 0 = a)
    (hm : ∀ i : Fin n, X 0 i.succ = 0) (hl : ∀ i : Fin n, X i.succ 0 = 0)
    (ht : ∀ i j : Fin n, X i.succ j.succ = Y i j) (ha : 0 < a) (hY : Y.PosDef) :
    X.PosDef := by
  have hX : X.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [hm,hl,ht,star_trivial]
    exact hY.isHermitian.apply _ _
  refine PosDef.of_dotProduct_mulVec_pos hX ?_
  intro x hx
  have he : star x ⬝ᵥ (X *ᵥ x) = a * (x 0)^2 + rest x ⬝ᵥ (Y *ᵥ rest x) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, hh, hm, hl, ht,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, rest]
    ring
  rw [he]
  by_cases h : rest x = 0
  · have hn : x 0 ≠ 0 := by
      intro h0
      apply hx
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun h j
    rw [h, zero_dotProduct, add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hn)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (by simpa using hY.dotProduct_mulVec_pos h)

/-- The covariance splits into the positive axial moment and a positive
multiple of the averaged profile matrix. -/
theorem finite (hk : Axial K b V) (hs : Sliced K b A) : FiniteLaw (density K b V) := by
  refine ⟨law hk hs,finite_moments hk,block_pos (cov_head hk hs) (cov_mixed hk hs)
    ?_ (cov_tail hk hs) (avg_sq_pos hk hs)
    ((A_posDef (reg hk hs) (reg hk hs).interval).smul (by positivity))⟩
  intro i
  rw [← cov_mixed hk hs i]
  simp only [Affine.cov, Matrix.of_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm ((x - _) i.succ)]

theorem cov_det (hk : Axial K b V) (hs : Sliced K b A) :
    (Affine.cov (density K b V)).det =
      (profile A b V).avg 0 (fun t => t^2) * (((n : ℝ) + 2)⁻¹ ^ n * ((profile A b V).A 0).det) := by
  rw [block_det (cov_head hk hs) (cov_mixed hk hs) (cov_tail hk hs), det_smul, Fintype.card_fin]

end Fibers.Ellipsoid
