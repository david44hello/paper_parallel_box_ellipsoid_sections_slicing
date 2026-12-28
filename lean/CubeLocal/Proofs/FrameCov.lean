-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma integral_comp_symm {n : ℕ} (A : Frame n) (g : Space n → ℝ) :
    (∫ x, g (A.symm x)) = |A.det.val| * ∫ y, g y := by
  let e : Space n ≃ᵐ Space n :=
    { toEquiv := A.symm.toEquiv
      measurable_toFun := A.symm.toLinearMap.continuous_of_finiteDimensional.measurable
      measurable_invFun := A.toLinearMap.continuous_of_finiteDimensional.measurable }
  have hmap : Measure.map e volume = ENNReal.ofReal |A.det.val| • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (e : Space n → Space n) ⁻¹' s = A.toLinearMap '' s := by
      ext x
      constructor
      · intro hx
        exact ⟨A.symm x, hx, A.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change A.symm (A y) ∈ s
        rwa [A.symm_apply_apply]
    rw [hpre, Measure.addHaar_image_linearMap volume A.toLinearMap s]
    simp only [LinearEquiv.coe_det]
  have hmap_int : ∫ y, g y ∂(Measure.map e volume) = ∫ x, g (A.symm x) :=
    e.measurableEmbedding.integral_map g
  rw [← hmap_int, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

private lemma integrable_sum_finset {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → Integrable (fun y => ∑ k ∈ s, g k y) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hg
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → (∫ y, ∑ k ∈ s, g k y) = ∑ k ∈ s, ∫ y, g k y := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hg
    simp only [Finset.sum_insert ha]
    have hadd :
        (∫ y, g a y + ∑ k ∈ s, g k y) = (∫ y, g a y) + ∫ y, ∑ k ∈ s, g k y :=
      integral_add (hg a (Finset.mem_insert_self a s))
        (integrable_sum_finset s g fun k hk => hg k (Finset.mem_insert_of_mem hk))
    rw [hadd, ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

private lemma linear_entropy {n : ℕ} (A : Frame n) (f : Density n) (hf : EvenLaw f)
    (hh : Integrable (fun x => f x * Real.log (f x))) :
    entropy (fun x => |A.det.val|⁻¹ * f (A.symm x)) = entropy f + Real.log |A.det.val| := by
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hf_int : Integrable f := by
    by_contra h
    have h0 : (∫ x, f x) = 0 := integral_undef h
    linarith [hf.mass]
  have hpoint : ∀ y : Space n,
      (|A.det.val|⁻¹ * f y) * Real.log (|A.det.val|⁻¹ * f y) =
        |A.det.val|⁻¹ * ((-Real.log |A.det.val|) * f y + f y * Real.log (f y)) := by
    intro y
    by_cases hfy : f y = 0
    · simp [hfy]
    · rw [Real.log_mul (inv_ne_zero hd_ne) hfy, Real.log_inv]
      ring
  have hint :
      (∫ x, (|A.det.val|⁻¹ * f (A.symm x)) * Real.log (|A.det.val|⁻¹ * f (A.symm x))) =
        -Real.log |A.det.val| + ∫ y, f y * Real.log (f y) := by
    rw [integral_comp_symm A (fun y => (|A.det.val|⁻¹ * f y) * Real.log (|A.det.val|⁻¹ * f y))]
    simp_rw [hpoint]
    rw [integral_const_mul, mul_inv_cancel_left₀ hd_ne,
      integral_add (hf_int.const_mul (-Real.log |A.det.val|)) hh,
      integral_const_mul, hf.mass, mul_one]
  simp only [entropy]
  linarith

lemma linear_cov {n : ℕ} (A : Frame n) (f : Density n)
    (hm : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x)) :
    cov (fun x => |A.det.val|⁻¹ * f (A.symm x)) =
      LinearMap.toMatrix' A.toLinearMap * cov f * (LinearMap.toMatrix' A.toLinearMap).transpose := by
  set M : Mat n := LinearMap.toMatrix' A.toLinearMap
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hAy : ∀ (y : Space n) (i : Fin n), A y i = ∑ k, M i k * y k := by
    intro y i
    have hy : y = ∑ k : Fin n, y k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hM : A (Pi.single k (1 : ℝ)) i = M i k := by
      change A.toLinearMap (Pi.single k 1) i = LinearMap.toMatrix' A.toLinearMap i k
      rw [LinearMap.toMatrix'_apply]
    rw [hM, mul_comm]
  ext i j
  simp only [cov, Matrix.of_apply]
  have hrew : (∫ x, x i * x j * (|A.det.val|⁻¹ * f (A.symm x))) =
      ∫ x, A (A.symm x) i * A (A.symm x) j * (|A.det.val|⁻¹ * f (A.symm x)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change x i * x j * (|A.det.val|⁻¹ * f (A.symm x)) =
        A (A.symm x) i * A (A.symm x) j * (|A.det.val|⁻¹ * f (A.symm x))
      rw [A.apply_symm_apply])
  rw [hrew,
    integral_comp_symm A (fun y => A y i * A y j * (|A.det.val|⁻¹ * f y))]
  have hpull : ∀ y : Space n,
      A y i * A y j * (|A.det.val|⁻¹ * f y) = |A.det.val|⁻¹ * (A y i * A y j * f y) := by
    intro y; ring
  simp_rw [hpull]
  rw [integral_const_mul, mul_inv_cancel_left₀ hd_ne]
  have hpoint : ∀ y : Space n,
      A y i * A y j * f y =
        ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y) := by
    intro y
    rw [hAy y i, hAy y j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hpoint]
  have houter :
      (∫ y, ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y)) =
        ∑ k : Fin n, ∫ y, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y) :=
    integral_sum_finset Finset.univ
      (fun k y => ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y))
      (fun k _ => integrable_sum_finset Finset.univ
        (fun l y => (M i k * M j l) * (y k * y l * f y))
        (fun l _ => (hm k l).const_mul (M i k * M j l)))
  rw [houter]
  have hsum :
      (∑ k : Fin n, ∫ y, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y)) =
        ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * ∫ y, y k * y l * f y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        (∫ y, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y)) =
          ∑ l : Fin n, ∫ y, (M i k * M j l) * (y k * y l * f y) :=
      integral_sum_finset Finset.univ
        (fun l y => (M i k * M j l) * (y k * y l * f y))
        (fun l _ => (hm k l).const_mul (M i k * M j l))
    rw [hinner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
  rw [hsum]
  symm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem linear_gap {n : ℕ} (A : Frame n) (f : Density n) (hf : EvenLaw f)
    (hh : Integrable (fun x => f x * Real.log (f x)))
    (hm : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x))
    (hd : 0 < (cov f).det) :
    gap (fun x => |A.det.val|⁻¹ * f (A.symm x)) = gap f := by
  have hent := linear_entropy A f hf hh
  have hcov := linear_cov A f hm
  set M : Mat n := LinearMap.toMatrix' A.toLinearMap
  have hM_det : M.det = A.det.val := by
    dsimp only [M]
    rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hdet_cov :
      (cov (fun x => |A.det.val|⁻¹ * f (A.symm x))).det =
        |A.det.val| * |A.det.val| * (cov f).det := by
    rw [hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det]
    have hsq : A.det.val ^ 2 = |A.det.val| ^ 2 := (sq_abs A.det.val).symm
    calc
      A.det.val * (cov f).det * A.det.val = A.det.val ^ 2 * (cov f).det := by ring
      _ = |A.det.val| ^ 2 * (cov f).det := by rw [hsq]
      _ = |A.det.val| * |A.det.val| * (cov f).det := by ring
  have hlog_det :
      Real.log (cov (fun x => |A.det.val|⁻¹ * f (A.symm x))).det =
        2 * Real.log |A.det.val| + Real.log (cov f).det := by
    rw [hdet_cov, Real.log_mul (mul_ne_zero hd_ne hd_ne) hd.ne', Real.log_mul hd_ne hd_ne]
    ring
  simp only [gap, hent, hlog_det]
  ring

end CubeLocal
