-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma max_sub_eq (a b : ℝ) : max (a - b) 0 = a - b + max (b - a) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private lemma finset_sum_integrable {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) :
    (∀ i ∈ s, Integrable (f i) μ) → Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ha ih hft
    have h1 : Integrable (f a) μ := hft a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih fun i hi => hft i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma finset_sum_integral {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) :
    (∀ i ∈ s, Integrable (f i) μ) → (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ha ih hft
    have h1 : Integrable (f a) μ := hft a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      finset_sum_integrable t f fun i hi => hft i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih fun i hi => hft i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma cov_posSemidef {n : ℕ} (w : Density n)
    (hw : ∀ x, 0 ≤ w x)
    (hw_int : ∀ i j : Fin n, Integrable (fun x => x i * x j * w x)) :
    (cov w).PosSemidef := by
  constructor
  · change (cov w).conjTranspose = cov w
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply]
    have hcomm : (fun x : Space n => x j * x i * w x) = fun x => x i * x j * w x := by
      funext x
      ring
    rw [hcomm]
  · intro v
    have h_ij : ∀ i j : Fin n,
        Integrable (fun x : Space n => v i * (x i * x j * w x) * v j) :=
      fun i j => ((hw_int i j).const_mul (v i)).mul_const (v j)
    have h_i : ∀ i : Fin n,
        Integrable (fun x : Space n => ∑ j ∈ v.support, v i * (x i * x j * w x) * v j) :=
      fun i => finset_sum_integrable v.support
        (fun j x => v i * (x i * x j * w x) * v j) fun j _ => h_ij i j
    have h_int : (∫ x, (∑ i ∈ v.support, v i * x i) ^ 2 * w x) =
        ∑ i ∈ v.support, ∑ j ∈ v.support, v i * cov w i j * v j := by
      have hpoint : (fun x : Space n => (∑ i ∈ v.support, v i * x i) ^ 2 * w x) =
          fun x => ∑ i ∈ v.support, ∑ j ∈ v.support, v i * (x i * x j * w x) * v j := by
        funext x
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hpoint, finset_sum_integral v.support
        (fun i x => ∑ j ∈ v.support, v i * (x i * x j * w x) * v j) fun i _ => h_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finset_sum_integral v.support
        (fun j x => v i * (x i * x j * w x) * v j) fun j _ => h_ij i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [cov, Matrix.of_apply]
      rw [integral_mul_const, integral_const_mul]
    have h_nonneg : 0 ≤ ∫ x, (∑ i ∈ v.support, v i * x i) ^ 2 * w x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finsupp.sum]
    exact le_of_le_of_eq h_nonneg h_int

theorem missing_cov {n : ℕ} (f g : Density n)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hi : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x))
    (hj : ∀ i j : Fin n, Integrable (fun x => x i * x j * g x))
    (hc : cov g = 1) (hs : ∀ x, g x ≠ 0 → sqNorm x ≤ 3 * n)
    (hint : Integrable (fun x => max (g x - f x) 0)) :
    ∃ M : Mat n, M.PosSemidef ∧ (cov f - (1 - M)).PosSemidef ∧
      M.trace ≤ 3 * n * (∫ x, max (g x - f x) 0) := by
  let hpos : Density n := fun x => max (g x - f x) 0
  let hneg : Density n := fun x => max (f x - g x) 0
  have hpos_int : ∀ i j : Fin n, Integrable (fun x => x i * x j * hpos x) := by
    intro i j
    have hcont : Continuous (fun x : Space n => x i * x j) :=
      (continuous_apply i).mul (continuous_apply j)
    refine (hj i j).mono (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    dsimp only [hpos]
    rw [norm_mul (x i * x j), norm_mul (x i * x j)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
        abs_of_nonneg (hg x)]
    exact max_le (by linarith [hf x]) (hg x)
  have hneg_eq : ∀ i j : Fin n, (fun x : Space n => x i * x j * hneg x) =
      fun x => (x i * x j * f x - x i * x j * g x) + x i * x j * hpos x := by
    intro i j
    funext x
    dsimp only [hpos, hneg]
    rw [max_sub_eq (f x) (g x)]
    ring
  have hneg_int : ∀ i j : Fin n, Integrable (fun x => x i * x j * hneg x) := by
    intro i j
    rw [hneg_eq i j]
    exact ((hi i j).sub (hj i j)).add (hpos_int i j)
  have hcov_eq : cov f - (1 - cov hpos) = cov hneg := by
    rw [← hc]
    ext i j
    simp only [Matrix.sub_apply, cov, Matrix.of_apply]
    have hsub_int : Integrable (fun x : Space n => x i * x j * f x - x i * x j * g x) :=
      (hi i j).sub (hj i j)
    rw [hneg_eq i j, integral_add hsub_int (hpos_int i j), integral_sub (hi i j) (hj i j)]
    ring
  refine ⟨cov hpos, cov_posSemidef hpos (fun x => le_max_right _ _) hpos_int, ?_, ?_⟩
  · rw [hcov_eq]
    exact cov_posSemidef hneg (fun x => le_max_right _ _) hneg_int
  · have hintegrand : (fun x : Space n => ∑ i : Fin n, x i * x i * hpos x) =
        fun x => sqNorm x * hpos x := by
      funext x
      rw [sqNorm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsq_int : Integrable (fun x : Space n => sqNorm x * hpos x) := by
      rw [← hintegrand]
      exact finset_sum_integrable Finset.univ (fun i x => x i * x i * hpos x)
        fun i _ => hpos_int i i
    have htrace_eq : (cov hpos).trace = ∫ x, sqNorm x * hpos x := by
      simp only [Matrix.trace, Matrix.diag_apply, cov, Matrix.of_apply]
      rw [← finset_sum_integral Finset.univ (fun i x => x i * x i * hpos x)
        fun i _ => hpos_int i i, hintegrand]
    rw [htrace_eq, ← integral_const_mul]
    refine integral_mono hsq_int (hint.const_mul (3 * n)) fun x => ?_
    dsimp only [hpos]
    by_cases hgx : g x = 0
    · have h0 : max (g x - f x) 0 = 0 := by
        rw [hgx, zero_sub]
        exact max_eq_right (neg_nonpos.mpr (hf x))
      rw [h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hs x hgx) (le_max_right _ _)

end CubeLocal
