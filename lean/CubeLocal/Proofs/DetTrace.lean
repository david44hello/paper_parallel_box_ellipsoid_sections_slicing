-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    have hih : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := ih hs0 hs1
    calc 1 - (f a + ∑ i ∈ s, f i)
        ≤ 1 - (f a + ∑ i ∈ s, f i) + f a * ∑ i ∈ s, f i :=
          le_add_of_nonneg_right (mul_nonneg ha0 hsum)
      _ = (1 - f a) * (1 - ∑ i ∈ s, f i) := by ring
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
          mul_le_mul_of_nonneg_left hih (by linarith)

private lemma prod_nonneg_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (h0 a (Finset.mem_insert_self a s))
      (ih fun i hi => h0 i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ g i := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hprodg : 0 ≤ ∏ i ∈ s, g i :=
      prod_nonneg_real s g fun i hi => le_trans (hs0 i hi) (hs1 i hi)
    calc f a * ∏ i ∈ s, f i
        ≤ f a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left (ih hs0 hs1) ha0
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_right ha1 hprodg

private lemma conj_diagonal_mul {n : ℕ} (U : Mat n) (hU : star U * U = 1) (a b : Fin n → ℝ) :
    (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) =
    U * Matrix.diagonal (fun i => a i * b i) * star U := by
  calc (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U)
      = U * Matrix.diagonal a * (star U * U) * Matrix.diagonal b * star U := by
          simp only [mul_assoc]
    _ = U * (Matrix.diagonal a * Matrix.diagonal b) * star U := by
          rw [hU, mul_one]
          simp only [mul_assoc]
    _ = U * Matrix.diagonal (fun i => a i * b i) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma conj_diagonal_det {n : ℕ} (U : Mat n) (hU : star U * U = 1) (a : Fin n → ℝ) :
    (U * Matrix.diagonal a * star U).det = ∏ i, a i := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
    ← Matrix.det_mul, hU, Matrix.det_one, one_mul, Matrix.det_diagonal]

theorem det_ge_one_sub_trace {n : ℕ} (A M : Mat n) (hM : M.PosSemidef)
    (hA : (A - (1 - M)).PosSemidef) (ht : M.trace < 1) :
    1 - M.trace ≤ A.det := by
  let ev : Fin n → ℝ := hM.isHermitian.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := fun i => hM.eigenvalues_nonneg i
  have htr : M.trace = ∑ i, ev i := by
    simpa [ev] using hM.isHermitian.trace_eq_sum_eigenvalues
  have hsum_lt : ∑ i, ev i < 1 := htr ▸ ht
  have hev_lt : ∀ i, ev i < 1 := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hev_nonneg j) (Finset.mem_univ i)) hsum_lt
  have h1ev_pos : ∀ i, 0 < 1 - ev i := fun i => sub_pos.mpr (hev_lt i)
  let U : Mat n := (hM.isHermitian.eigenvectorUnitary : Mat n)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal ev * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hM.isHermitian.spectral_theorem
  have h1M : 1 - M = U * Matrix.diagonal (fun i => 1 - ev i) * star U := by
    calc 1 - M
        = U * 1 * star U - U * Matrix.diagonal ev * star U := by
            rw [mul_one, hU1, ← hM_spec]
      _ = U * (1 - Matrix.diagonal ev) * star U := by
            rw [mul_sub, sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - ev i) * star U := by
            rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have h1M_det : (1 - M).det = ∏ i, (1 - ev i) := by
    rw [h1M, conj_diagonal_det U hU2]
  let d : Fin n → ℝ := fun i => (Real.sqrt (1 - ev i))⁻¹
  let S : Mat n := U * Matrix.diagonal d * star U
  have hdiag_star : star (Matrix.diagonal d) = Matrix.diagonal d := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp
  have hS_star : star S = S := by
    simp only [S, star_mul, star_star, mul_assoc, hdiag_star]
  have hS_conj : S.conjTranspose = S := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hS_star
  have hSMS : S * (1 - M) * S = 1 := by
    rw [h1M]
    dsimp only [S]
    rw [conj_diagonal_mul U hU2, conj_diagonal_mul U hU2]
    have hdiag : (fun i => d i * (1 - ev i) * d i) = fun _ => (1 : ℝ) := by
      ext i
      have hpos : 0 < 1 - ev i := h1ev_pos i
      have hsq : Real.sqrt (1 - ev i) * Real.sqrt (1 - ev i) = 1 - ev i :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (1 - ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [d]
      calc (Real.sqrt (1 - ev i))⁻¹ * (1 - ev i) * (Real.sqrt (1 - ev i))⁻¹
          = (Real.sqrt (1 - ev i))⁻¹ * (Real.sqrt (1 - ev i) * Real.sqrt (1 - ev i)) *
              (Real.sqrt (1 - ev i))⁻¹ := by rw [hsq]
        _ = ((Real.sqrt (1 - ev i))⁻¹ * Real.sqrt (1 - ev i)) *
              (Real.sqrt (1 - ev i) * (Real.sqrt (1 - ev i))⁻¹) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne]
        _ = 1 := mul_one 1
    rw [hdiag, Matrix.diagonal_one, mul_one, hU1]
  let C : Mat n := S * A * S
  let P : Mat n := C - 1
  have hP_eq : P = S.conjTranspose * (A - (1 - M)) * S := by
    rw [hS_conj]
    calc P = S * A * S - S * (1 - M) * S := by dsimp only [P, C]; rw [hSMS]
      _ = S * (A - (1 - M)) * S := by rw [← sub_mul, ← mul_sub]
  have hP : P.PosSemidef := by
    rw [hP_eq]
    exact hA.conjTranspose_mul_mul_same S
  let V : Mat n := (hP.isHermitian.eigenvectorUnitary : Mat n)
  let evP : Fin n → ℝ := hP.isHermitian.eigenvalues
  have hV1 : V * star V = 1 := Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have hV2 : star V * V = 1 := Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hP_spec : P = V * Matrix.diagonal evP * star V := by
    simpa [V, evP, Unitary.conjStarAlgAut_apply] using hP.isHermitian.spectral_theorem
  have hC_eq : C = V * Matrix.diagonal (fun i => 1 + evP i) * star V := by
    calc C = 1 + P := by dsimp only [P]; abel
      _ = V * 1 * star V + V * Matrix.diagonal evP * star V := by
            rw [mul_one, hV1, ← hP_spec]
      _ = V * (1 + Matrix.diagonal evP) * star V := by
            rw [mul_add, add_mul]
      _ = V * Matrix.diagonal (fun i => 1 + evP i) * star V := by
            rw [← Matrix.diagonal_one, ← Matrix.diagonal_add]
  have hC_ge : 1 ≤ C.det := by
    rw [hC_eq, conj_diagonal_det V hV2]
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin n, (1 + evP i) :=
          prod_le_prod_nonneg Finset.univ (fun _ => (1 : ℝ)) (fun i => 1 + evP i)
            (fun _ _ => zero_le_one) fun i _ =>
              le_add_of_nonneg_right (hP.eigenvalues_nonneg i)
  have hS_det_mul : S.det ^ 2 * (1 - M).det = 1 := by
    have h := congr_arg Matrix.det hSMS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    calc S.det ^ 2 * (1 - M).det = S.det * (1 - M).det * S.det := by ring
      _ = 1 := h
  have hC_det_mul : C.det = S.det ^ 2 * A.det := by
    dsimp only [C]
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  have hS_sq_pos : 0 < S.det ^ 2 := by
    have hne : S.det ≠ 0 := by
      intro h0
      rw [h0] at hS_det_mul
      norm_num at hS_det_mul
    exact sq_pos_of_ne_zero hne
  have hdet_le : (1 - M).det ≤ A.det := by
    have hmul : S.det ^ 2 * (1 - M).det ≤ S.det ^ 2 * A.det := by
      rw [hS_det_mul, ← hC_det_mul]
      exact hC_ge
    exact le_of_mul_le_mul_left hmul hS_sq_pos
  have hprod_ge : 1 - M.trace ≤ (1 - M).det := by
    rw [htr, h1M_det]
    exact one_sub_sum_le_prod_one_sub Finset.univ ev
      (fun i _ => hev_nonneg i) (fun i _ => (hev_lt i).le)
  exact le_trans hprod_ge hdet_le

theorem det_le_mean_trace_pow {n : ℕ} (hn : 0 < n) (A : Mat n) (hA : A.PosSemidef) :
    A.det ≤ (A.trace / n) ^ n := by
  let ev : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hdet : A.det = ∏ i, ev i := by
    simpa [ev] using hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i, ev i := by
    simpa [ev] using hA.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  set μ : ℝ := (∑ i, ev i) / (n : ℝ) with hμ_def
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hμ_nonneg : 0 ≤ μ :=
    div_nonneg (Finset.sum_nonneg fun i _ => hev i) (Nat.cast_nonneg n)
  rcases hμ_nonneg.eq_or_lt with hμ0 | hμ
  · have hsum0 : ∑ i, ev i = 0 := by
      have h0 : (∑ i, ev i) / (n : ℝ) = 0 := by rw [← hμ_def, ← hμ0]
      exact (div_eq_zero_iff.mp h0).resolve_right hn0
    have hev0 : ev ⟨0, hn⟩ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hev i).mp hsum0 ⟨0, hn⟩ (Finset.mem_univ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) hev0]
    exact pow_nonneg hμ_nonneg n
  · have hprod_le : ∏ i : Fin n, (ev i / μ) ≤ ∏ i : Fin n, Real.exp (ev i / μ - 1) :=
      prod_le_prod_nonneg Finset.univ (fun i => ev i / μ) (fun i => Real.exp (ev i / μ - 1))
        (fun i _ => div_nonneg (hev i) hμ.le) fun i _ => by
          linarith [Real.add_one_le_exp (ev i / μ - 1)]
    have hsum_zero : ∑ i : Fin n, (ev i / μ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hmul : ∑ i, ev i = μ * (n : ℝ) := by
        rw [hμ_def]
        exact (div_mul_cancel₀ _ hn0).symm
      rw [hmul, mul_div_cancel_left₀ _ hμ.ne', sub_self]
    have hrhs : ∏ i : Fin n, Real.exp (ev i / μ - 1) = 1 := by
      rw [← Real.exp_sum, hsum_zero, Real.exp_zero]
    have hlhs : ∏ i : Fin n, (ev i / μ) = (∏ i : Fin n, ev i) / μ ^ n := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hlhs, hrhs] at hprod_le
    exact (div_le_one (pow_pos hμ n)).mp hprod_le

end CubeLocal
