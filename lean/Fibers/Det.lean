-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Det

open scoped Matrix Matrix.Norms.Operator

-- The operator norm supplies the normed algebra structure for matrices.

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ} {t : ℝ}
variable {F A M : ℝ → Mat d} {U V : Mat d}

noncomputable def eta (A M : Mat d) : ℝ :=
  Matrix.trace (A⁻¹ * M) - (d : ℝ)

noncomputable def logJ (A M : Mat d) : ℝ :=
  Real.log M.det - Real.log A.det

noncomputable def Xi (A M : Mat d) : ℝ :=
  eta A M - logJ A M

/-! Entrywise and matrix-valued derivatives. -/

theorem hasDerivAt_matrix_iff :
    HasDerivAt F V t ↔
      ∀ i j, HasDerivAt (fun s => F s i j) (V i j) t := by
  constructor
  · intro hF i j
    let L : Mat d →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    exact L.hasFDerivAt.comp_hasDerivAt t hF
  · intro h
    have hp : HasDerivAt (fun s (i j : Fin d) => F s i j)
        (fun i j => V i j) t := by
      refine hasDerivAt_pi.mpr ?_
      intro i
      exact hasDerivAt_pi.mpr (h i)
    let L : (Fin d → Fin d → ℝ) →L[ℝ] Mat d :=
      LinearMap.toContinuousLinearMap
        (Matrix.ofLinearEquiv ℝ :
          (Fin d → Fin d → ℝ) ≃ₗ[ℝ] Mat d).toLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t hp

theorem hasDerivAt_entry (hF : HasDerivAt F V t) (i j : Fin d) :
    HasDerivAt (fun s => F s i j) (V i j) t :=
  hasDerivAt_matrix_iff.mp hF i j

theorem hasDerivAt_trace (hF : HasDerivAt F V t) :
    HasDerivAt (fun s => Matrix.trace (F s)) (Matrix.trace V) t := by
  let L : Mat d →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℝ)
  exact L.hasFDerivAt.comp_hasDerivAt t hF

/-! The determinant derivative at the identity. -/

private theorem moved_outside {p : Equiv.Perm (Fin d)}
    (hp : p ≠ 1) (i : Fin d) :
    ∃ j, j ≠ i ∧ p j ≠ j := by
  have hm : ∃ k, p k ≠ k := by
    by_contra! hf
    exact hp (Equiv.ext fun k => hf k)
  obtain ⟨k, hk⟩ := hm
  by_cases h : k = i
  · subst k
    exact ⟨p i, hk, fun e => hk (p.injective e)⟩
  · exact ⟨k, h, hk⟩

theorem hasDerivAt_det_of_eq_one
    (hF : HasDerivAt F V t) (ht : F t = 1) :
    HasDerivAt (fun s => (F s).det) (Matrix.trace V) t := by
  classical
  let c (p : Equiv.Perm (Fin d)) : ℝ :=
    ((Equiv.Perm.sign p : ℤ) : ℝ)
  let g (p : Equiv.Perm (Fin d)) (s : ℝ) : ℝ :=
    c p * ∏ i, F s (p i) i
  let g' (p : Equiv.Perm (Fin d)) : ℝ :=
    if p = 1 then Matrix.trace V else 0
  have hg (p : Equiv.Perm (Fin d)) :
      HasDerivAt (g p) (g' p) t := by
    have hp := HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset (Fin d)))
      (f := fun (i : Fin d) (s : ℝ) => F s (p i) i)
      (f' := fun i => V (p i) i)
      (x := t)
      (fun i _ => hasDerivAt_entry hF (p i) i)
    dsimp only [g, g']
    refine (hp.const_mul (c p)).congr_deriv ?_
    by_cases h : p = 1
    · subst p
      simp [c, ht, Matrix.trace, Equiv.Perm.one_apply]
    · rw [ite_eq_right h]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨j, hji, hj⟩ := moved_outside h i
      have hz : (∏ k ∈ Finset.univ.erase i, F t (p k) k) = (0 : ℝ) := by
        apply Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        rw [ht]
        exact Matrix.one_apply_ne hj
      simp [hz]
  have hs := HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (A := g) (A' := g') (x := t)
    (fun p _ => hg p)
  have he : (fun s => (F s).det) = (fun s => ∑ p, g p s) := by
    funext s
    exact Matrix.det_apply' (F s)
  rw [he]
  exact hs.congr_deriv (by simp [g'])

/-! Jacobi's formula and the logarithmic determinant derivative. -/

theorem hasDerivAt_det
    (hF : HasDerivAt F V t)
    (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => (F s).det)
      ((F t).det * Matrix.trace ((F t)⁻¹ * V)) t := by
  have hu : IsUnit (F t).det := isUnit_iff_ne_zero.mpr hdet
  have h₁ : HasDerivAt (fun s => (F t)⁻¹ * F s)
      ((F t)⁻¹ * V) t :=
    hF.const_mul ((F t)⁻¹)
  have h₂ := hasDerivAt_det_of_eq_one h₁
    (Matrix.nonsing_inv_mul (F t) hu)
  have he : (fun s => (F s).det) =
      (fun s => (F t).det * ((F t)⁻¹ * F s).det) := by
    funext s
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  rw [he]
  exact h₂.const_mul ((F t).det)

theorem hasDerivAt_logDet
    (hF : HasDerivAt F V t)
    (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => Real.log (F s).det)
      (Matrix.trace ((F t)⁻¹ * V)) t := by
  refine ((hasDerivAt_det hF hdet).log hdet).congr_deriv ?_
  exact mul_div_cancel_left₀ _ hdet

/-! The derivative of the nonsingular matrix inverse. -/

theorem hasDerivAt_inv
    (hF : HasDerivAt F V t)
    (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => (F s)⁻¹)
      (-((F t)⁻¹ * V * (F t)⁻¹)) t := by
  have hu : IsUnit (F t).det := isUnit_iff_ne_zero.mpr hdet
  let u : (Mat d)ˣ :=
    ⟨F t, (F t)⁻¹, Matrix.mul_nonsing_inv _ hu,
      Matrix.nonsing_inv_mul _ hu⟩
  have hR := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq
    t hF (show (u : Mat d) = F t from rfl)
  have he : (fun s => (F s)⁻¹) = Ring.inverse ∘ F := by
    funext s
    exact Matrix.nonsing_inv_eq_ringInverse (F s)
  rw [he]
  exact hR

/-! General relative trace and relative log determinant derivatives. -/

theorem hasDerivAt_eta
    (hA : HasDerivAt A U t)
    (hM : HasDerivAt M V t)
    (ha : (A t).det ≠ 0) :
    HasDerivAt (fun s => eta (A s) (M s))
      (Matrix.trace ((A t)⁻¹ * V) -
        Matrix.trace (((A t)⁻¹ * U) * ((A t)⁻¹ * M t))) t := by
  have hp := (hasDerivAt_inv hA ha).fun_mul hM
  unfold eta
  refine ((hasDerivAt_trace hp).sub_const (d : ℝ)).congr_deriv ?_
  rw [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.mul_assoc ((A t)⁻¹ * U) ((A t)⁻¹) (M t)]
  ring

theorem hasDerivAt_logJ
    (hA : HasDerivAt A U t)
    (hM : HasDerivAt M V t)
    (ha : (A t).det ≠ 0)
    (hm : (M t).det ≠ 0) :
    HasDerivAt (fun s => logJ (A s) (M s))
      (Matrix.trace ((M t)⁻¹ * V) -
        Matrix.trace ((A t)⁻¹ * U)) t := by
  unfold logJ
  exact (hasDerivAt_logDet hM hm).fun_sub (hasDerivAt_logDet hA ha)

/-! Specialization to the equation A' = A - M. -/

theorem hasDerivAt_eta_motion
    (hA : HasDerivAt A (A t - M t) t)
    (hM : HasDerivAt M V t)
    (ha : (A t).det ≠ 0) :
    HasDerivAt (fun s => eta (A s) (M s))
      (Matrix.trace (((A t)⁻¹ * M t) * ((A t)⁻¹ * M t)) -
        Matrix.trace ((A t)⁻¹ * M t) +
        Matrix.trace ((A t)⁻¹ * V)) t := by
  refine (hasDerivAt_eta hA hM ha).congr_deriv ?_
  rw [Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  ring

theorem hasDerivAt_logJ_motion
    (hA : HasDerivAt A (A t - M t) t)
    (hM : HasDerivAt M V t)
    (ha : (A t).det ≠ 0)
    (hm : (M t).det ≠ 0) :
    HasDerivAt (fun s => logJ (A s) (M s))
      (eta (A t) (M t) + Matrix.trace ((M t)⁻¹ * V)) t := by
  refine (hasDerivAt_logJ hA hM ha hm).congr_deriv ?_
  rw [Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  unfold eta
  ring

theorem hasDerivAt_Xi_motion
    (hA : HasDerivAt A (A t - M t) t)
    (hM : HasDerivAt M V t)
    (ha : (A t).det ≠ 0)
    (hm : (M t).det ≠ 0) :
    HasDerivAt (fun s => Xi (A s) (M s))
      (Matrix.trace (((A t)⁻¹ * M t - 1) ^ 2) +
        Matrix.trace (((A t)⁻¹ - (M t)⁻¹) * V)) t := by
  unfold Xi
  refine ((hasDerivAt_eta_motion hA hM ha).fun_sub
    (hasDerivAt_logJ_motion hA hM ha hm)).congr_deriv ?_
  unfold eta
  rw [pow_two, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin]
  ring

/-! Pointwise change of basis after differentiation. -/

theorem trace_weight (T D X : Mat d) :
    Matrix.trace (T * D * Tᵀ * X) =
      Matrix.trace (D * (Tᵀ * X * T)) := by
  rw [Matrix.mul_assoc (T * D), Matrix.mul_assoc T D,
    Matrix.trace_mul_comm T, Matrix.mul_assoc D]

theorem trace_weight_sq (T D X : Mat d)
    (hX : Tᵀ * X * T = 1) :
    Matrix.trace ((T * D * Tᵀ * X) * (T * D * Tᵀ * X)) =
      Matrix.trace (D * D) := by
  have hmid : Tᵀ * (X * (T * D * Tᵀ * X)) * T = D := by
    calc
      _ = (Tᵀ * X * T) * D * (Tᵀ * X * T) := by
        simp only [Matrix.mul_assoc]
      _ = D := by rw [hX, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc (T * D * Tᵀ) X, trace_weight, hmid]

theorem leftInverse_of_diagonal_congruence
    (T X : Mat d) (w : Fin d → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hX : Tᵀ * X * T = Matrix.diagonal (fun i => (w i)⁻¹)) :
    T * Matrix.diagonal w * Tᵀ * X = 1 := by
  have hc : (fun i => (w i)⁻¹ * w i) = (fun _ : Fin d => (1 : ℝ)) :=
    funext fun i => inv_mul_cancel₀ (hw i)
  rw [Matrix.mul_assoc (T * Matrix.diagonal w),
    mul_eq_one_comm, ← Matrix.mul_assoc, hX,
    Matrix.diagonal_mul_diagonal, hc, Matrix.diagonal_one]

/-! The determinant formulas in Section 2.

The matrix T and the coordinates δ and α are chosen only at t.
No differentiability of any of these choices is assumed.
-/

theorem hasDerivAt_motion
    (hA : HasDerivAt A (A t - M t) t)
    (hM : HasDerivAt M V t)
    (T : Mat d)
    (δ α : Fin d → ℝ)
    (hδ : ∀ i, 1 + δ i ≠ 0)
    (hTM : Tᵀ * M t * T = 1)
    (hTA : Tᵀ * A t * T =
      Matrix.diagonal (fun i => (1 + δ i)⁻¹))
    (hα : ∀ i, α i = -((Tᵀ * V * T) i i) / 2) :
    eta (A t) (M t) = (∑ i, δ i) ∧
    HasDerivAt (fun s => eta (A s) (M s))
      (eta (A t) (M t) + (∑ i, (δ i) ^ 2) -
        2 * ∑ i, (1 + δ i) * α i) t ∧
    HasDerivAt (fun s => logJ (A s) (M s))
      (eta (A t) (M t) - 2 * ∑ i, α i) t ∧
    HasDerivAt (fun s => Xi (A s) (M s))
      ((∑ i, (δ i) ^ 2) - 2 * ∑ i, δ i * α i) t := by
  let D : Mat d := Matrix.diagonal (fun i => 1 + δ i)

  have hAL : T * D * Tᵀ * A t = 1 :=
    leftInverse_of_diagonal_congruence T (A t)
      (fun i => 1 + δ i) hδ hTA

  have hML : T * Tᵀ * M t = 1 := by
    rw [Matrix.mul_assoc, mul_eq_one_comm]
    exact hTM

  have ha : (A t).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hAL
  have hm : (M t).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hML

  have hAi : (A t)⁻¹ = T * D * Tᵀ :=
    Matrix.inv_eq_left_inv hAL
  have hMi : (M t)⁻¹ = T * Tᵀ :=
    Matrix.inv_eq_left_inv hML

  have hC : Matrix.trace ((A t)⁻¹ * M t) =
      ∑ i, (1 + δ i) := by
    rw [hAi, trace_weight, hTM, Matrix.mul_one]
    exact Matrix.trace_diagonal _

  have he : eta (A t) (M t) = ∑ i, δ i := by
    have hones : (∑ _i : Fin d, (1 : ℝ)) = (d : ℝ) := by
      simp
    rw [eta, hC, Finset.sum_add_distrib, hones]
    ring

  have hC₂ :
      Matrix.trace (((A t)⁻¹ * M t) * ((A t)⁻¹ * M t)) -
        Matrix.trace ((A t)⁻¹ * M t) =
      eta (A t) (M t) + ∑ i, (δ i) ^ 2 := by
    rw [he, hC, hAi, trace_weight_sq T D (M t) hTM]
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

  have hAV : Matrix.trace ((A t)⁻¹ * V) =
      -2 * ∑ i, (1 + δ i) * α i := by
    rw [hAi, trace_weight, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [D, Matrix.diag_apply, Matrix.diagonal_mul, hα]
    ring

  have hMV : Matrix.trace ((M t)⁻¹ * V) =
      -2 * ∑ i, α i := by
    rw [hMi, Matrix.mul_assoc, Matrix.trace_mul_comm T,
      Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.diag_apply, hα]
    ring

  have hη : HasDerivAt (fun s => eta (A s) (M s))
      (eta (A t) (M t) + (∑ i, (δ i) ^ 2) -
        2 * ∑ i, (1 + δ i) * α i) t := by
    refine (hasDerivAt_eta_motion hA hM ha).congr_deriv ?_
    rw [hC₂, hAV]
    ring

  have hJ : HasDerivAt (fun s => logJ (A s) (M s))
      (eta (A t) (M t) - 2 * ∑ i, α i) t := by
    refine (hasDerivAt_logJ_motion hA hM ha hm).congr_deriv ?_
    rw [hMV]
    ring

  refine ⟨he, hη, hJ, ?_⟩
  unfold Xi
  refine (hη.fun_sub hJ).congr_deriv ?_
  have hsplit : (∑ i, (1 + δ i) * α i) =
      (∑ i, α i) + ∑ i, δ i * α i := by
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
  rw [hsplit]
  ring

end Fibers.Det
