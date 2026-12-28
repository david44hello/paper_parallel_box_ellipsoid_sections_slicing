-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Radial

open Matrix Set Filter
open scoped MatrixOrder BigOperators Topology

section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The directional section radius `(bᵀ M⁻¹ b)^{-1/2}` of the ellipsoid `{y | yᵀ M⁻¹ y ≤ 1}`. -/
noncomputable def matrixRadius (M : Matrix n n ℝ) (b : n → ℝ) : ℝ :=
  (b ⬝ᵥ (M⁻¹ *ᵥ b)) ^ (-(1 / 2 : ℝ))

lemma mul_inv_self_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit

lemma matrixRadius_eq_inv_sqrt {M : Matrix n n ℝ} {b : n → ℝ}
    (hq : 0 ≤ b ⬝ᵥ (M⁻¹ *ᵥ b)) :
    matrixRadius M b = (Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b)))⁻¹ := by
  dsimp [matrixRadius]
  rw [Real.rpow_neg hq, ← Real.sqrt_eq_rpow]

lemma quad_inv_pos_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef)
    {b : n → ℝ} (hb : b ≠ 0) :
    0 < b ⬝ᵥ (M⁻¹ *ᵥ b) := by
  simpa using hM.inv.dotProduct_mulVec_pos hb

lemma matrixRadius_pos {M : Matrix n n ℝ} (hM : M.PosDef)
    {b : n → ℝ} (hb : b ≠ 0) :
    0 < matrixRadius M b := by
  have hq := quad_inv_pos_of_posDef hM hb
  rw [matrixRadius_eq_inv_sqrt hq.le]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hq)

end

section DiagonalAndBlockRadii

/-!
### Concave radii for diagonal and block-diagonal matrices
-/

/-- If `r i` are positive concave functions on `S` and `c i ≥ 0` with `∃ i, 0 < c i`, then
`x ↦ (∑ i, c i / (r i x) ^ 2) ^ (-1/2)` is concave on `S`. -/
theorem concaveOn_inv_sqrt_sum_div_sq {ι : Type*} [Fintype ι]
    {S : Set ℝ} (hS : Convex ℝ S)
    {r : ι → ℝ → ℝ} (hr_pos : ∀ i, ∀ x ∈ S, 0 < r i x)
    (hr_conc : ∀ i, ConcaveOn ℝ S (r i))
    {c : ι → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i) (hc_pos : ∃ i, 0 < c i) :
    ConcaveOn ℝ S (fun x => (∑ i, c i / (r i x) ^ 2) ^ (-(1 / 2 : ℝ))) := by
  let F : (ι → ℝ) → ℝ := fun s => (∑ i, c i / (s i) ^ 2) ^ (-(1 / 2 : ℝ))
  have hsum_pos : ∀ s : ι → ℝ, (∀ i, 0 < s i) → 0 < ∑ i, c i / (s i) ^ 2 := by
    intro s hs
    obtain ⟨i₀, hi₀⟩ := hc_pos
    exact lt_of_lt_of_le (div_pos hi₀ (sq_pos_of_pos (hs i₀)))
      (Finset.single_le_sum (f := fun i => c i / (s i) ^ 2)
        (fun i _ => div_nonneg (hc_nonneg i) (sq_nonneg (s i)))
        (Finset.mem_univ i₀))
  have hF_eq : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      F s = (Real.sqrt (∑ i, c i / (s i) ^ 2))⁻¹ := by
    intro s hs
    dsimp [F]
    rw [Real.rpow_neg (hsum_pos s hs).le, ← Real.sqrt_eq_rpow]
  have hF_mono : ∀ s t : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i ≤ t i) → F s ≤ F t := by
    intro s t hs hst
    have ht : ∀ i, 0 < t i := fun i => lt_of_lt_of_le (hs i) (hst i)
    rw [hF_eq s hs, hF_eq t ht]
    refine (inv_le_inv₀ (Real.sqrt_pos.mpr (hsum_pos s hs))
      (Real.sqrt_pos.mpr (hsum_pos t ht))).mpr ?_
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact div_le_div_of_nonneg_left (hc_nonneg i) (sq_pos_of_pos (hs i))
      (pow_le_pow_left₀ (hs i).le (hst i) 2)
  have hF_conc : ∀ s t : ι → ℝ, (∀ i, 0 < s i) → (∀ i, 0 < t i) →
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
      α * F s + β * F t ≤ F (fun i => α * s i + β * t i) := by
    intro s t hs ht α β hα hβ hαβ
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [zero_add] at hαβ
      subst hαβ
      simp
    · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · simp only [add_zero] at hαβ
        subst hαβ
        simp
      · have hst_pos : ∀ i, 0 < α * s i + β * t i :=
          fun i => add_pos (mul_pos hα_pos (hs i)) (mul_pos hβ_pos (ht i))
        let A := Real.sqrt (∑ i, c i / (s i) ^ 2)
        let B := Real.sqrt (∑ i, c i / (t i) ^ 2)
        have hA_pos : 0 < A := Real.sqrt_pos.mpr (hsum_pos s hs)
        have hB_pos : 0 < B := Real.sqrt_pos.mpr (hsum_pos t ht)
        let C := α * A⁻¹ + β * B⁻¹
        have hC_pos : 0 < C :=
          add_pos (mul_pos hα_pos (inv_pos.mpr hA_pos)) (mul_pos hβ_pos (inv_pos.mpr hB_pos))
        let θ := (α * A⁻¹) / C
        let η := (β * B⁻¹) / C
        have hθ_pos : 0 < θ := div_pos (mul_pos hα_pos (inv_pos.mpr hA_pos)) hC_pos
        have hη_pos : 0 < η := div_pos (mul_pos hβ_pos (inv_pos.mpr hB_pos)) hC_pos
        have hθη : θ + η = 1 := by
          dsimp [θ, η]
          rw [← add_div]
          exact div_self hC_pos.ne'
        let u : ι → ℝ := fun i => Real.sqrt (c i) / (A * s i)
        let v : ι → ℝ := fun i => Real.sqrt (c i) / (B * t i)
        have hu_sum : ∑ i, (u i) ^ 2 = 1 := by
          have : (∑ i, (u i) ^ 2) = (∑ i, c i / (s i) ^ 2) / A ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [u]
            rw [div_pow, mul_pow, Real.sq_sqrt (hc_nonneg i)]
            ring
          rw [this, Real.sq_sqrt (hsum_pos s hs).le, div_self (hsum_pos s hs).ne']
        have hv_sum : ∑ i, (v i) ^ 2 = 1 := by
          have : (∑ i, (v i) ^ 2) = (∑ i, c i / (t i) ^ 2) / B ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [v]
            rw [div_pow, mul_pow, Real.sq_sqrt (hc_nonneg i)]
            ring
          rw [this, Real.sq_sqrt (hsum_pos t ht).le, div_self (hsum_pos t ht).ne']
        have hterm_le : ∀ i : ι,
            C ^ 2 * (c i / (α * s i + β * t i) ^ 2) ≤ (θ * u i + η * v i) ^ 2 := by
          intro i
          rcases eq_or_lt_of_le (hc_nonneg i) with hci0 | hci_pos
          · rw [← hci0]
            simp [sq_nonneg]
          · have hsci : 0 < Real.sqrt (c i) := Real.sqrt_pos.mpr hci_pos
            have hui : 0 < u i := div_pos hsci (mul_pos hA_pos (hs i))
            have hvi : 0 < v i := div_pos hsci (mul_pos hB_pos (ht i))
            have hprod_ge : C * Real.sqrt (c i) ≤
                (α * s i + β * t i) * (θ * u i + η * v i) := by
              have h_as : α * s i = C * Real.sqrt (c i) * θ * (u i)⁻¹ := by
                dsimp [θ, u]
                field_simp [hC_pos.ne', hA_pos.ne', (hs i).ne', hsci.ne']
              have h_bt : β * t i = C * Real.sqrt (c i) * η * (v i)⁻¹ := by
                dsimp [η, v]
                field_simp [hC_pos.ne', hB_pos.ne', (ht i).ne', hsci.ne']
              have hcs : 1 ≤ (θ * (u i)⁻¹ + η * (v i)⁻¹) * (θ * u i + η * v i) := by
                have hdiff : (θ * (u i)⁻¹ + η * (v i)⁻¹) * (θ * u i + η * v i) - 1 =
                    θ * η * (u i - v i) ^ 2 / (u i * v i) := by
                  field_simp [hui.ne', hvi.ne']
                  linear_combination (u i * v i * (θ + η + 1)) * hθη
                have hnn : 0 ≤ θ * η * (u i - v i) ^ 2 / (u i * v i) :=
                  div_nonneg (mul_nonneg (mul_nonneg hθ_pos.le hη_pos.le) (sq_nonneg _))
                    (mul_nonneg hui.le hvi.le)
                linarith
              calc
                C * Real.sqrt (c i) = (C * Real.sqrt (c i)) * 1 := (mul_one _).symm
                _ ≤ (C * Real.sqrt (c i)) *
                      ((θ * (u i)⁻¹ + η * (v i)⁻¹) * (θ * u i + η * v i)) :=
                    mul_le_mul_of_nonneg_left hcs (mul_nonneg hC_pos.le hsci.le)
                _ = (α * s i + β * t i) * (θ * u i + η * v i) := by
                    rw [h_as, h_bt]
                    ring
            have hdiv_le : C * Real.sqrt (c i) / (α * s i + β * t i) ≤ θ * u i + η * v i :=
              (div_le_iff₀ (hst_pos i)).mpr (by linarith)
            have hsq := mul_self_le_mul_self
              (div_nonneg (mul_nonneg hC_pos.le hsci.le) (hst_pos i).le) hdiv_le
            calc
              C ^ 2 * (c i / (α * s i + β * t i) ^ 2)
                  = (C * Real.sqrt (c i) / (α * s i + β * t i)) ^ 2 := by
                    rw [div_pow, mul_pow, Real.sq_sqrt (hc_nonneg i)]
                    ring
              _ ≤ (θ * u i + η * v i) ^ 2 := by simpa only [sq] using hsq
        have hsum_le_one : C ^ 2 * ∑ i, c i / (α * s i + β * t i) ^ 2 ≤ 1 := by
          rw [Finset.mul_sum]
          calc
            ∑ i, C ^ 2 * (c i / (α * s i + β * t i) ^ 2)
                ≤ ∑ i, (θ * u i + η * v i) ^ 2 := Finset.sum_le_sum fun i _ => hterm_le i
            _ ≤ ∑ i, (θ ^ 2 * (u i) ^ 2 + θ * η * ((u i) ^ 2 + (v i) ^ 2) + η ^ 2 * (v i) ^ 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have : 0 ≤ θ * η * (u i - v i) ^ 2 :=
                  mul_nonneg (mul_nonneg hθ_pos.le hη_pos.le) (sq_nonneg _)
                linarith
            _ = θ ^ 2 * (∑ i, (u i) ^ 2) +
                θ * η * ((∑ i, (u i) ^ 2) + (∑ i, (v i) ^ 2)) +
                η ^ 2 * (∑ i, (v i) ^ 2) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 1 := by
                rw [hu_sum, hv_sum]
                linear_combination (θ + η + 1) * hθη
        rw [hF_eq s hs, hF_eq t ht, hF_eq _ hst_pos]
        change C ≤ (Real.sqrt (∑ i, c i / (α * s i + β * t i) ^ 2))⁻¹
        have hR_pos : 0 < Real.sqrt (∑ i, c i / (α * s i + β * t i) ^ 2) :=
          Real.sqrt_pos.mpr (hsum_pos _ hst_pos)
        have hsqrt_le : C * Real.sqrt (∑ i, c i / (α * s i + β * t i) ^ 2) ≤ 1 := by
          have h1 := Real.sqrt_le_sqrt hsum_le_one
          rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le] at h1
        have hmul_inv := mul_le_mul_of_nonneg_right hsqrt_le (inv_nonneg.mpr hR_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one, one_mul] at hmul_inv
  refine ⟨hS, fun x hx y hy α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  calc
    α * F (fun i => r i x) + β * F (fun i => r i y)
        ≤ F (fun i => α * r i x + β * r i y) :=
      hF_conc (fun i => r i x) (fun i => r i y)
        (fun i => hr_pos i x hx) (fun i => hr_pos i y hy) α β hα hβ hαβ
    _ ≤ F (fun i => r i (α * x + β * y)) := by
      refine hF_mono (fun i => α * r i x + β * r i y) (fun i => r i (α * x + β * y))
        (fun i => ?_) (fun i => ?_)
      · rcases eq_or_lt_of_le hα with rfl | hα'
        · simp only [zero_add] at hαβ; subst hαβ; simpa using hr_pos i y hy
        · exact add_pos_of_pos_of_nonneg (mul_pos hα' (hr_pos i x hx))
            (mul_nonneg hβ (hr_pos i y hy).le)
      · simpa only [smul_eq_mul] using (hr_conc i).2 hx hy hα hβ hαβ

/-- If `r i` are positive antitone functions on `S` and `c i ≥ 0` with `∃ i, 0 < c i`, then
`x ↦ (∑ i, c i / (r i x) ^ 2) ^ (-1/2)` is antitone on `S`. -/
theorem antitoneOn_inv_sqrt_sum_div_sq {ι : Type*} [Fintype ι]
    {S : Set ℝ} {r : ι → ℝ → ℝ} (hr_pos : ∀ i, ∀ x ∈ S, 0 < r i x)
    (hr_anti : ∀ i, AntitoneOn (r i) S)
    {c : ι → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i) (hc_pos : ∃ i, 0 < c i) :
    AntitoneOn (fun x => (∑ i, c i / (r i x) ^ 2) ^ (-(1 / 2 : ℝ))) S := by
  intro x hx y hy hxy
  dsimp only
  obtain ⟨i₀, hi₀⟩ := hc_pos
  have hsum_pos : ∀ z ∈ S, 0 < ∑ i, c i / (r i z) ^ 2 := fun z hz =>
    lt_of_lt_of_le (div_pos hi₀ (sq_pos_of_pos (hr_pos i₀ z hz)))
      (Finset.single_le_sum (f := fun i => c i / (r i z) ^ 2)
        (fun i _ => div_nonneg (hc_nonneg i) (sq_nonneg (r i z)))
        (Finset.mem_univ i₀))
  rw [Real.rpow_neg (hsum_pos y hy).le, Real.rpow_neg (hsum_pos x hx).le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  refine (inv_le_inv₀ (Real.sqrt_pos.mpr (hsum_pos y hy))
    (Real.sqrt_pos.mpr (hsum_pos x hx))).mpr ?_
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  exact div_le_div_of_nonneg_left (hc_nonneg i) (sq_pos_of_pos (hr_pos i y hy))
    (pow_le_pow_left₀ (hr_pos i y hy).le (hr_anti i hx hy hxy) 2)

/-- Example after Proposition 3.1: if `M(x) = diag(f_i(x)^2)` with
positive concave nonincreasing `f_i` on a convex set `S`, then every nonzero vector `b` has
concave and nonincreasing directional radius `x ↦ matrixRadius (M x) b`. -/
theorem concaveOn_and_antitoneOn_matrixRadius_diagonal
    {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set ℝ} (hS : Convex ℝ S)
    {f : n → ℝ → ℝ} (hf_pos : ∀ i, ∀ x ∈ S, 0 < f i x)
    (hf_conc : ∀ i, ConcaveOn ℝ S (f i))
    (hf_anti : ∀ i, AntitoneOn (f i) S)
    {b : n → ℝ} (hb : b ≠ 0) :
    ConcaveOn ℝ S (fun x => matrixRadius (Matrix.diagonal (fun i => (f i x) ^ 2)) b) ∧
    AntitoneOn (fun x => matrixRadius (Matrix.diagonal (fun i => (f i x) ^ 2)) b) S := by
  have hb_pos : ∃ i : n, 0 < (b i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact ⟨i, sq_pos_of_ne_zero hi⟩
  have heq : EqOn (fun x => matrixRadius (Matrix.diagonal (fun i => (f i x) ^ 2)) b)
      (fun x => (∑ i : n, (b i) ^ 2 / (f i x) ^ 2) ^ (-(1 / 2 : ℝ))) S := by
    intro x hx
    dsimp [matrixRadius]
    have hinv : (Matrix.diagonal (fun i => (f i x) ^ 2))⁻¹ =
        Matrix.diagonal (fun i => ((f i x) ^ 2)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (sq_pos_of_pos (hf_pos i x hx)).ne'
    rw [hinv]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨(concaveOn_inv_sqrt_sum_div_sq hS hf_pos hf_conc
      (fun i => sq_nonneg (b i)) hb_pos).congr heq.symm,
    (antitoneOn_inv_sqrt_sum_div_sq hf_pos hf_anti
      (fun i => sq_nonneg (b i)) hb_pos).congr heq.symm⟩

/-- Block-diagonal combination of concave nonincreasing radii:
if each diagonal block `M k` is positive definite on a convex set `S` with concave nonincreasing
directional radii, then `Matrix.blockDiagonal' (fun k => M k x)` also has concave nonincreasing
directional radii for every nonzero vector `b`. -/
theorem concaveOn_and_antitoneOn_matrixRadius_blockDiagonal'
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : κ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    {S : Set ℝ} (hS : Convex ℝ S)
    {M : (k : κ) → ℝ → Matrix (m k) (m k) ℝ}
    (hM_pos : ∀ k, ∀ x ∈ S, (M k x).PosDef)
    (hrad_conc : ∀ k (bk : m k → ℝ), bk ≠ 0 →
      ConcaveOn ℝ S (fun x => matrixRadius (M k x) bk))
    (hrad_anti : ∀ k (bk : m k → ℝ), bk ≠ 0 →
      AntitoneOn (fun x => matrixRadius (M k x) bk) S)
    {b : (Σ k, m k) → ℝ} (hb : b ≠ 0) :
    ConcaveOn ℝ S (fun x => matrixRadius (Matrix.blockDiagonal' (fun k => M k x)) b) ∧
    AntitoneOn (fun x => matrixRadius (Matrix.blockDiagonal' (fun k => M k x)) b) S := by
  classical
  let bk : (k : κ) → m k → ℝ := fun k i => b ⟨k, i⟩
  let c : κ → ℝ := fun k => if bk k = 0 then 0 else 1
  let r : κ → ℝ → ℝ := fun k x => if bk k = 0 then 1 else matrixRadius (M k x) (bk k)
  have hc_nonneg : ∀ k : κ, 0 ≤ c k := fun k => by
    dsimp [c]
    split_ifs <;> norm_num
  have hc_pos : ∃ k : κ, 0 < c k := by
    obtain ⟨⟨k₀, i₀⟩, hne⟩ := Function.ne_iff.mp hb
    have hbk_ne : bk k₀ ≠ 0 := fun h => hne (congrFun h i₀)
    exact ⟨k₀, by simp [c, hbk_ne]⟩
  have hr_pos : ∀ k : κ, ∀ x ∈ S, 0 < r k x := fun k x hx => by
    dsimp [r]
    split_ifs with hk
    · exact zero_lt_one
    · exact matrixRadius_pos (hM_pos k x hx) hk
  have hr_conc' : ∀ k : κ, ConcaveOn ℝ S (r k) := fun k => by
    dsimp [r]
    by_cases hk : bk k = 0
    · simp only [hk, ↓reduceIte]
      exact concaveOn_const 1 hS
    · simp only [hk, ↓reduceIte]
      exact hrad_conc k (bk k) hk
  have hr_anti' : ∀ k : κ, AntitoneOn (r k) S := fun k => by
    dsimp [r]
    by_cases hk : bk k = 0
    · simp only [hk, ↓reduceIte]
      exact antitoneOn_const
    · simp only [hk, ↓reduceIte]
      exact hrad_anti k (bk k) hk
  have heq : EqOn (fun x => matrixRadius (Matrix.blockDiagonal' (fun k => M k x)) b)
      (fun x => (∑ k : κ, c k / (r k x) ^ 2) ^ (-(1 / 2 : ℝ))) S := by
    intro x hx
    dsimp [matrixRadius]
    have hinv : (Matrix.blockDiagonal' (fun k => M k x))⁻¹ =
        Matrix.blockDiagonal' (fun k => (M k x)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Finset.sum_eq_single k₁]
        · have h1 := congrFun (congrFun (mul_inv_self_of_posDef (hM_pos k₁ x hx)) i₁) i₂
          rw [Matrix.mul_apply] at h1
          simpa [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply, Sigma.mk.injEq] using h1
        · intro k' _ hk'
          have hz : ∀ j : m k',
              Matrix.blockDiagonal' (fun l => M l x) ⟨k₁, i₁⟩ ⟨k', j⟩ *
                Matrix.blockDiagonal' (fun l => (M l x)⁻¹) ⟨k', j⟩ ⟨k₁, i₂⟩ = 0 := by
            intro j
            rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]
          simp [hz]
        · intro h_abs
          exact (h_abs (Finset.mem_univ k₁)).elim
      · have hz : ∀ (k' : κ) (j : m k'),
            Matrix.blockDiagonal' (fun l => M l x) ⟨k₁, i₁⟩ ⟨k', j⟩ *
              Matrix.blockDiagonal' (fun l => (M l x)⁻¹) ⟨k', j⟩ ⟨k₂, i₂⟩ = 0 := by
          intro k' j
          by_cases hk' : k₁ = k'
          · subst hk'
            rw [Matrix.blockDiagonal'_apply_ne (fun l => (M l x)⁻¹) _ _ hk, mul_zero]
          · rw [Matrix.blockDiagonal'_apply_ne (fun l => M l x) _ _ hk', zero_mul]
        simp [hz, Sigma.mk.injEq, hk]
    rw [hinv]
    congr 1
    have hquad_split : b ⬝ᵥ (Matrix.blockDiagonal' (fun k => (M k x)⁻¹) *ᵥ b) =
        ∑ k : κ, bk k ⬝ᵥ ((M k x)⁻¹ *ᵥ bk k) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply_eq, bk]
      · intro k' _ hk'
        have hzero : ∀ j : m k',
            Matrix.blockDiagonal' (fun l => (M l x)⁻¹) ⟨k, i⟩ ⟨k', j⟩ * b ⟨k', j⟩ = 0 := by
          intro j
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]
        simp [hzero]
      · intro hk_abs
        exact (hk_abs (Finset.mem_univ k)).elim
    rw [hquad_split]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : bk k = 0
    · simp [c, r, hk]
    · have hq_pos : 0 < bk k ⬝ᵥ ((M k x)⁻¹ *ᵥ bk k) :=
        quad_inv_pos_of_posDef (hM_pos k x hx) hk
      have hrad_sq : matrixRadius (M k x) (bk k) =
          (Real.sqrt (bk k ⬝ᵥ ((M k x)⁻¹ *ᵥ bk k)))⁻¹ :=
        matrixRadius_eq_inv_sqrt hq_pos.le
      simp only [c, r, hk, ↓reduceIte, hrad_sq, inv_pow, Real.sq_sqrt hq_pos.le]
      field_simp [hq_pos.ne']
  refine ⟨(concaveOn_inv_sqrt_sum_div_sq hS hr_pos hr_conc' hc_nonneg hc_pos).congr heq.symm,
    (antitoneOn_inv_sqrt_sum_div_sq hr_pos hr_anti' hc_nonneg hc_pos).congr heq.symm⟩

end DiagonalAndBlockRadii

end Fibers.Radial
