-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section
open Real Finset

namespace Fibers.Pointwise

variable {d : ℕ} {δ α : Vec d} {a σ Xi dotXi s Dstar : ℝ}

/-! The scalar logarithm defect and the eigenvalue sums. -/

theorem log_defect_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - log (1 + x) ∧ x - log (1 + x) ≤ x ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (log_one_add_le_self (by linarith)), ?_⟩
  have h : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    apply (le_div_iff₀ (by positivity : 0 < x + 2)).mpr
    linarith only [pow_nonneg hx 3]
  linarith only [h.trans (le_log_one_add_of_nonneg hx)]

theorem sigma_nonneg (δ : Vec d) : 0 ≤ ∑ i, (δ i) ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sigma_le_eta (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 1) :
    ∑ i, (δ i) ^ 2 ≤ ∑ i, δ i :=
  sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]

theorem sigma_le_dim (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 1) :
    ∑ i, (δ i) ^ 2 ≤ (d : ℝ) := by
  refine (sigma_le_eta h0 h1).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h1 i)

theorem sigma_le_xi_sq (h0 : ∀ i, 0 ≤ δ i) (hD : 0 ≤ Dstar) :
    ∑ i, (δ i) ^ 2 ≤ ((∑ i, δ i) + Dstar) ^ 2 := by
  have hη : 0 ≤ ∑ i, δ i := sum_nonneg fun i _ => h0 i
  exact (sum_sq_le_sq_sum_of_nonneg (s := univ) (fun i _ => h0 i)).trans
    ((sq_le_sq₀ hη (add_nonneg hη hD)).mpr (le_add_of_nonneg_right hD))

theorem Xi_sum_bounds (h0 : ∀ i, 0 ≤ δ i) :
    0 ≤ ∑ i, (δ i - log (1 + δ i)) ∧
      ∑ i, (δ i - log (1 + δ i)) ≤ (∑ i, (δ i) ^ 2) / 2 := by
  refine ⟨sum_nonneg fun i _ => (log_defect_bounds (h0 i)).1, ?_⟩
  rw [Finset.sum_div]
  exact sum_le_sum fun i _ => (log_defect_bounds (h0 i)).2

/-- The paper's Xi = η - log J with J = ∏ i, (1 + δ i). -/
theorem Xi_bounds (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 1) :
    0 ≤ (∑ i, δ i) - log (∏ i, (1 + δ i)) ∧
    (∑ i, δ i) - log (∏ i, (1 + δ i)) ≤ (∑ i, (δ i) ^ 2) / 2 ∧
    (∑ i, (δ i) ^ 2) / 2 ≤ (d : ℝ) := by
  have hp : ∀ i ∈ (univ : Finset (Fin d)), 1 + δ i ≠ 0 := fun i _ => by
    linarith [h0 i]
  rw [Real.log_prod hp, ← sum_sub_distrib]
  obtain ⟨hl, hu⟩ := Xi_sum_bounds h0
  exact ⟨hl, hu, by linarith only [sigma_nonneg δ, sigma_le_dim h0 h1]⟩

/-! Equality in σ ≤ η ≤ ξ. -/

theorem xi_eq_zero (h0 : ∀ i, 0 ≤ δ i) (hD : 0 ≤ Dstar)
    (hξ : (∑ i, δ i) + Dstar = 0) :
    Dstar = 0 ∧ ∀ i, δ i = 0 := by
  have hη : 0 ≤ ∑ i, δ i := sum_nonneg fun i _ => h0 i
  have hz : ∑ i, δ i = 0 := by linarith
  exact ⟨by linarith, fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => h0 j)).mp hz i
    (mem_univ i)⟩

/-- At ξ = σ = 1 there is exactly one nonzero eigenvalue increment, equal to one. -/
theorem unique_active (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 1) (hD : 0 ≤ Dstar)
    (hσ : ∑ i, (δ i) ^ 2 = 1) (hξ : (∑ i, δ i) + Dstar = 1) :
    Dstar = 0 ∧ ∃ i, δ i = 1 ∧ ∀ j, j ≠ i → δ j = 0 := by
  have hη : ∑ i, δ i = 1 := by linarith only [sigma_le_eta h0 h1, hσ, hD, hξ]
  refine ⟨by linarith only [hη, hξ], ?_⟩
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (hη.trans_ne one_ne_zero)
  have hz : ∑ j, (δ j - (δ j) ^ 2) = 0 := by rw [sum_sub_distrib, hη, hσ, sub_self]
  have hn : ∀ j ∈ (univ : Finset (Fin d)), 0 ≤ δ j - (δ j) ^ 2 :=
    fun j _ => by nlinarith [h0 j, h1 j]
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hz i hi
  have hone : δ i = 1 := by
    have hf : δ i * (1 - δ i) = 0 := by linarith only [he]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hne)).symm
  refine ⟨i, hone, fun j hji => ?_⟩
  have hr : ∑ k ∈ univ.erase i, δ k = 0 := by
    linarith only [sum_erase_add univ δ hi, hone, hη]
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => h0 k)).mp hr j
    (mem_erase.mpr ⟨hji, mem_univ j⟩)

/-! Signed Cauchy and the slope constraint. -/

theorem slope_bounds (hα : ∑ i, (α i) ^ 2 ≤ a * (1 - a)) : 0 ≤ a ∧ a ≤ 1 := by
  have h := (sigma_nonneg α).trans hα
  constructor <;> nlinarith only [h, sq_nonneg a, sq_nonneg (1 - a)]

theorem cauchy_sq (δ : Vec d) (hα : ∑ i, (α i) ^ 2 ≤ a * (1 - a)) :
    (∑ i, δ i * α i) ^ 2 ≤ (∑ i, (δ i) ^ 2) * (a * (1 - a)) :=
  (sum_mul_sq_le_sq_mul_sq univ δ α).trans (mul_le_mul_of_nonneg_left hα (sigma_nonneg δ))

theorem cauchy_signed (δ : Vec d) (hα : ∑ i, (α i) ^ 2 ≤ a * (1 - a)) :
    |∑ i, δ i * α i| ≤ √((∑ i, (δ i) ^ 2) * (a * (1 - a))) :=
  Real.abs_le_sqrt (cauchy_sq δ hα)

/-! Scalar estimates. Here s stands for the signed sum ∑ i, δ i * α i. -/

/-- The vector with entries 2a - 1 and 2√(a(1-a)) has unit norm.
The coefficient u may have either sign. -/
theorem unit_cauchy (hσ : 0 ≤ σ) (ha : 0 ≤ a * (1 - a))
    (hs : s ≤ √(σ * (a * (1 - a)))) (u v : ℝ) (hv : 0 ≤ v) :
    u * (2 * a - 1) + v * (2 * s) ≤ √(u ^ 2 + v ^ 2 * σ) := by
  let x := 2 * a - 1
  let y := 2 * √(a * (1 - a))
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    linarith only [Real.sq_sqrt ha]
  rw [Real.sqrt_mul hσ] at hs
  calc
    _ ≤ u * x + v * √σ * y := by
      dsimp [x, y]
      linarith only [mul_le_mul_of_nonneg_left hs hv]
    _ ≤ √(u ^ 2 + v ^ 2 * σ) := by
      apply Real.le_sqrt_of_sq_le
      calc
        _ ≤ (u ^ 2 + (v * √σ) ^ 2) * (x ^ 2 + y ^ 2) := by
          linarith only [sq_nonneg (u * y - v * √σ * x)]
        _ = _ := by rw [hunit, mul_one, mul_pow, Real.sq_sqrt hσ]

theorem dotXi_ge (hσ : 0 ≤ σ) (ha : 0 ≤ a * (1 - a))
    (hs : s ≤ √(σ * (a * (1 - a)))) :
    σ - √σ ≤ σ - 2 * s := by
  have h := unit_cauchy hσ ha hs 0 1 zero_le_one
  norm_num at h
  exact sub_le_sub_left h σ

/-- In particular the derivative is bounded below by a positive constant
wherever Xi stays above a fixed level greater than one half. -/
theorem dotXi_ge_sub_half (hσ : 0 ≤ σ) (hXi : Xi ≤ σ / 2)
    (hdot : σ - √σ ≤ dotXi) : Xi - 1 / 2 ≤ dotXi := by
  linarith only [hXi, hdot, Real.sq_sqrt hσ, sq_nonneg (√σ - 1)]

theorem first_rate_sigma (hσ : 0 ≤ σ) (ha : 0 ≤ a * (1 - a))
    (hs : s ≤ √(σ * (a * (1 - a)))) :
    3 / 2 + σ - 1 / 2 * √(1 + 4 * σ) ≤ 2 - a + (σ - 2 * s) := by
  have h := unit_cauchy hσ ha hs 1 2 (by norm_num)
  norm_num at h
  linarith only [h]

theorem second_rate_sigma (hσ : 0 ≤ σ) (ha : 0 ≤ a * (1 - a))
    (hs : s ≤ √(σ * (a * (1 - a)))) :
    2 + σ - √(1 + σ) ≤ 3 - 2 * a + (σ - 2 * s) := by
  have h := unit_cauchy hσ ha hs 1 1 zero_le_one
  norm_num at h
  linarith only [h]

theorem first_rate_identity (hσ : 0 ≤ σ) :
    3 / 2 + σ - 1 / 2 * √(1 + 4 * σ) = 1 + (√(1 + 4 * σ) - 1) ^ 2 / 4 := by
  linarith only [Real.sq_sqrt (show 0 ≤ 1 + 4 * σ by positivity)]

theorem first_rate_Xi (h0 : 0 ≤ Xi) (hXi : Xi ≤ σ / 2) :
    3 / 2 + 2 * Xi - 1 / 2 * √(1 + 8 * Xi) ≤
      3 / 2 + σ - 1 / 2 * √(1 + 4 * σ) := by
  have hσ : 0 ≤ σ := by linarith
  have hu : 1 ≤ √(1 + 4 * (2 * Xi)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hv : √(1 + 4 * (2 * Xi)) ≤ √(1 + 4 * σ) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [show 8 * Xi = 4 * (2 * Xi) by ring, first_rate_identity (by positivity : 0 ≤ 2 * Xi),
    first_rate_identity hσ]
  have hs := (sq_le_sq₀ (sub_nonneg.mpr hu) (sub_nonneg.mpr (hu.trans hv))).mpr
    (by linarith only [hv])
  linarith only [hs]

theorem first_rate_ge_one (hσ : 0 ≤ σ) :
    1 ≤ 3 / 2 + σ - 1 / 2 * √(1 + 4 * σ) := by
  rw [first_rate_identity hσ]
  exact le_add_of_nonneg_right (by positivity)

theorem second_rate_ge_one (hσ : 0 ≤ σ) : 1 ≤ 2 + σ - √(1 + σ) := by
  have h : √(1 + σ) ≤ 1 + σ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith only [h]

/-- The same signed Cauchy estimate, with coefficient ξ - 1 in the forcing term. -/
theorem forcing_cauchy (hσ : 0 ≤ σ) (ha : 0 ≤ a * (1 - a))
    (hs : s ≤ √(σ * (a * (1 - a)))) (ξ : ℝ) :
    (ξ - 1) * a + 2 * s ≤ (ξ - 1 + √((ξ - 1) ^ 2 + 4 * σ)) / 2 := by
  have h := unit_cauchy hσ ha hs (ξ - 1) 2 (by norm_num)
  norm_num at h
  linarith only [h]

/-! Combine the finite sums and the scalar estimates without any sign condition on α. -/

theorem pointwise_bounds (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 1)
    (hα : ∑ i, (α i) ^ 2 ≤ a * (1 - a)) :
    let σ := ∑ i, (δ i) ^ 2
    let Xi := (∑ i, δ i) - log (∏ i, (1 + δ i))
    let dotXi := σ - 2 * ∑ i, δ i * α i
    (0 ≤ Xi ∧ Xi ≤ σ / 2 ∧ σ / 2 ≤ (d : ℝ)) ∧
    (σ - √σ ≤ dotXi ∧ Xi - 1 / 2 ≤ dotXi) ∧
    (3 / 2 + 2 * Xi - 1 / 2 * √(1 + 8 * Xi) ≤ 2 - a + dotXi ∧
      1 ≤ 2 - a + dotXi) ∧
    (2 + σ - √(1 + σ) ≤ 3 - 2 * a + dotXi ∧ 1 ≤ 3 - 2 * a + dotXi) := by
  have hXi := Xi_bounds h0 h1
  have hσ := sigma_nonneg δ
  have ha := (sigma_nonneg α).trans hα
  have hs := (le_abs_self _).trans (cauchy_signed δ hα)
  have hd := dotXi_ge hσ ha hs
  have hr := first_rate_sigma hσ ha hs
  have hq := second_rate_sigma hσ ha hs
  exact ⟨hXi, ⟨hd, dotXi_ge_sub_half hσ hXi.2.1 hd⟩,
    ⟨(first_rate_Xi hXi.1 hXi.2.1).trans hr, (first_rate_ge_one hσ).trans hr⟩,
    ⟨hq, (second_rate_ge_one hσ).trans hq⟩⟩

/-! Algebra for applying the two backward estimates. -/

variable {r q C : ℝ}

/-- Product rule arithmetic after substituting the motion equations for r and q. -/
theorem scaled_moment_rates (r q a Xi dotXi : ℝ) :
    6 * ((2 - a) * r - 1) * exp Xi + 6 * r * (exp Xi * dotXi) =
      (2 - a + dotXi) * (6 * r * exp Xi) - 6 * exp Xi ∧
    3 * ((3 - 2 * a) * q - 2 * r) * exp Xi + 3 * q * (exp Xi * dotXi) =
      (3 - 2 * a + dotXi) * (3 * q * exp Xi) - 6 * r * exp Xi := by
  constructor <;> ring

theorem scaled_moment_bounds (hXi : Xi ≤ C)
    (hr0 : 0 ≤ r) (hr : r ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 2) :
    |6 * r * exp Xi| ≤ 6 * exp C ∧ |3 * q * exp Xi| ≤ 6 * exp C := by
  rw [abs_of_nonneg (by positivity : 0 ≤ 6 * r * exp Xi),
    abs_of_nonneg (by positivity : 0 ≤ 3 * q * exp Xi)]
  have he := Real.exp_le_exp.mpr hXi
  exact ⟨mul_le_mul (by linarith only [hr]) he (exp_pos _).le (by norm_num),
    mul_le_mul (by linarith only [hq]) he (exp_pos _).le (by norm_num)⟩

/-- Apply the separate exponential ratio estimate at Xi. -/
theorem first_forcing_le
    (hratio : 24 / 29 ≤ exp (-Xi) * (3 / 2 + 2 * Xi - 1 / 2 * √(1 + 8 * Xi)))
    (hrate : 3 / 2 + 2 * Xi - 1 / 2 * √(1 + 8 * Xi) ≤ 2 - a + dotXi) :
    6 * exp Xi ≤ 29 / 4 * (2 - a + dotXi) := by
  have h := mul_le_mul_of_nonneg_left hratio (exp_pos Xi).le
  rw [← mul_assoc (exp Xi) (exp (-Xi)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul] at h
  linarith only [h, hrate]

theorem second_forcing_le (hr : 6 * r * exp Xi ≤ 29 / 4)
    (hrate : 1 ≤ 3 - 2 * a + dotXi) :
    6 * r * exp Xi ≤ 29 / 4 * (3 - 2 * a + dotXi) := by
  linarith only [hr, hrate]

theorem global_constant_lt_exp_two : (29 : ℝ) / 4 < exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  linarith only [Real.exp_one_gt_d9, sq_nonneg (exp 1 - 27 / 10)]

end Fibers.Pointwise
