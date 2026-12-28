-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Xi

open MeasureTheory

noncomputable def jensenLog (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.log (1 + x) / x

theorem jensenLog_zero : jensenLog 0 = 1 := by
  simp [jensenLog]

theorem mul_jensenLog (x : ℝ) :
    x * jensenLog x = Real.log (1 + x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [jensenLog, ite_eq_right hx, mul_div_cancel₀ _ hx]

private theorem kernel_pos {x t : ℝ} (hx : -1 < x) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < 1 + t*x := by
  rcases le_total 0 x with h | h
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.1 h)
  · nlinarith [ht.2]

theorem jensenKernel_intervalIntegrable {x : ℝ} (hx : -1 < x) :
    IntervalIntegrable (fun t : ℝ => (1 + t * x)⁻¹) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => 1 + t * x) := by
    fun_prop
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine hc.continuousOn.inv₀ ?_
  intro t ht
  exact (kernel_pos hx ht).ne'

theorem jensenLog_eq_integral {x : ℝ} (hx : -1 < x) :
    jensenLog x = ∫ t in (0 : ℝ)..1, (1 + t * x)⁻¹ := by
  by_cases hx0 : x = 0
  · simp [hx0, jensenLog_zero, intervalIntegral.integral_const]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.log (1 + s * x))
        (x * (1 + t * x)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hn : 1 + t * x ≠ 0 :=
      (kernel_pos hx ht).ne'
    simpa only [one_mul, div_eq_mul_inv] using
      ((((hasDerivAt_id' t).mul_const x).const_add (1 : ℝ)).log hn)
  apply mul_left_cancel₀ hx0
  rw [mul_jensenLog, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((jensenKernel_intervalIntegrable hx).const_mul x)]
  simp

theorem jensen_reciprocal_sq_le {u v a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 2 ≤ (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) := by
  calc
    (a + b) ^ 2
        ≤ (a + b) ^ 2 + a * b * (u - v) ^ 2 / (u * v) :=
      le_add_of_nonneg_right (by positivity)
    _ = (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) := by
      field_simp [hu.ne', hv.ne']
      ring

theorem convexOn_jensenLog_full :
    ConvexOn ℝ (Set.Ioi (-1)) jensenLog := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change -1 < x at hx
  change -1 < y at hy
  simp only [smul_eq_mul]
  have hz : -1 < a * x + b * y :=
    (convex_Ioi (-1 : ℝ) (𝕜 := ℝ)) hx hy ha hb hab
  have hxa := (jensenKernel_intervalIntegrable hx).const_mul a
  have hyb := (jensenKernel_intervalIntegrable hy).const_mul b
  rw [jensenLog_eq_integral hz, jensenLog_eq_integral hx,
    jensenLog_eq_integral hy,
    ← intervalIntegral.integral_const_mul a,
    ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add hxa hyb]
  refine intervalIntegral.integral_mono_on zero_le_one
    (jensenKernel_intervalIntegrable hz) (hxa.add hyb) ?_
  intro t ht
  have hu := kernel_pos hx ht
  have hv := kernel_pos hy ht
  have hw := kernel_pos hz ht
  have he :
      1 + t * (a * x + b * y) =
        a * (1 + t * x) + b * (1 + t * y) := by
    linear_combination -hab
  rw [inv_le_iff_one_le_mul₀' hw, he]
  simpa only [hab, one_pow] using
    jensen_reciprocal_sq_le hu hv ha hb

theorem convexOn_jensenLog : ConvexOn ℝ (Set.Ici 0) jensenLog :=
  convexOn_jensenLog_full.subset (fun _ hx => lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) hx)
    (convex_Ici _)

theorem jensen_log_sum {ι : Type*} [Fintype ι]
    (δ : ι → ℝ) {D ξ : ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hD : 0 ≤ D)
    (hξ : ξ = (∑ i, δ i) + D) :
    ξ * jensenLog ((∑ i, (δ i) ^ 2) / ξ) ≤
      D + ∑ i, Real.log (1 + δ i) := by
  have hξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hδ i) hD
  rcases hξ0.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact add_nonneg hD
      (Finset.sum_nonneg fun i _ =>
        Real.log_nonneg (le_add_of_nonneg_right (hδ i)))
  have hw : D / ξ + (∑ i, δ i / ξ) = 1 := by
    rw [← Finset.sum_div, ← add_div, add_comm D, ← hξ, div_self hp.ne']
  have hj := convexOn_jensenLog.map_add_sum_le
    (t := Finset.univ) (w := fun i => δ i / ξ)
    (p := δ) (v := D / ξ) (q := (0 : ℝ))
    (fun i _ => div_nonneg (hδ i) hp.le)
    hw
    (fun i _ => Set.mem_Ici.mpr (hδ i))
    (div_nonneg hD hp.le)
    (Set.mem_Ici.mpr le_rfl)
  have hmean :
      (∑ i, δ i / ξ * δ i) = (∑ i, (δ i) ^ 2) / ξ := by
    simp only [Finset.sum_div, div_mul_eq_mul_div, pow_two]
  have hvalue :
      (∑ i, δ i / ξ * jensenLog (δ i)) =
        (∑ i, Real.log (1 + δ i)) / ξ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [div_mul_eq_mul_div, mul_jensenLog]
  simp only [smul_eq_mul, mul_zero, zero_add, jensenLog_zero, mul_one] at hj
  rw [hmean, hvalue, ← add_div] at hj
  exact (le_div_iff₀' hp).mp hj

theorem jensenF_eq_exp (ξ ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (if ℓ = 0 then Real.exp ξ else (1 + ℓ) ^ (ξ / ℓ : ℝ)) =
      Real.exp (ξ * jensenLog ℓ) := by
  by_cases h0 : ℓ = 0
  · simp [h0, jensenLog_zero]
  · have hp : 0 < 1 + ℓ := by positivity
    rw [ite_eq_right h0, Real.rpow_def_of_pos hp, jensenLog, ite_eq_right h0]
    apply congrArg Real.exp
    ring

theorem jensen_F_le_P {d : ℕ} (δ : Fin d → ℝ)
    {D ξ σ ℓ P : ℝ}
    (hδ : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 ≤ D)
    (hξ : ξ = (∑ i, δ i) + D)
    (hσ : σ = ∑ i, (δ i) ^ 2)
    (hℓ : ℓ = σ / ξ)
    (hP : P = Real.exp D * ∏ i, (1 + δ i)) :
    (if ℓ = 0 then Real.exp ξ else (1 + ℓ) ^ (ξ / ℓ : ℝ)) ≤ P := by
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => (hδ i).1
  have hξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hδ0 i) hD
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (δ i)
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact div_nonneg hσ0 hξ0
  have hj : ξ * jensenLog ℓ ≤ D + ∑ i, Real.log (1 + δ i) := by
    rw [hℓ, hσ]
    exact jensen_log_sum δ hδ0 hD hξ
  have hexp (i : Fin d) : Real.exp (Real.log (1 + δ i)) = 1 + δ i :=
    Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hδ0 i))
  calc
    (if ℓ = 0 then Real.exp ξ else (1 + ℓ) ^ (ξ / ℓ : ℝ))
        = Real.exp (ξ * jensenLog ℓ) := jensenF_eq_exp ξ ℓ hℓ0
    _ ≤ Real.exp (D + ∑ i, Real.log (1 + δ i)) :=
      Real.exp_le_exp.mpr hj
    _ = P := by
      simp only [hP, Real.exp_add, Real.exp_sum, hexp]

end Fibers.Xi
