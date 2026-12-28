-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Clock

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace Fibers
namespace Clock

variable {d : ℕ} {p : Profile d} {τ s : ℝ}

theorem clock_add_sub_nonneg (reg : p.Regular) (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    0 ≤ p.clock (τ + s) - p.clock τ :=
  sub_nonneg.mpr ((strictMonoOn_clock reg).monotoneOn hτ (add_nonneg hτ hs)
    (le_add_of_nonneg_right hs))

theorem clock_add_sub_le (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0))
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    p.clock (τ + s) - p.clock τ ≤ s * p.z (p.clock τ) := by
  have hc : ContinuousOn (fun w => p.z (p.clock (τ + w))) (Ici 0) :=
    (continuousOn_z_clock reg).comp (continuous_const.add continuous_id).continuousOn
      (fun _ hw => add_nonneg hτ hw)
  have hi : IntervalIntegrable (fun w => p.z (p.clock (τ + w))) volume 0 s :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hs]; exact hc.mono Icc_subset_Ici_self)
  rw [clock_add_sub reg hτ hs]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..s, p.z (p.clock τ) :=
      intervalIntegral.integral_mono_on hs hi intervalIntegrable_const fun w hw =>
        hz hτ (add_nonneg hτ hw.1) (le_add_of_nonneg_right hw.1)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem integrableOn_exp_pow (n : ℕ) :
    IntegrableOn (fun s : ℝ => exp (-s) * s ^ n) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [add_sub_cancel_right, rpow_natCast] using
    Real.GammaIntegral_convergent (show 0 < (n : ℝ) + 1 by positivity)

private theorem integral_exp_pow (n : ℕ) :
    (∫ s in Ici (0 : ℝ), exp (-s) * s ^ n) = n.factorial := by
  rw [integral_Ici_eq_integral_Ioi, ← Real.Gamma_nat_eq_factorial,
    Real.Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, rpow_natCast]

/-- In elapsed time the displacement is between zero and s times the initial
inverse hazard. Integrating its powers gives a factorial bound on every tail. -/
theorem clock_increment_moment (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0))
    (hτ : 0 ≤ τ) (n : ℕ) :
    IntegrableOn (fun t => p.h t * (t - p.clock τ) ^ n) (p.L.tail (p.clock τ)) ∧
    p.avg (p.clock τ) (fun t => (t - p.clock τ) ^ n) ≤
      n.factorial * p.z (p.clock τ) ^ n := by
  let F := fun s => exp (-s) * (p.clock (τ + s) - p.clock τ) ^ n
  let G := fun s => exp (-s) * s ^ n * p.z (p.clock τ) ^ n
  have hG : IntegrableOn G (Ici 0) :=
    Integrable.mul_const (integrableOn_exp_pow n) _
  have hle : ∀ s ∈ Ici (0 : ℝ), F s ≤ G s := by
    intro s hs
    have h := pow_le_pow_left₀ (clock_add_sub_nonneg reg hτ hs)
      (clock_add_sub_le reg hz hτ hs) n
    rw [mul_pow] at h
    simpa only [F, G, mul_assoc] using mul_le_mul_of_nonneg_left h (exp_pos (-s)).le
  have hc : ContinuousOn (fun s => p.clock (τ + s)) (Ici 0) :=
    fun s hs => (hasDerivWithinAt_clock_add reg hτ s hs).continuousWithinAt
  have hF : IntegrableOn F (Ici 0) := by
    have hFc : ContinuousOn F (Ici 0) :=
      (Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
        ((hc.sub continuousOn_const).pow n)
    refine Integrable.mono' hG (hFc.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hpos : 0 ≤ F s :=
      mul_nonneg (exp_pos _).le (pow_nonneg (clock_add_sub_nonneg reg hτ hs) _)
    rw [Real.norm_of_nonneg hpos]
    exact hle s hs
  refine ⟨(integrableOn_clock_iff reg hτ (fun t => (t - p.clock τ) ^ n)).mpr hF, ?_⟩
  rw [avg_clock reg hτ]
  calc
    _ ≤ ∫ s in Ici (0 : ℝ), G s := setIntegral_mono_on hF hG measurableSet_Ici hle
    _ = _ := by
      unfold G
      rw [integral_mul_const, integral_exp_pow]

theorem integrableOn_h_mul_pow (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0))
    (n : ℕ) : IntegrableOn (fun t => p.h t * t ^ n) p.L.axis := by
  simpa only [clock_zero reg, sub_zero, Length.axis] using
    (clock_increment_moment reg hz le_rfl n).1

theorem integrableOn_h_mul_id (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0)) :
    IntegrableOn (fun t => p.h t * t) p.L.axis := by
  simpa only [pow_one] using integrableOn_h_mul_pow reg hz 1

theorem integrableOn_h_mul_sq (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0)) :
    IntegrableOn (fun t => p.h t * t ^ 2) p.L.axis :=
  integrableOn_h_mul_pow reg hz 2

private theorem avg_clock_sub (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0))
    {x : ℝ} (hx : x ∈ p.L.axis) :
    p.avg x (fun t => t - x) = p.avg x id - x := by
  have ht : p.L.tail x ⊆ p.L.axis := by
    rw [tail_eq_inter _ (axis_nonneg hx)]
    exact inter_subset_right
  have h₀ := (integrableOn_h reg).mono_set ht
  have h₁ := (integrableOn_h_mul_id reg hz).mono_set ht
  have hm := (mass_pos reg hx).ne'
  have heq : (fun t => p.h t * (t - x)) = (fun t => p.h t * t - x * p.h t) := by
    funext t
    ring
  unfold Profile.avg
  rw [heq, integral_sub h₁ (Integrable.const_mul h₀ x), integral_const_mul]
  simp only [id_eq]
  unfold Profile.mass at *
  field_simp

private theorem avg_clock_sub_sq (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0))
    {x : ℝ} (hx : x ∈ p.L.axis) :
    p.avg x (fun t => (t - x) ^ 2) = p.avg x (fun t => t ^ 2) - 2 * x * p.avg x id + x ^ 2 := by
  have ht : p.L.tail x ⊆ p.L.axis := by
    rw [tail_eq_inter _ (axis_nonneg hx)]
    exact inter_subset_right
  have h₀ := (integrableOn_h reg).mono_set ht
  have h₁ := (integrableOn_h_mul_id reg hz).mono_set ht
  have h₂ := (integrableOn_h_mul_sq reg hz).mono_set ht
  have hm := (mass_pos reg hx).ne'
  have heq : (fun t => p.h t * (t - x) ^ 2) =
      (fun t => p.h t * t ^ 2 - 2 * x * (p.h t * t) + x ^ 2 * p.h t) := by
    funext t
    ring
  have hlin := Integrable.const_mul h₁ (2 * x)
  have hdiff : IntegrableOn (fun t => p.h t * t ^ 2 - 2 * x * (p.h t * t)) (p.L.tail x) :=
    Integrable.sub h₂ hlin
  unfold Profile.avg
  rw [heq, integral_add hdiff (Integrable.const_mul h₀ (x ^ 2)),
    integral_sub h₂ hlin, integral_const_mul, integral_const_mul]
  simp only [id_eq]
  unfold Profile.mass at *
  field_simp

theorem r_le_one (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0)) (hτ : 0 ≤ τ) :
    (p.avg (p.clock τ) id - p.clock τ) / p.z (p.clock τ) ≤ 1 := by
  have hx := clock_mem reg hτ
  rw [div_le_iff₀ (z_pos reg hx), ← avg_clock_sub reg hz hx]
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using
    (clock_increment_moment reg hz hτ 1).2

theorem q_le_two (reg : p.Regular) (hz : AntitoneOn (p.z ∘ p.clock) (Ici 0)) (hτ : 0 ≤ τ) :
    (p.avg (p.clock τ) (fun t => t ^ 2) - 2 * p.clock τ * p.avg (p.clock τ) id +
      p.clock τ ^ 2) / p.z (p.clock τ) ^ 2 ≤ 2 := by
  have hx := clock_mem reg hτ
  rw [div_le_iff₀ (pow_pos (z_pos reg hx) 2), ← avg_clock_sub_sq reg hz hx]
  simpa only [show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat] using
    (clock_increment_moment reg hz hτ 2).2

end Clock
end Fibers
