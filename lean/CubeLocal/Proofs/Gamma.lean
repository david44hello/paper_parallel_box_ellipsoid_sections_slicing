-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Tail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private theorem gamma_nat_integral (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ k) = (k.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial k, Real.Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

theorem gamma_nat_integrable (k : ℕ) :
    IntegrableOn (fun t => Real.exp (-t) * t ^ k) (Ioi (0 : ℝ)) := by
  by_contra h
  have h' := gamma_nat_integral k
  rw [integral_undef h] at h'
  exact (by positivity : 0 < (k.factorial : ℝ)).ne h'

/-- The comparison integral vanishes because the next gamma moment is n + 1 times
the preceding one. This argument applies to the cumulative volume of a shell. -/
private theorem kernel_gamma (n : ℕ) :
    IntegrableOn (fun t => shellKernel n t * t ^ n) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), shellKernel n t * t ^ n) = 0 := by
  have he : (fun t => shellKernel n t * t ^ n) =
      (fun t : ℝ => Real.exp (-t) * t ^ (n + 1) -
        ((n : ℝ) + 1) * (Real.exp (-t) * t ^ n)) := by
    ext t
    unfold shellKernel
    ring
  rw [he]
  have h₁ := gamma_nat_integrable (n + 1)
  have h₂ := (gamma_nat_integrable n).const_mul ((n : ℝ) + 1)
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_const_mul, gamma_nat_integral, gamma_nat_integral,
    Nat.factorial_succ]
  push_cast
  ring

/-- If the shell volume divided by t^n decreases, a single crossing at n + 1
controls the mean excess log density. No derivative of the volume is required. -/
theorem kernel_nonpos {n : ℕ} (J : ℝ → ℝ)
    (hmono : ∀ {s t : ℝ}, 0 < s → s ≤ t → J t * s ^ n ≤ J s * t ^ n)
    (hint : IntegrableOn (fun t => shellKernel n t * J t) (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), shellKernel n t * J t) ≤ 0 := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have hap : 0 < a ^ n := pow_pos ha _
  obtain ⟨hi, hz⟩ := kernel_gamma n
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), (J a / a ^ n) * (shellKernel n t * t ^ n) := by
        refine setIntegral_mono_on hint (hi.const_mul _) measurableSet_Ioi ?_
        intro t ht
        change 0 < t at ht
        rw [mul_left_comm (J a / a ^ n), div_mul_eq_mul_div]
        rcases le_total t a with h | h
        · exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hap).mpr (hmono ht h))
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos _).le)
        · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hap).mpr (hmono ha h))
            (mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le)
    _ = 0 := by rw [integral_const_mul, hz, mul_zero]

theorem tail_of_shell_bounds {n : ℕ} (f : Density n) {u : ℝ} (hu : 0 < u)
    (hs : ∀ {s t : ℝ}, 0 < s → s ≤ t →
      vol (shell f u t) * s ^ n ≤ vol (shell f u s) * t ^ n)
    (hi : IntegrableOn (fun t => shellKernel n t * vol (shell f u t)) (Ioi (0 : ℝ)))
    (he : (∫ x, tailExcess f u x) = u * ∫ t in Ioi (0 : ℝ), shellKernel n t * vol (shell f u t)) :
    (∫ x, tailExcess f u x) ≤ 0 := by
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hu.le (kernel_nonpos (fun t => vol (shell f u t)) hs hi)

end CubeLocal
