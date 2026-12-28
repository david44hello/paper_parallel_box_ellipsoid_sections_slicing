-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Tangent
public import Fibers.Spectral

@[expose] public section
noncomputable section
open Real MeasureTheory Set Matrix
open scoped Matrix

namespace Fibers.Counter

variable {d : ℕ} {x : ℝ} {p : Profile d}

/-- For diagonal profiles the inverse square root is given entrywise. -/
def frame (p : Profile d) (x : ℝ) : Mat d :=
  diagonal fun i => (√(p.M x i i))⁻¹

theorem rates {m : ℝ → Vec d} {b : Vec d}
    (hM : ∀ t, p.M t = diagonal (m t)) (hp : ∀ i, 0 < m x i)
    (hd : ∀ i, p.z x * deriv (fun t => m t i) x = -2 * m x i * b i) :
    (frame p x)ᵀ * p.M x * frame p x = 1 ∧
    Tangent.B p x (frame p x) = diagonal b ∧ p.slopeSq x = ∑ i, b i ^ 2 := by
  have hf : frame p x = diagonal fun i => (√(m x i))⁻¹ := by
    simp only [frame, hM, diagonal_apply_eq]
  have aux (i : Fin d) : (√(m x i))⁻¹ * m x i * (√(m x i))⁻¹ = 1 := by
    have hs := Real.sqrt_pos.mpr (hp i)
    field_simp
    rw [Real.sq_sqrt (hp i).le]
  have hn : (frame p x)ᵀ * p.M x * frame p x = 1 := by
    rw [hf, hM, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    exact aux i
  have hdot : p.dotM x = diagonal (fun i => -2 * m x i * b i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Profile.dotM, of_apply, hM, diagonal_apply_eq]
      exact hd i
    simp [Profile.dotM, hM, hij]
  have hB : Tangent.B p x (frame p x) = diagonal b := by
    rw [Tangent.B, hf, hdot, diagonal_transpose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
      linear_combination b i * aux i
    simp [hij]
  refine ⟨hn, hB, ?_⟩
  calc
    p.slopeSq x = ((Tangent.B p x (frame p x)) ^ 2).trace := by
      rw [Profile.slopeSq, Spectral.trace_pow_normalized hn, Tangent.B,
        smul_pow, trace_smul, smul_eq_mul]
      ring
    _ = _ := by simp only [hB, diagonal_pow, trace_diagonal, Pi.pow_apply]

theorem average {m : ℝ → Vec d} (hM : ∀ t, p.M t = diagonal (m t)) :
    p.A x = diagonal fun i => p.avg x (fun t => m t i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Profile.A, of_apply, hM, diagonal_apply_eq]
  simp [Profile.A, hM, hij, Profile.avg]

theorem slope_ae (hs : ∀ t ∈ p.L.axis, p.slopeSq t = p.a t * (1 - p.a t)) :
    ∀ᵐ t ∂volume.restrict p.L.axis, p.slopeSq t ≤ p.a t * (1 - p.a t) := by
  filter_upwards [ae_restrict_mem (Clock.measurableSet_axis p.L)] with t ht
  exact (hs t ht).le

/-- A continuous tail primitive suffices, even when its derivative formula
is only available before the excluded endpoint. -/
theorem tail_integral {b : ℝ} {F g : ℝ → ℝ} (hx : x < b)
    (hc : Continuous F) (hg : Continuous g) (hz : F b = 0)
    (hd : ∀ t, t < b → HasDerivAt F (-(g t)) t) :
    (∫ t in Ico x b, g t) = F x := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hc.continuousOn
    (fun t ht => hd t ht.2) (hg.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, hz, zero_sub] at h
  exact neg_injective h

end Fibers.Counter
