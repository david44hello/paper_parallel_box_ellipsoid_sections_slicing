-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCertPolynomial
@[expose] public section

namespace Fibers.BendCert
noncomputable section

/-- Density before normalization for n-1 unit slopes and the slope b. -/
def density (n : ℕ) (b z : ℝ) := (1-z)^(n-1) * (1-b*z)

def mass (n : ℕ) (b : ℝ) := ∫ z in (0:ℝ)..1, density n b z
def momentOne (n : ℕ) (b : ℝ) := ∫ z in (0:ℝ)..1, z * density n b z
def momentTwo (n : ℕ) (b : ℝ) := ∫ z in (0:ℝ)..1, z^2 * density n b z
def widthMoment (n : ℕ) (b v : ℝ) := ∫ z in (0:ℝ)..1, (1-v*z)^2 * density n b z

private theorem int_pow (j : ℕ) : (∫ z in (0:ℝ)..1, (1-z)^j) = 1 / ((j : ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^j), integral_pow]
  simp

/-- For k = 0, 1, 2, use the two powers of (1-z) in the mixture. -/
private theorem moment_aux {n : ℕ} (hn : 2 ≤ n) (b : ℝ) (k : ℕ) :
    (∫ z in (0:ℝ)..1, (1-z)^k * density n b z) =
    (1-b) / ((n : ℝ)+k) + b / ((n : ℝ)+k+1) := by
  have eq (z : ℝ) : (1-z)^k * density n b z =
      (1-b) * (1-z)^(n-1+k) + b * (1-z)^(n-1+k+1) := by
    rw [density, pow_succ, pow_add]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_pow, int_pow]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  ring

private theorem linear_moment (n : ℕ) (b : ℝ) :
    (∫ z in (0:ℝ)..1, (1-z) * density n b z) = mass n b - momentOne n b := by
  simp_rw [sub_mul, one_mul]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold density; fun_prop)]
  rfl

theorem widthMoment_eq (n : ℕ) (b v : ℝ) :
    widthMoment n b v = mass n b - 2 * v * momentOne n b + v^2 * momentTwo n b := by
  have eq (z : ℝ) : (1-v*z)^2 * density n b z =
      density n b z - 2 * v * (z * density n b z) + v^2 * (z^2 * density n b z) := by ring
  unfold widthMoment
  simp_rw [eq]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold density; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold density; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- Inverse to the substitution of the paper, in a form that also proves u > 0. -/
theorem slope_param {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (hb' : b < 1) :
    ∃ u : ℝ, 0 < u ∧ b = c n u / E₀ n u := by
  let u := n*b/((n+1)*(1-b))
  have hu : 0 < u := div_pos (by positivity) (by have := sub_pos.mpr hb'; positivity)
  have he : 0 < E₀ n u := by unfold E₀; positivity
  refine ⟨u, hu, (eq_div_iff he.ne').mpr ?_⟩
  have h : 0 < 1 - b := sub_pos.mpr hb'
  unfold c E₀ u
  field_simp
  ring

set_option maxHeartbeats 1500000 in
/-- The three unnormalized integrals in the last slope case. -/
theorem moments_eq {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    let b := c (n : ℝ) u / E₀ (n : ℝ) u
    let P := D₀ u / E₀ (n : ℝ) u
    mass n b = P ∧ momentOne n b = (S₁ (n : ℝ) u / W (n : ℝ) u) * P ∧
      momentTwo n b = (T₁ (n : ℝ) u / W (n : ℝ) u) * P := by
  intro b P
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : 0 < E₀ (n : ℝ) u := by unfold E₀; positivity
  have hw : 0 < W (n : ℝ) u := by unfold W D₀; positivity
  have h0 := moment_aux hn b 0
  have h1 := moment_aux hn b 1
  have h2 := moment_aux hn b 2
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h0
  simp only [pow_one, Nat.cast_one, linear_moment] at h1
  have hw2 := widthMoment_eq n b 1
  unfold widthMoment at hw2
  simp only [one_mul, mul_one, one_pow] at hw2
  rw [hw2] at h2
  have hm : mass n b = P := by
    rw [mass, h0]
    unfold b P
    field_simp
    unfold E₀ D₀ c
    ring
  have hs : momentOne n b = (S₁ (n : ℝ) u / W (n : ℝ) u) * P := by
    rw [hm] at h1
    have e : momentOne n b = P - ((1-b) / ((n:ℝ)+1) + b / ((n:ℝ)+1+1)) := by
      linarith only [h1]
    rw [e]
    unfold b P
    field_simp
    unfold E₀ c S₁ W D₀
    ring
  refine ⟨hm, hs, ?_⟩
  rw [hm, hs, add_comm, ← eq_sub_iff_add_eq] at h2
  rw [h2]
  unfold b P
  push_cast
  field_simp
  unfold E₀ c S₁ T₁ W D₀
  ring

end
end Fibers.BendCert
