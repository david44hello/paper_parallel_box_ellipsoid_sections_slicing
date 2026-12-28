-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Cubic

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

noncomputable section
namespace Fibers

private theorem unit_projection (u v b s : ℝ) (hs : 0 ≤ s)
    (hu : 0 ≤ 1 - u^2) (hv : v^2 ≤ 4*s*(1 - u^2)) :
    b*u + v ≤ √(b^2 + 4*s) := by
  have hm : (b*u+v)^2 ≤ b^2+4*s := by
    rcases hu.eq_or_lt with he | he
    · rw [← he, mul_zero] at hv
      have hv0 : v = 0 := by nlinarith
      rw [hv0, add_zero, mul_pow, show u^2 = 1 by linarith, mul_one]
      linarith
    · apply le_of_mul_le_mul_left _ he
      nlinarith only [hv, sq_nonneg (b*(1-u^2)-u*v)]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hm)

/-- The diagonal entries used against the spectral increments may have either sign. -/
theorem slope_cauchy {a s x t : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hs : 0 ≤ s)
    (ht : t^2 ≤ s * (a*(1-a))) :
    (x-1)*a + 2*t ≤ (x-1 + Real.sqrt ((x-1)^2 + 4*s))/2 := by
  have h := unit_projection (2*a-1) (4*t) (x-1) s hs
    (by nlinarith) (by nlinarith only [ht])
  linarith

def slack (x s a t P : ℝ) : ℝ :=
  6-4*x+x^2+s+(1-x)*a-2*t-6/P

theorem slack_nonneg {x s a t P : ℝ}
    (hx : 0 ≤ x) (hx₂ : x ≤ 2) (hs : 0 ≤ s) (hs₁ : s ≤ x) (hs₂ : s ≤ x^2)
    (ha : 0 ≤ a) (hb : a ≤ 1) (ht : t^2 ≤ s*(a*(1-a)))
    (hP : (if s/x = 0 then Real.exp x else (1+s/x) ^ (x/(s/x))) ≤ P) :
    0 ≤ slack x s a t P ∧
    (slack x s a t P = 0 → (x = 0 ∧ s = 0) ∨ (x = 1 ∧ s = 1)) := by
  let l := s/x
  have hl : 0 ≤ l := div_nonneg hs hx
  have hxL : x*l = s := by
    rcases hx.eq_or_lt with h | h
    · linarith [show x*l = 0 by rw [← h, zero_mul]]
    exact mul_div_cancel₀ s h.ne'
  have hlx : l ≤ x := by
    rcases hx.eq_or_lt with h | h
    · simp [l, ← h]
    exact (div_le_iff₀ h).mpr (by nlinarith)
  have hl₁ : l ≤ 1 := by
    rcases hx.eq_or_lt with h | h
    · simp [l, ← h]
    exact (div_le_iff₀ h).mpr (by linarith)
  have hp : 0 < (if l = 0 then Real.exp x else (1+l) ^ (x/l)) := by split <;> positivity
  have h6 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) hp hP
  have hc := Cubic.cubic hx hx₂ hl hl₁ hlx
  dsimp only at hc
  simp only [mul_assoc 4 x l, hxL] at hc
  have hu := slope_cauchy (x := x) ha hb hs ht
  unfold slack
  constructor
  · linarith only [hc.1, hu, h6]
  · intro he
    rcases hc.2.mp (by linarith only [hc.1, hu, h6, he]) with h | h
    · exact Or.inl ⟨h.1, by rw [← hxL, h.1, zero_mul]⟩
    · exact Or.inr ⟨h.1, by rw [← hxL, h.1, h.2, one_mul]⟩

end Fibers
