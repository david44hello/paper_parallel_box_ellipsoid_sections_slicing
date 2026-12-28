-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

variable {d : ℕ} {A : Length} {F m : ℝ → Vec d}

/-- A supporting slope for the upper graph at zero. -/
def shearSlope (A : Length) (F m : ℝ → Vec d) (i : Fin d) : ℝ :=
  sSup ((fun x => (F x i + m x i - 1) / x) '' (A.axis ∩ Ioi 0))

private theorem center_zero (hc : Compatible A F m) (h0 : A.valid) (i : Fin d) : m 0 i = 0 := by
  have h := congrFun (hc.1 0 (by simpa using (show 0 ∈ A.axis from h0))) i
  simp only [neg_zero, Pi.neg_apply] at h
  linarith

/-- The right secants lie below every left secant by concavity across zero.
Oddness then gives the two bounds for the same choice of slope. -/
theorem shear_pos (hc : Compatible A F m) (h0 : A.valid) (hf : ∀ i, F 0 i = 1)
    (i : Fin d) {x : ℝ} (hx : x ∈ A.axis) (hx0 : 0 ≤ x) :
    |m x i - shearSlope A F m i * x| ≤ 1 - F x i := by
  rcases hx0.eq_or_lt with rfl | h
  · simp [hf, center_zero hc h0]
  have hleft : |-x| ∈ A.axis := by rwa [abs_neg, abs_of_pos h]
  let S := (fun y => (F y i + m y i - 1) / y) '' (A.axis ∩ Ioi 0)
  have hub : (1 - F x i + m x i) / x ∈ upperBounds S := by
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    have hy' : |y| ∈ A.axis := by rwa [abs_of_pos hy0]
    have ha := (hc.2 i).1.slope_anti_adjacent hleft hy' (neg_lt_zero.mpr h)
      (show 0 < y from hy0)
    simp only [abs_neg, abs_of_pos h, abs_of_pos (show 0 < y from hy0), abs_zero,
      hc.1 x (by rwa [abs_of_pos h]), hf, Pi.neg_apply, center_zero hc h0,
      add_zero, sub_zero, zero_sub, neg_neg] at ha
    rw [show 1 - F x i + m x i = 1 - (F x i + -m x i) by ring]
    exact ha
  have hm : (F x i + m x i - 1) / x ∈ S := ⟨x, ⟨hx, h⟩, rfl⟩
  have ha := (div_le_iff₀ h).mp (le_csSup ⟨_, hub⟩ hm)
  have hb := (le_div_iff₀ h).mp (csSup_le ⟨_, hm⟩ hub)
  change |m x i - sSup S * x| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ha, hb]

theorem shear (hc : Compatible A F m) (h0 : A.valid) (hf : ∀ i, F 0 i = 1)
    (i : Fin d) {x : ℝ} (hx : |x| ∈ A.axis) :
    |m x i - shearSlope A F m i * x| ≤ 1 - F |x| i := by
  have hs := shear_pos hc h0 hf i hx (abs_nonneg x)
  rcases le_total 0 x with h | h
  · simpa only [abs_of_nonneg h] using hs
  rw [abs_of_nonpos h, hc.1 x hx, Pi.neg_apply, mul_neg, ← neg_sub', abs_neg] at hs
  rwa [abs_of_nonpos h]

theorem shear_box (hc : Compatible A F m) (h0 : A.valid) (hf : ∀ i, F 0 i = 1)
    (i : Fin d) {x y : ℝ} (hx : |x| ∈ A.axis) (hy : |y - m x i| ≤ F |x| i) :
    |y - shearSlope A F m i * x| ≤ 1 := by
  exact (abs_sub_le _ (m x i) _).trans ((add_le_add hy (shear hc h0 hf i hx)).trans
    (by linarith))

end Fibers.TVScalar
