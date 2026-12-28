-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! Least squares without division by the sample. Multiplying out the two
copies clears the weights x² y² and also treats a possible atom at zero. -/

variable {μ : Measure ℝ} {g m : ℝ → ℝ} {θ : ℝ}

def square (μ : Measure ℝ) (g : ℝ → ℝ) := ∫ x, g x ^ 2 ∂μ

def moment (μ : Measure ℝ) (g : ℝ → ℝ) := ∫ x, x * g x ∂μ

def fit (μ : Measure ℝ) (g : ℝ → ℝ) := moment μ g / square μ id

def residual (μ : Measure ℝ) (g : ℝ → ℝ) (x : ℝ) := g x - fit μ g * x

def loss (μ : Measure ℝ) (g : ℝ → ℝ) := square μ (residual μ g)

theorem loss_nonneg (μ : Measure ℝ) (g : ℝ → ℝ) : 0 ≤ loss μ g :=
  integral_nonneg fun _ => sq_nonneg _

theorem residual_mem (hx : MemLp id 2 μ) (hg : MemLp g 2 μ) :
    MemLp (residual μ g) 2 μ := hg.sub (hx.const_mul (fit μ g))

theorem orthogonal (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) :
    moment μ (residual μ g) = 0 := by
  have he (x : ℝ) : x * residual μ g x = x * g x - fit μ g * id x ^ 2 := by
    simp only [residual, id_eq]
    ring
  unfold moment
  simp_rw [he]
  have hi : Integrable (fun x => x * g x) μ := hx.integrable_mul hg
  rw [integral_sub hi (hx.integrable_sq.const_mul _), integral_const_mul]
  change moment μ g - fit μ g * square μ id = 0
  rw [fit, div_mul_cancel₀ _ hp.ne', sub_self]

private theorem quadratic (hx : MemLp id 2 μ) (hg : MemLp g 2 μ) (A B C : ℝ) :
    (∫ x, A * g x ^ 2 + B * id x ^ 2 - C * (x * g x) ∂μ) =
      A * square μ g + B * square μ id - C * moment μ g := by
  have hi : Integrable (fun x => x * g x) μ := hx.integrable_mul hg
  have ha := hg.integrable_sq.const_mul A
  have hb := hx.integrable_sq.const_mul B
  have hab : Integrable (fun x => A * g x ^ 2 + B * id x ^ 2) μ := ha.add hb
  rw [integral_sub hab (hi.const_mul C), integral_add ha hb]
  simp only [integral_const_mul, square, moment]

theorem expand_square (hx : MemLp id 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    square μ (fun x => a * g x - b * x) =
      a ^ 2 * square μ g + b ^ 2 * square μ id - 2 * a * b * moment μ g := by
  rw [← quadratic hx hg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [id_eq]
  ring

theorem loss_formula (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) :
    loss μ g = square μ g - moment μ g ^ 2 / square μ id := by
  have he := expand_square hx hg 1 (fit μ g)
  simp only [one_mul, one_pow] at he
  unfold loss residual
  rw [he]
  unfold fit
  field_simp
  ring

theorem least_squares (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ)
    (c : ℝ) :
    square μ (fun x => g x - c * x) = loss μ g + (c - fit μ g) ^ 2 * square μ id := by
  have he := expand_square hx hg 1 c
  simp only [one_mul, one_pow] at he
  rw [he, loss_formula hx hp hg]
  unfold fit
  field_simp
  ring

theorem loss_le (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) (c : ℝ) :
    loss μ g ≤ square μ (fun x => g x - c * x) := by
  rw [least_squares hx hp hg]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp.le)

theorem loss_eq_inf (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) :
    loss μ g = ⨅ c : ℝ, square μ (fun x => g x - c * x) := by
  have hm : IsLeast (Set.range fun c : ℝ => square μ (fun x => g x - c * x)) (loss μ g) :=
    ⟨⟨fit μ g, rfl⟩, by rintro _ ⟨c, rfl⟩; exact loss_le hx hp hg c⟩
  exact hm.csInf_eq.symm

def paired (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) :=
  square μ (fun x => y * g x - g y * x)

private theorem paired_eq (hx : MemLp id 2 μ) (hg : MemLp g 2 μ) :
    paired μ g = fun y => square μ id * g y ^ 2 + square μ g * id y ^ 2 -
      (2 * moment μ g) * (y * g y) := by
  funext y
  rw [paired, expand_square hx hg]
  simp only [id_eq]
  ring

theorem paired_int (hx : MemLp id 2 μ) (hg : MemLp g 2 μ) : Integrable (paired μ g) μ := by
  rw [paired_eq hx hg]
  have hi : Integrable (fun x => x * g x) μ := hx.integrable_mul hg
  exact ((hg.integrable_sq.const_mul _).add (hx.integrable_sq.const_mul _)).sub (hi.const_mul _)

theorem two_copies (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) :
    (∫ y, paired μ g y ∂μ) = 2 * square μ id * loss μ g := by
  rw [paired_eq hx hg, quadratic hx hg, loss_formula hx hp hg]
  field_simp
  ring

private theorem cross_le {s : Set ℝ} {r : ℝ → ℝ} (h : ConvexOn ℝ s r) (hs : 0 ∈ s)
    (hz : r 0 = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    y * r x ≤ x * r y := by
  rcases hx0.eq_or_lt with rfl | hxp
  · simp [hz]
  have hyp := hxp.trans_le hxy
  have hi := h.slope_mono hs ⟨hx, ne_of_gt hxp⟩ ⟨hy, ne_of_gt hyp⟩ hxy
  rw [slope_def_field, slope_def_field, hz, sub_zero, sub_zero, sub_zero, sub_zero,
    div_le_div_iff₀ hxp hyp] at hi
  linarith

/-- On each pair the two convexity inequalities bound both signs of the
cross product of center values by the cross product of width deficits. -/
theorem cross_sq_le {s : Set ℝ} (hs : 0 ∈ s) (hg0 : g 0 = 0) (hm0 : m 0 = 0)
    (hplus : ConvexOn ℝ s (fun x => θ * g x + m x))
    (hminus : ConvexOn ℝ s (fun x => θ * g x - m x))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (y * m x - m y * x) ^ 2 ≤ θ ^ 2 * (y * g x - g y * x) ^ 2 := by
  have aux : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ a → a ≤ b →
      (b * m a - m b * a) ^ 2 ≤ θ ^ 2 * (b * g a - g b * a) ^ 2 := by
    intro a ha b hb ha0 hab
    have hp := cross_le hplus hs (by simp [hg0, hm0]) ha hb ha0 hab
    have hn := cross_le hminus hs (by simp [hg0, hm0]) ha hb ha0 hab
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)]
  rcases le_total x y with h | h
  · exact aux x hx y hy hx0 h
  linarith only [aux y hy x hx hy0 h]

/-- The center curvature comparison for an arbitrary square-integrable base law. -/
theorem center_loss_le {s : Set ℝ} (hs : 0 ∈ s) (hsupp : ∀ᵐ x ∂μ, x ∈ s ∧ 0 ≤ x)
    (hx : MemLp id 2 μ) (hp : 0 < square μ id) (hg : MemLp g 2 μ) (hm : MemLp m 2 μ)
    (hg0 : g 0 = 0) (hm0 : m 0 = 0)
    (hplus : ConvexOn ℝ s (fun x => θ * g x + m x))
    (hminus : ConvexOn ℝ s (fun x => θ * g x - m x)) :
    loss μ m ≤ θ ^ 2 * loss μ g := by
  have hc : ∀ᵐ y ∂μ, paired μ m y ≤ θ ^ 2 * paired μ g y := by
    filter_upwards [hsupp] with y hy
    unfold paired square
    rw [← integral_const_mul]
    refine integral_mono_ae ((hm.const_mul y |>.sub (hx.const_mul (m y))).integrable_sq)
      (((hg.const_mul y |>.sub (hx.const_mul (g y))).integrable_sq).const_mul _) ?_
    filter_upwards [hsupp] with x hx'
    exact cross_sq_le hs hg0 hm0 hplus hminus hx'.1 hy.1 hx'.2 hy.2
  have hi := integral_mono_ae (paired_int hx hm) ((paired_int hx hg).const_mul _) hc
  rw [integral_const_mul, two_copies hx hp hm, two_copies hx hp hg] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2 * square μ id by positivity)
  linarith only [hi]

end Fibers.Stability
