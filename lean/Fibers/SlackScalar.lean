-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Scalar
public import Fibers.SlackCert

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Cubic

/- The scalar comparison in Fibers.Cubic has private intermediate lemmas.
We retain its logarithm and exponential estimates to keep the polynomial
remainder through the last division. -/
private theorem log_lower {l : ℝ} (hl : 0 ≤ l) :
    2 * (l / (2 + l)) + 2 / 3 * (l / (2 + l)) ^ 3 ≤ log (1 + l) := by
  have hs := Real.hasSum_log_one_add hl
  have h := hs.summable.sum_le_tsum (Finset.range 2) (by intro i _; positivity)
  rw [hs.tsum_eq, add_comm l 2] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem exp_lower {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 + b + b ^ 2 / 2 + b ^ 3 / 6 + c ≤ exp (b + c) := by
  have h := Real.sum_le_exp_of_nonneg (add_nonneg hb hc) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h₂ : b ^ 2 ≤ (b + c) ^ 2 := by gcongr; linarith
  have h₃ : b ^ 3 ≤ (b + c) ^ 3 := by gcongr; linarith
  linarith

private theorem power_lower {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) :
    (1 + l) * exp (2 * (x - l) / (2 + l) + 2 * (x - l) * l ^ 2 / (3 * (2 + l) ^ 3)) ≤
      if l = 0 then exp x else (1 + l) ^ (x / l) := by
  split_ifs with h
  · subst l
    norm_num
  have hp : 0 < l := lt_of_le_of_ne hl (Ne.symm h)
  have hone : 0 < 1 + l := by positivity
  have hlog := mul_le_mul_of_nonneg_left (log_lower hl) (div_nonneg (sub_nonneg.mpr hlx) hl)
  rw [Real.rpow_def_of_pos hone, ← Real.exp_log hone, ← Real.exp_add, Real.log_exp,
    Real.exp_le_exp]
  calc
    _ = log (1 + l) + (x - l) / l *
        (2 * (l / (2 + l)) + 2 / 3 * (l / (2 + l)) ^ 3) := by field_simp
    _ ≤ log (1 + l) + (x - l) / l * log (1 + l) := add_le_add_right hlog _
    _ = _ := by field_simp; ring

/- With m = 1 the paper's F₀ has numerator C and denominator 3(2+l)³. -/
private theorem F_lower {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) :
    C 1 l x / (3 * (2 + l) ^ 3) ≤
      if l = 0 then exp x else (1 + l) ^ (x / l) := by
  have hw := sub_nonneg.mpr hlx
  let b := 2 * (x - l) / (2 + l)
  let c := 2 * (x - l) * l ^ 2 / (3 * (2 + l) ^ 3)
  have h := exp_lower (b := b) (c := c) (by unfold b; positivity) (by unfold c; positivity)
  refine le_trans ?_ (power_lower hl hlx)
  calc
    _ = (1 + l) * (1 + b + b ^ 2 / 2 + b ^ 3 / 6 + c) := by
      unfold C Y b c
      rw [mul_one]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem cert_positive {x l : ℝ} (hx : 0 < x) (hx₂ : x ≤ 2)
    (hl : 0 ≤ l) (hl₁ : l ≤ 1) (hlx : l ≤ x) :
    0 < A 1 l x ∧ remainder 1 l x ≤ B 1 l x := by
  have hx₆ : 0 < x ^ 6 := by positivity
  rcases le_total x 1 with h | h
  · have h1 := (lower_cert (sub_nonneg.mpr h) hl (sub_nonneg.mpr hlx)).1
    have h2 := cert1 (sub_nonneg.mpr h) hl (sub_nonneg.mpr hlx)
    dsimp only at h2
    rw [show 1 - x + l + (x - l) = 1 by ring, show l + (x - l) = x by ring] at h1 h2
    exact ⟨hx₆.trans_le h1, h2⟩
  rcases le_total (x + l) 2 with hs | hs
  · have h1 := (middle_cert hl (sub_nonneg.mpr h) (sub_nonneg.mpr hs)).1
    have h2 := cert2 hl (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
    dsimp only at h2
    rw [show l + (x - 1) + (2 - (x + l)) = 1 by ring, show 1 + (x - 1) = x by ring] at h1 h2
    exact ⟨hx₆.trans_le h1, h2⟩
  have h1 := (upper_cert (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hs)).1
  have h2 := cert3 (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hs)
  dsimp only at h2
  rw [show 2 - x + (1 - l) + (x + l - 2) = 1 by ring,
    show 1 + (1 - l) + (x + l - 2) = x by ring,
    show 2 - x + (x + l - 2) = l by ring] at h1 h2
  exact ⟨hx₆.trans_le h1, h2⟩

private theorem root_bound {x l T : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (hT : 0 < T) (hp : 0 ≤ T * (T - x + 1) - x * l) :
    (x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 ≤ T ∧
    ((x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 = T → T * (T - x + 1) - x * l = 0) := by
  have h₁ : 0 ≤ T - x + 1 :=
    nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hx.le hl]) hT
  have hs : √((x - 1) ^ 2 + 4 * x * l) ≤ 2 * T - (x - 1) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨by linarith, fun h ↦ ?_⟩
  have he : √((x - 1) ^ 2 + 4 * x * l) = 2 * T - (x - 1) := by linarith
  have hh := Real.sq_sqrt (show 0 ≤ (x - 1) ^ 2 + 4 * x * l by positivity)
  rw [he] at hh
  linarith

private theorem div_add_T_le {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hC : 0 < C 1 l x) :
    6 / (if l = 0 then exp x else (1 + l) ^ (x / l)) + A 1 l x / C 1 l x ≤
      6 - 4 * x + x ^ 2 + x * l := by
  have hA : A 1 l x = (6 - 4 * x + x ^ 2 + x * l) * C 1 l x - 18 * (2 + l) ^ 3 := by
    unfold A C
    rw [mul_one]
    ring
  calc
    _ ≤ 6 / (C 1 l x / (3 * (2 + l) ^ 3)) + A 1 l x / C 1 l x :=
      add_le_add_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (F_lower hl hlx)) _
    _ = _ := by
      rw [hA]
      field_simp
      ring

private theorem C_bound {x l : ℝ} (hx : x ≤ 2) (hl : 0 ≤ l)
    (hl₁ : l ≤ 1) (hlx : l ≤ x) : 0 < C 1 l x ∧ C 1 l x ≤ 600 := by
  have hw := sub_nonneg.mpr hlx
  have hw' : x - l ≤ 2 := by linarith
  unfold C Y
  constructor
  · positivity
  calc
    _ ≤ 1 * (1 + (1 : ℝ)) * (3 * (2 * 1 + 1) ^ 3 + 6 * 2 * (2 * 1 + 1) ^ 2 +
        6 * 2 ^ 2 * (2 * 1 + 1) + 4 * 2 ^ 3 + 2 * 2 * 1 ^ 2) := by gcongr
    _ ≤ _ := by norm_num

/-- A uniform quantitative form of the cubic comparison valid down to zero. -/
theorem coercive {x l a t P : ℝ} (hx : 0 ≤ x) (hx₂ : x ≤ 2)
    (hl : 0 ≤ l) (hl₁ : l ≤ 1) (hlx : l ≤ x)
    (ha : 0 ≤ a) (hb : a ≤ 1) (ht : t ^ 2 ≤ x * l * (a * (1 - a)))
    (hP : (if l = 0 then exp x else (1 + l) ^ (x / l)) ≤ P) :
    (x - l) + l * (1 - l) ^ 2 ≤ 10000000 * slack x (x * l) a t P := by
  have hp : 0 < (if l = 0 then exp x else (1 + l) ^ (x / l)) := by split <;> positivity
  have h6 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) hp hP
  have hu := slope_cauchy (x := x) ha hb (mul_nonneg hx hl) ht
  rcases hx.eq_or_lt with h | hx'
  · have he : l = 0 := by linarith
    subst x l
    norm_num [slack] at hu h6 ⊢
    linarith
  obtain ⟨hA, hB⟩ := cert_positive hx' hx₂ hl hl₁ hlx
  simp only [remainder, one_pow, mul_one] at hB
  obtain ⟨hC, hC'⟩ := C_bound hx₂ hl hl₁ hlx
  let T := A 1 l x / C 1 l x
  let R := (x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2
  have hpoly : T * (T - x + 1) - x * l = B 1 l x / C 1 l x ^ 2 := by
    unfold T B
    field_simp
    ring
  have hn : 0 ≤ (x - l) + l * (1 - l) ^ 2 :=
    add_nonneg (sub_nonneg.mpr hlx) (mul_nonneg hl (sq_nonneg _))
  have hT : 0 < T := div_pos hA hC
  have hR : R ≤ T := (root_bound hx' hl hT
    (by rw [hpoly]; exact div_nonneg (hn.trans hB) (sq_nonneg _))).1
  have hs : R * (R - x + 1) = x * l := by
    unfold R
    linarith only [Real.sq_sqrt (show 0 ≤ (x - 1) ^ 2 + 4 * x * l by positivity)]
  have hsum : 6 / (if l = 0 then exp x else (1 + l) ^ (x / l)) + T ≤
      6 - 4 * x + x ^ 2 + x * l := div_add_T_le hl hlx hC
  have hT' : T ≤ 12 := by
    nlinarith only [hsum, div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hp.le,
      mul_le_mul_of_nonneg_left hx₂ hx, mul_le_mul_of_nonneg_left hl₁ hx, hx]
  have htop : C 1 l x ^ 2 * (T + R - x + 1) ≤ 10000000 := by
    calc
      _ ≤ 600 ^ 2 * (25 : ℝ) := by
        apply mul_le_mul_of_nonneg_left (show T + R - x + 1 ≤ 25 by linarith) (sq_nonneg _)
          |>.trans
        gcongr
      _ ≤ _ := by norm_num
  have hlow : B 1 l x = (T - R) * (C 1 l x ^ 2 * (T + R - x + 1)) := by
    have he := (eq_div_iff (pow_ne_zero 2 hC.ne')).mp hpoly
    linear_combination -he + C 1 l x ^ 2 * hs
  apply hB.trans
  rw [hlow, mul_comm]
  apply (mul_le_mul_of_nonneg_right htop (sub_nonneg.mpr hR)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold R slack
  rw [mul_assoc 4 x l]
  linarith only [hu, h6, hsum]

end Fibers.Slack
