-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackMeans

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- Ordinary increments and slope coefficients in the fixed coordinate frame. -/
def deltaAt (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (x : ℝ) (i : Fin d) :=
  f i x ^ 2 / (box L V f).avg x (fun t => f i t ^ 2) - 1

def alphaAt (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (x : ℝ) (i : Fin d) :=
  (box L V f).z x * rate f x i

namespace Box

variable (P : Stability.HalfProfile L V f) (j : Fin d)
include P j

theorem avg_affine (hx : x ∈ Ico 0 L) {a b : ℝ} {g : ℝ → ℝ}
    (hi : IntegrableOn (fun y => (box L V f).h y * g y) (Ico 0 L))
    (hl : ∀ y ∈ Ico x L, a * y + b ≤ g y) :
    a * (box L V f).avg x id + b ≤ (box L V f).avg x g := by
  let p := box L V f
  have reg := regular P j
  have ht := tail_subset hx
  have hi1 : IntegrableOn (fun y => a * (p.h y * id y)) (Ico x L) :=
    ((integrableOn_h_mul_id reg (scale_antitone reg (conditions P j))).mono_set ht).const_mul _
  have hi2 : IntegrableOn (fun y => b * p.h y) (Ico x L) :=
    ((integrableOn_h reg).mono_set ht).const_mul _
  have he := integral_mono_ae (hi1.add hi2) (hi.mono_set ht) (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    change a * (p.h y * y) + b * p.h y ≤ p.h y * g y
    have hh : 0 ≤ p.h y := (density_pos P (ht hy)).le
    linarith only [mul_le_mul_of_nonneg_left (hl y hy) hh])
  simp only [Pi.add_apply] at he
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at he
  have hm : 0 < p.mass x := mass_pos reg hx
  change a * p.avg x id + b ≤ p.avg x g
  rw [Profile.avg, Profile.avg, le_div_iff₀ hm, add_mul, mul_assoc, div_mul_cancel₀ _ hm.ne']
  exact he

theorem tangent_V (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x)
    (hd : (box L V f).z x / 2 ≤ (box L V f).avg x id - x) :
    (box L V f).z x * deriv V x ≤ 2 * ((box L V f).avg x V - V x) := by
  have he := avg_affine P j hx (g := V) (a := deriv V x) (b := V x - deriv V x * x)
    (integrableOn_h_mul_V (regular P j)) (fun y hy => by
      linarith only [tangentV P hx hg (tail_subset hx hy) hy.1])
  linarith only [he, mul_le_mul_of_nonneg_left hd (derivV_nonneg P hx hg h0)]

omit j in
theorem avg_sq_pos (hx : x ∈ Ico 0 L) (i : Fin d) :
    0 < (box L V f).avg x (fun y => f i y ^ 2) :=
  avg_pos (regular P i) hx (fun y hy => pow_pos (P.pos i y hy) _) (int_sq P i)

omit j in
theorem tangent_width (hx : x ∈ Ico 0 L) (hg : Good V f x) (h0 : 0 < x)
    (hd : (box L V f).z x / 2 ≤ (box L V f).avg x id - x) (i : Fin d) :
    alphaAt L V f x i ≤ 2 * deltaAt L V f x i := by
  let p := box L V f
  let a := f i x ^ 2 * rate f x i
  have hi : IntegrableOn (fun t => p.h t * -(f i t ^ 2)) (Ico 0 L) := by
    simp only [mul_neg]
    exact (int_sq P i).neg
  have he := avg_affine P i hx (g := fun t => -(f i t ^ 2)) (a := a)
    (b := -(f i x ^ 2) - a * x) hi (fun y hy => by
      have hy' := tail_subset hx hy
      have h1 := mul_le_mul_of_nonneg_left (tangent P hx hg hy' hy.1 i) (P.pos i x hx).le
      have h2 := mul_le_mul_of_nonneg_right (P.anti i hx hy' hy.1) (P.pos i y hy').le
      unfold a
      linarith only [h1,h2])
  have hneg : (box L V f).avg x (fun t => -(f i t ^ 2)) =
      -(box L V f).avg x (fun t => f i t ^ 2) := by
    simp only [Profile.avg, mul_neg, integral_neg, neg_div]
  rw [hneg] at he
  have hn := rate_nonneg P hx hg h0 i
  have hz := z_pos (regular P i) hx
  have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg (f i x)) hn)
  have h2 := mul_le_mul_of_nonneg_right (avg_le P hx i) (mul_nonneg hz.le hn)
  have h3 := avg_sq_pos P hx i
  unfold a at he
  rw [alphaAt, deltaAt]
  apply le_of_mul_le_mul_right _ h3
  rw [mul_assoc (2:ℝ), sub_mul, div_mul_cancel₀ _ h3.ne']
  linarith only [h1,h2,he]

end Box

end Fibers.Slack
