-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityFlow

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! Two integration by parts estimates for tail-weighted primitives. -/

variable {L : ℝ} {h f a da p b db : ℝ → ℝ}

/-- The L² norm of a primitive starting at zero is bounded by the total
variation of its derivative weighted by any decreasing majorant of √p. -/
theorem weighted_energy (hL : 0 ≤ L) (hh : IntervalIntegrable h volume 0 L)
    (hp : Flow L p (fun x => -h x)) (hpL : p L = 0)
    (hpn : ∀ x ∈ Ioo 0 L, 0 ≤ p x) (hpf : ∀ x ∈ Ioo 0 L, p x ≤ f x ^ 2)
    (hfm : AntitoneOn f (Icc 0 L)) (hfn : ∀ x ∈ Ioo 0 L, 0 ≤ f x)
    (ha : Flow L a da) (ha0 : a 0 = 0)
    (hb : Flow L b db) (hb0 : b 0 = 0)
    (hd : ∀ x ∈ Ioo 0 L, db x = f x * |da x|) :
    prim (fun x => a x ^ 2 * h x) L ≤ b L ^ 2 := by
  have bound : ∀ x ∈ Ioo 0 L, |a x| * f x ≤ b x := by
    intro x hx
    have hlo := (ha.scale (f x)).le hb le_rfl hx.1.le hx.2.le (fun t ht => by
      have ht' : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans hx.2⟩
      rw [hd t ht']
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hfn x hx)).trans
        (mul_le_mul_of_nonneg_right
          (hfm (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hx) ht.2.le) (abs_nonneg _)))
    have hhi := (ha.scale (-f x)).le hb le_rfl hx.1.le hx.2.le (fun t ht => by
      have ht' : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans hx.2⟩
      rw [hd t ht', neg_mul, ← mul_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (hfn x hx)).trans
        (mul_le_mul_of_nonneg_right
          (hfm (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hx) ht.2.le) (abs_nonneg _)))
    rw [ha0, hb0] at hlo hhi
    rcases le_total 0 (a x) with ht | ht
    · rw [abs_of_nonneg ht]
      linarith
    rw [abs_of_nonpos ht]
    linarith
  have hs := Flow.integral (hh.continuousOn_mul ha.sq.ac.continuousOn)
  have e := (hs.add (ha.sq.mul hp)).le hb.sq le_rfl hL le_rfl (fun x hx => by
    rw [hd x hx]
    have hi : a x * da x * p x ≤ b x * (f x * |da x|) := calc
      _ ≤ |a x * da x| * p x := mul_le_mul_of_nonneg_right (le_abs_self _) (hpn x hx)
      _ ≤ |a x * da x| * f x ^ 2 := mul_le_mul_of_nonneg_left (hpf x hx) (abs_nonneg _)
      _ = |a x| * f x * (f x * |da x|) := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound x hx) (mul_nonneg (hfn x hx) (abs_nonneg _))
    linarith only [hi])
  simpa [ha0, hb0, hpL] using e

/-- If the hazard is at least one, integrating a nonnegative error from zero
has L² operator norm at most two. Here the error is at most one. -/
theorem hazard_energy (hL : 0 ≤ L) (hh : IntervalIntegrable h volume 0 L)
    (hp : Flow L p (fun x => -h x)) (hpL : p L = 0)
    (hpn : ∀ x ∈ Ioo 0 L, 0 ≤ p x) (hph : ∀ x ∈ Ioo 0 L, p x ≤ h x)
    (ha : Flow L a da) (ha0 : a 0 = 0) (hd : ∀ x ∈ Ioo 0 L, da x ∈ Icc (0 : ℝ) 1)
    (hi : IntervalIntegrable (fun x => da x * h x) volume 0 L) :
    prim (fun x => a x ^ 2 * h x) L ≤ 4 * prim (fun x => da x * h x) L := by
  have hs := Flow.integral (hh.continuousOn_mul ha.sq.ac.continuousOn)
  have e := (hs.add ((ha.sq.mul hp).scale 2)).le ((Flow.integral hi).scale 4)
    le_rfl hL le_rfl (fun x hx => by
      have hn := (hpn x hx).trans (hph x hx)
      have ha' := ha.mono le_rfl hx.1.le hx.2.le fun t ht => (hd t ⟨ht.1, ht.2.trans hx.2⟩).1
      rw [ha0] at ha'
      have hd' := hd x hx
      have h1 := mul_le_mul_of_nonneg_left (hph x hx) (mul_nonneg ha' hd'.1)
      have h2 := mul_nonneg (sq_nonneg (a x - 2 * da x)) hn
      have h3 := mul_nonneg (mul_nonneg hd'.1 (sub_nonneg.mpr hd'.2)) hn
      linarith only [h1, h2, h3])
  simpa [ha0, hpL] using e

end Fibers.Stability
