-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Defs.Tail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

theorem EvenLaw.maximum {f : Density n} (hf : EvenLaw f) (x : Space n) : f x ≤ f 0 := by
  have h := hf.concave x (-x) (1 / 2) (by norm_num) (by norm_num)
  rcases (hf.nonneg x).eq_or_lt with he | hp
  · rw [← he]
    exact hf.nonneg 0
  rw [hf.even, ← Real.rpow_add hp, sub_add_cancel, Real.rpow_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_neg, add_neg_cancel] at h
  exact h

private theorem log_rel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log b - a * Real.log a = a * Real.log (b / a) := by
  rw [Real.log_div hb.ne' ha.ne', mul_sub]

private theorem rel_le_l1 {f : Density n} (hf : EvenLaw f) (x : Space n)
    {b : ℝ} (hb : 0 < b) (g : ℝ) (hg : g = 0 ∨ g = b) :
    f x * Real.log b - f x * Real.log (f x) ≤
    ((n : ℝ) + 1) * |f x - g| + tailExcess f (b / Real.exp 1) x := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases (hf.nonneg x).eq_or_lt with h | h
  · unfold tailExcess
    rw [← h]
    simp only [zero_mul, sub_zero, ite_self, add_zero]
    positivity
  rw [log_rel h hb]
  have hexp := Real.exp_pos 1
  have hu : 0 < b / Real.exp 1 := div_pos hb hexp
  have hlog : Real.log (b / Real.exp 1 / f x) = Real.log (b / f x) - 1 := by
    rw [Real.log_div hu.ne' h.ne', Real.log_div hb.ne' hexp.ne',
      Real.log_div hb.ne' h.ne', Real.log_exp]
    ring
  unfold tailExcess
  split_ifs with ht
  · rw [hlog]
    have hh : f x ≤ |f x - g| := by
      rcases hg with rfl | rfl
      · simpa using le_abs_self (f x)
      · have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hm := (lt_div_iff₀ hexp).mp ht
        nlinarith [neg_le_abs (f x - g)]
    linarith [mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ n + 1 by positivity)]
  · rw [add_zero]
    have hm : 1 ≤ (n : ℝ) + 1 := by linarith
    refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) hm)
    rcases hg with hzero | hbg
    · rw [hzero, sub_zero, abs_of_pos h]
      have hdiv : b / f x ≤ Real.exp 1 :=
        (div_le_iff₀ h).mpr (by nlinarith [(div_le_iff₀ hexp).mp (le_of_not_gt ht)])
      have := Real.log_le_log (div_pos hb h) hdiv
      rw [Real.log_exp] at this
      exact mul_le_of_le_one_right h.le this
    · rw [hbg]
      have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) h.le
      rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h₁
      linarith [neg_le_abs (f x - b)]

theorem tailExcess_integrable {f : Density n} (hf : EvenLaw f)
    (hi : Integrable (fun x => f x * Real.log (f x))) {u : ℝ} (hu : 0 < u) :
    Integrable (tailExcess f u) := by
  have hm : MeasurableSet {x | f x < u} := (hf.usc.isOpen_preimage u).measurableSet
  have h₀ := (((hf.integrable.mul_const (Real.log u)).sub hi).sub
    (hf.integrable.mul_const (n : ℝ))).indicator hm
  refine h₀.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Set.indicator, mem_ofPred_eq, tailExcess, Pi.sub_apply]
  split_ifs
  · rcases (hf.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [log_rel hx hu, mul_sub]
  · rfl

theorem entropy_of_tail {f : Density n} (hf : EvenLaw f)
    (hi : Integrable (fun x => f x * Real.log (f x))) {K : Set (Space n)}
    (hg : EvenLaw (unif K)) (hV : 0 < vol K)
    (ht : (∫ x, tailExcess f ((vol K)⁻¹ / Real.exp 1) x) ≤ 0) :
    entropy f - Real.log (vol K) ≤ 2 * ((n : ℝ) + 1) * tv f (unif K) := by
  have hb := inv_pos.mpr hV
  have htail := tailExcess_integrable hf hi (div_pos hb (Real.exp_pos 1))
  have hl := hf.integrable.mul_const (Real.log (vol K)⁻¹)
  have hr := (hf.integrable.sub hg.integrable).abs
  have hle := integral_mono (hl.sub hi) ((hr.const_mul ((n : ℝ) + 1)).add htail)
    (fun x => rel_le_l1 hf x hb (unif K x) (by
      by_cases hx : x ∈ K <;> simp [unif, hx]))
  simp only [Pi.sub_apply, Pi.add_apply] at hle hr
  rw [integral_sub hl hi, integral_add (hr.const_mul _) htail, integral_const_mul,
      integral_mul_const, hf.mass, Real.log_inv] at hle
  unfold tv entropy
  linarith

end CubeLocal
