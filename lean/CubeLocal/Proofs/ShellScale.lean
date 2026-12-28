-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Tail
public import CubeLocal.Proofs.Volume

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open scoped Pointwise
variable {n : ℕ}

def cut (f : Density n) (u t : ℝ) : Set (Space n) :=
  {x | u * Real.exp (-t) ≤ f x}

theorem cut_measurable {f : Density n} (hf : EvenLaw f) (u t : ℝ) :
    MeasurableSet (cut f u t) :=
  measurableSet_le measurable_const hf.usc.measurable

theorem cut_finite {f : Density n} (hf : EvenLaw f) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    volume (cut f u t) ≠ ∞ := by
  refine (lt_of_le_of_lt (measure_mono ?_)
    (hf.integrable.measure_norm_ge_lt_top (mul_pos hu (Real.exp_pos (-t))))).ne
  intro x hx
  change u * Real.exp (-t) ≤ f x at hx
  exact le_trans hx (le_abs_self (f x))

theorem cut_mono (f : Density n) {u : ℝ} (hu : 0 < u) :
    Monotone (cut f u) := by
  intro s t h x hx
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) hu.le) hx

theorem shell_volume {f : Density n} (hf : EvenLaw f) {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    vol (shell f u t) = vol (cut f u t) - vol (cut f u 0) := by
  have hd : shell f u t = cut f u t \ cut f u 0 := by
    ext x
    simp [shell, cut]
  rw [hd]
  exact measureReal_sdiff (cut_mono f hu ht) (cut_measurable hf u 0) (cut_finite hf hu t)

private theorem cut_mixture {f : Density n} (hf : EvenLaw f) {u : ℝ} (hu : 0 < u)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    (1 - r) • cut f u 0 + r • cut f u t ⊆ cut f u (r * t) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  have hx' : u ≤ f x := by simpa [cut] using hx
  have hy' : u * Real.exp (-t) ≤ f y := hy
  refine le_trans ?_ (hf.concave x y r hr hr')
  calc
    u * Real.exp (-(r * t)) = u ^ (1 - r) * (u * Real.exp (-t)) ^ r := by
      rw [Real.mul_rpow hu.le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add hu,
        sub_add_cancel, Real.rpow_one, ← Real.exp_mul]
      ring_nf
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hu.le hx' (sub_nonneg.mpr hr'.le))
        (Real.rpow_le_rpow (by positivity) hy' hr.le) (by positivity)
        (Real.rpow_nonneg (hf.nonneg _) _)

private theorem cut_root {f : Density n} (hn : 0 < n) (hf : EvenLaw f) {u : ℝ}
    (hu : 0 < u) (h0 : u < f 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) {t : ℝ} (ht : 0 < t) :
    (1 - r) * volRoot (cut f u 0) + r * volRoot (cut f u t) ≤
      volRoot (cut f u (r * t)) := by
  have hm : (0 : Space n) ∈ cut f u 0 := by simpa [cut] using h0.le
  have hs : ∀ (a b : ℝ), 0 < a → volume (a • cut f u b) ≠ ∞ := by
    intro a b ha
    rw [Measure.addHaar_smul_of_nonneg volume ha.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cut_finite hf hu b)
  rw [← volRoot_smul hn (sub_nonneg.mpr hr'.le), ← volRoot_smul hn hr.le]
  exact brunn_subset hn ((cut_measurable hf _ _).const_smul₀ _)
    ((cut_measurable hf _ _).const_smul₀ _) (cut_measurable hf _ _)
    ⟨_, 0, hm, rfl⟩ ⟨_, 0, cut_mono f hu ht.le hm, rfl⟩
    (hs _ _ (sub_pos.mpr hr')) (hs _ _ hr) (cut_finite hf hu _) (cut_mixture hf hu hr hr' t)

/-- Moving the base of a fixed positive increment to the right increases its power gain. -/
theorem pow_shift {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (k : ℕ) :
    b ^ k - a ^ k ≤ (b + d) ^ k - (a + d) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := ha.trans hab
    have h1 := mul_le_mul_of_nonneg_left ih hb
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha
      (show a ≤ a + d by linarith) k) (sub_nonneg.mpr hab)
    have h3 := mul_nonneg hd (sub_nonneg.mpr (pow_le_pow_left₀ (add_nonneg ha hd)
      (add_le_add_left hab d) k))
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    linarith

theorem shell_scale {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {u : ℝ} (hu : 0 < u) (hu0 : u < f 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    vol (shell f u t) * s ^ n ≤ vol (shell f u s) * t ^ n := by
  rcases hst.eq_or_lt with rfl | h
  · exact le_rfl
  have ht := hs.trans h
  have hn' : 0 < n := by omega
  let r := s / t
  have hr : 0 < r := div_pos hs ht
  have hr' : r < 1 := (div_lt_one ht).mpr h
  have he := cut_root hn' hf hu hu0 hr hr' ht
  rw [show r * t = s from div_mul_cancel₀ _ ht.ne'] at he
  have ha := volRoot_nonneg (cut f u 0)
  have hb := volRoot_mono (cut_mono f hu ht.le) (cut_finite hf hu t)
  have hh := pow_shift (mul_nonneg hr.le ha) (mul_le_mul_of_nonneg_left hb hr.le)
    (mul_nonneg (sub_nonneg.mpr hr'.le) ha) n
  rw [add_comm (r * volRoot (cut f u t)),
    show r * volRoot (cut f u 0) + (1 - r) * volRoot (cut f u 0) =
      volRoot (cut f u 0) by ring, mul_pow, mul_pow] at hh
  have hh' := hh.trans (sub_le_sub (pow_le_pow_left₀
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) ha) (mul_nonneg hr.le (ha.trans hb))) he n)
    le_rfl)
  rw [volRoot_pow hn', volRoot_pow hn', volRoot_pow hn', ← mul_sub] at hh'
  rw [shell_volume hf hu ht.le, shell_volume hf hu hs.le, ← div_le_iff₀ (pow_pos ht n)]
  simpa only [r, div_pow, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hh'

end CubeLocal
