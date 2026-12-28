-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Entropy
public import CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- The density maximum lies strictly above the cutoff used for the excess tail. -/
theorem cut_below_peak {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {K : Set (Space n)} (hK : Body K) (hd : tv f (unif K) < 1 / (3 * (n : ℝ))) :
    (vol K)⁻¹ / Real.exp 1 < f 0 := by
  by_contra! h
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv := inv_pos.mpr hK.vol_pos
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hc : (vol K)⁻¹ / Real.exp 1 ≤ (vol K)⁻¹ / 2 :=
    div_le_div_of_nonneg_left hv.le (by norm_num) he
  have hg := hK.evenLaw
  have hi := (hf.integrable.sub hg.integrable).abs
  have hle : ∀ x, unif K x / 2 ≤ |f x - unif K x| := by
    intro x
    by_cases hx : x ∈ K
    · rw [show unif K x = (vol K)⁻¹ by simp [unif, hx]]
      linarith [hf.maximum x, neg_le_abs (f x - (vol K)⁻¹)]
    · simp [unif, hx]
  have hbound := integral_mono (hg.integrable.div_const 2) hi hle
  simp only [Pi.sub_apply, integral_div, hg.mass] at hbound
  have hn0 : 0 < (n : ℝ) := by linarith
  have he' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 6) (show (6:ℝ) ≤ 3 * n by linarith)
  unfold tv at hd
  linarith

end CubeLocal
