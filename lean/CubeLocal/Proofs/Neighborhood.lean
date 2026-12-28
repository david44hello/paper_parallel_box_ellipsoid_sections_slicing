-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.FrameChange
public import CubeLocal.Proofs.Frame
public import CubeLocal.Proofs.Near
public import CubeLocal.Proofs.WeakTV

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {f : Density n}

theorem to_reference_tv (f : Density n) (A B : Frame n) :
    tv (reframe (A.symm.trans B) f) (unif (B '' cube n)) = tv f (unif (A '' cube n)) := by
  have h := reframe_tv (A.symm.trans B) f (unif (A '' cube n))
  have he : (A.symm.trans B) '' (A '' cube n) = B '' cube n := by
    rw [image_image]
    simp
  rw [reframe_unif _ _ (frame_cube A), he] at h
  exact h

theorem to_cube_tv (f : Density n) (A : Frame n) :
    tv (reframe A.symm f) (unif (cube n)) = tv f (unif (A '' cube n)) := by
  have h := reframe_tv A.symm f (unif (A '' cube n))
  rw [reframe_unif _ _ (frame_cube A), Set.image_image] at h
  simpa [Function.comp_def] using h

theorem reframe_level (A : Frame n) (f : Density n) (t : ℝ) :
    level (reframe A f) t = A '' level f t := by
  have hd : 0 < |A.det.val|⁻¹ := inv_pos.mpr (abs_pos.mpr A.det.ne_zero)
  ext x
  rw [LinearEquiv.image_eq_preimage_symm]
  change Real.exp (-t) * (|A.det.val|⁻¹ * f (A.symm 0)) ≤ |A.det.val|⁻¹ * f (A.symm x) ↔
    Real.exp (-t) * f 0 ≤ f (A.symm x)
  rw [map_zero, mul_left_comm, mul_le_mul_iff_right₀ hd]

theorem twoLevels_back (A : Frame n) (h : twoLevels (reframe A f)) : twoLevels f := by
  obtain ⟨B, hi, hm, ho⟩ := h
  have he (t : ℝ) : B '' level (reframe A f) t = (A.trans B) '' level f t := by
    rw [reframe_level, image_image]
    rfl
  rw [he] at hi ho
  rw [he, he] at hm
  exact ⟨A.trans B, hi, hm, ho⟩

theorem levels_of_tv (hn : 2 ≤ n) (hf : EvenLaw f) (hd : distCube f < threshold n) :
    twoLevels f := by
  obtain ⟨A, hA⟩ := (distCube_lt_iff _ _).mp hd
  rw [← to_cube_tv] at hA
  exact twoLevels_back A.symm (levels_of_tv_cube hn (reframe_law A.symm hf) hA)

theorem threshold_pos (hn : 2 ≤ n) : 0 < threshold n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold threshold smallLevel eta radius
  positivity

theorem threshold_small (hn : 2 ≤ n) : threshold n < 1 / (64 * (n : ℝ)^2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h₀ : 0 < eta n / 8 := by unfold eta radius; positivity
  have h₁ : eta n / 8 ≤ 1 := by
    unfold eta radius
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  unfold threshold
  have ha := pow_le_pow_of_le_one h₀.le h₁ (show 1 ≤ n by omega)
  rw [pow_one] at ha
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha
    (by unfold smallLevel; positivity : 0 ≤ smallLevel n / 16)) ?_
  unfold smallLevel eta radius
  field_simp
  norm_num

theorem near_of_bounds {c : ℝ} (hl : DensityBound c) (hu : UpperBound)
    (hn : 2 ≤ n) (hf : EvenLaw f) (hd : distCube f < threshold n) :
    nearConclusion c f := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  have hm := levels_of_tv hn hf hd
  have hs := hd.trans (threshold_small hn)
  have h₆ : distCube f < 1 / (6 * (n : ℝ)) :=
    hs.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have h₃ : distCube f < 1 / (3 * (n : ℝ)) :=
    h₆.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact ⟨hm, (hl n hn f hf hm).1, (hu n hn f hf h₃).2 h₆.le⟩

theorem neighborhood_of_bounds {c : ℝ} (hl : DensityBound c) (hu : UpperBound) :
    Neighborhood c := by
  intro n hn
  refine ⟨fun _ => near_of_bounds hl hu hn, fun A => ?_⟩
  obtain ⟨tests, ε, he, hh⟩ := weak_tv_cube hn A _ (threshold_pos hn)
  exact ⟨tests, ε, he, fun f hf ht => near_of_bounds hl hu hn hf (hh f hf ht)⟩

end CubeLocal
