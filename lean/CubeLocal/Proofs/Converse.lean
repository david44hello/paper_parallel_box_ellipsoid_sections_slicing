-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

/-- Pass an estimate for each sufficiently close frame to the infimum, without
assuming an optimal frame exists. -/
theorem limit_at_cube (f : Density n) (F : ℝ → ℝ) (r y : ℝ)
    (hr : distCube f < r) (hc : ContinuousAt F (distCube f))
    (h : ∀ A : Frame n, tv f (unif (A '' cube n)) < r → y ≤ F (tv f (unif (A '' cube n)))) :
    y ≤ F (distCube f) := by
  by_contra! hy
  have hp : ∀ᶠ u in 𝓝 (distCube f), F u < y ∧ u < r :=
    (hc.eventually (gt_mem_nhds hy)).and (gt_mem_nhds hr)
  obtain ⟨ε, he, he'⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨A, hA⟩ := (distCube_lt_iff f (distCube f + ε)).mp (lt_add_of_pos_right _ he)
  have hin : dist (tv f (unif (A '' cube n))) (distCube f) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (distCube_le f A))]
    linarith
  obtain ⟨h₁, h₂⟩ := he' hin
  exact (h A h₂).not_gt h₁

theorem log_loss_half {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  refine h.trans ?_
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem upperFn_linear (hn : 2 ≤ n) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1 / (6 * n : ℝ)) :
    upperFn n d ≤ 12 * n * d := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hh : 3 * (n : ℝ) * d ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * n)).mp hu
    nlinarith
  have hlog := log_loss_half (by positivity) hh
  unfold upperFn
  nlinarith [mul_le_mul_of_nonneg_right hn' hd]

theorem upper_of_frame_estimate
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → ∀ A : Frame n,
      tv f (unif (A '' cube n)) < 1 / (3 * (n : ℝ)) →
      gap f ≤ upperFn n (tv f (unif (A '' cube n)))) : UpperBound := by
  intro n hn f hf hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : 0 < 1 - 3 * (n : ℝ) * distCube f := by
    have := (lt_div_iff₀ (by positivity : 0 < 3 * (n : ℝ))).mp hd
    nlinarith
  have hc : ContinuousAt (upperFn n) (distCube f) := by
    unfold upperFn
    exact (by fun_prop : ContinuousAt (fun x : ℝ => (4 * (n : ℝ) + 4) * x) (distCube f)).sub
      (ContinuousAt.log (by fun_prop) hx.ne')
  have ht := limit_at_cube f _ _ _ hd hc (h n hn f hf)
  exact ⟨ht, fun hu => ht.trans (upperFn_linear hn (distCube_nonneg f) hu)⟩

/-- Entropy and determinant estimates for the same isotropic reference cube. -/
theorem upper_of_entropy_det {h V D d : ℝ} (hV : 2 * Real.log V = n * Real.log 12)
    (he : h - Real.log V ≤ 2 * (n + 1 : ℝ) * d)
    (hd : 1 - 3 * n * d ≤ D) (hp : 0 < 1 - 3 * n * d) :
    2 * h - n * Real.log 12 - Real.log D ≤ upperFn n d := by
  unfold upperFn
  linarith [Real.log_le_log hp hd]

end CubeLocal
