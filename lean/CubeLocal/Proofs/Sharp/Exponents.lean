-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

/-- Relative volume removed from the cube. -/
def loss (n : ℕ) (ε : ℝ) := ε ^ n / (n.factorial : ℝ)

theorem loss_pos (n : ℕ) (he : 0 < ε) : 0 < loss n ε := by
  unfold loss
  positivity

theorem loss_le_pow (n : ℕ) (he : 0 < ε) : loss n ε ≤ ε ^ n :=
  div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)

theorem loss_le (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1) : loss n ε ≤ ε :=
  (loss_le_pow n he).trans (pow_le_of_le_one he.le hu (by omega))

theorem loss_le_div (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1) :
    loss n ε ≤ ε / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    loss n ε ≤ ε / (n.factorial : ℝ) := div_le_div_of_nonneg_right
      (pow_le_of_le_one he.le hu (by omega)) (by positivity)
    _ ≤ ε / n := div_le_div_of_nonneg_left he.le hn' (by exact_mod_cast Nat.self_le_factorial n)

/-- Quantitative estimates before applying the converse inequality. -/
structure Estimates (n : ℕ) (ε : ℝ) : Prop where
  body : Body (cornerCut n ε)
  bmLower : ε / (3 * n) ≤ bm (cornerCut n ε) - 1
  bmUpper : bm (cornerCut n ε) - 1 ≤ ε
  tvUpper : distCube (unif (cornerCut n ε)) ≤ loss n ε
  expansion : |gap (unif (cornerCut n ε)) - (2 * n - 2) * loss n ε| ≤
    24 * n * ε * loss n ε

theorem Estimates.gapBounds (h : Estimates n ε) (hn : 2 ≤ n)
    (he : 0 < ε) (hu : ε < 1 / 64) :
    n / 2 * loss n ε ≤ gap (unif (cornerCut n ε)) ∧
    gap (unif (cornerCut n ε)) ≤ 3 * n * loss n ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := loss_pos n he
  have herr : 24 * n * ε * loss n ε ≤ (n : ℝ) / 2 * loss n ε := by
    apply mul_le_mul_of_nonneg_right _ ha.le
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.mp (h.expansion.trans herr)
  constructor <;> nlinarith

theorem Estimates.comparison (h : Estimates n ε) (hU : UpperBound) (hn : 2 ≤ n)
    (he : 0 < ε) (hu : ε < 1 / 64) :
    loss n ε / 24 ≤ distCube (unif (cornerCut n ε)) ∧
    n / 2 * distCube (unif (cornerCut n ε)) ≤ gap (unif (cornerCut n ε)) ∧
    gap (unif (cornerCut n ε)) ≤ 12 * n * distCube (unif (cornerCut n ε)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : distCube (unif (cornerCut n ε)) < 1 / (6 * n : ℝ) := by
    apply (h.tvUpper.trans (loss_le_div hn he (by linarith))).trans_lt
    rw [div_lt_div_iff₀ hn' (by positivity)]
    nlinarith
  have hg := (hU n hn _ h.body.evenLaw
    (hd.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)))).2 hd.le
  have hl := (h.gapBounds hn he hu).1
  refine ⟨?_, (mul_le_mul_of_nonneg_left h.tvUpper (by positivity)).trans hl, hg⟩
  apply le_of_mul_le_mul_left _ hn'
  linarith

private theorem powerWindow {p q c : ℝ} (hp : p < q) (hc : 0 < c) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → C * x ^ q < c * x ^ p := by
  have h : Tendsto (fun x : ℝ => C * x ^ (q - p)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero
      (sub_pos.mpr hp) |>.const_mul C
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h.eventually (gt_mem_nhds hc))
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  have hh : C * x ^ (q - p) < c := hball (show x ∈ Metric.ball (0 : ℝ) δ by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx] using hxd)
  have hh' := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hx p)
  rwa [mul_assoc, ← Real.rpow_add hx, sub_add_cancel] at hh'

private theorem threshold_pos (hn : 2 ≤ n) : 0 < threshold n := by
  have : 0 < n := by omega
  unfold threshold smallLevel eta radius
  positivity

/-- The real powers may have either sign. In the BM comparison we first bound the
gap by a natural power of the actual distance, then change the exponent. -/
theorem bm_examples_of_estimates
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Estimates n ε)
    (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : p < n) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ K : Set (Space n), Body K ∧ 1 < bm K ∧ bm K - 1 < min r (radius n) ∧
      gap (unif K) < c * ((bm K - 1) / 8) ^ p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨δ, hδ, hw⟩ := powerWindow hp hc (3 * n * (24 * n : ℝ) ^ n)
  have hr' : 0 < min r (radius n) := by unfold radius; positivity
  obtain ⟨e, he, hb⟩ := exists_between (show 0 < min (1 / 64) (min (min r (radius n)) δ)
    from lt_min (by norm_num) (lt_min hr' hδ))
  simp only [lt_min_iff] at hb
  have h := H n hn e he hb.1
  let t := (bm (cornerCut n e) - 1) / 8
  have ht : 0 < t := div_pos ((div_pos he (by positivity)).trans_le h.bmLower) (by norm_num)
  have ht' : t < δ := by unfold t; linarith [h.bmUpper, hb.2.2]
  have he' : e ≤ 24 * n * t := by
    unfold t
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 3 * n)).mp h.bmLower]
  refine ⟨_, h.body, by unfold t at ht; linarith, h.bmUpper.trans_lt (lt_min_iff.mpr hb.2.1), ?_⟩
  refine lt_of_le_of_lt (h.gapBounds hn he hb.1).2 ?_
  apply lt_of_le_of_lt _ (hw t ht ht')
  rw [Real.rpow_natCast, mul_assoc (3 * (n : ℝ)) ((24 * n : ℝ) ^ n), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((loss_le_pow n he).trans (pow_le_pow_left₀ he.le he' _)) (by positivity)

theorem optimal_of_estimates (hU : UpperBound)
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Estimates n ε) :
    OptimalExponents := by
  refine ⟨bm_examples_of_estimates H, ?_, 1 / 2, by norm_num, ?_⟩
  · intro n hn p q hp hq c C hc hC r hr
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨δ, hδ, hw⟩ := powerWindow hp hc (12 * n)
    obtain ⟨γ, hγ, hw'⟩ := powerWindow hq (show 0 < (n : ℝ) / 2 by positivity) C
    have ht := threshold_pos hn
    obtain ⟨e, he, hb⟩ := exists_between (show (0 : ℝ) <
      min (1 / 64) (min (min r (threshold n)) (min δ γ)) by positivity)
    simp only [lt_min_iff] at hb
    have h := H n hn e he hb.1
    obtain ⟨hl, hg, hg'⟩ := h.comparison hU hn he hb.1
    have hd := (div_pos (loss_pos n he) (by norm_num : (0 : ℝ) < 24)).trans_le hl
    have hd' := h.tvUpper.trans (loss_le hn he (by linarith [hb.1]))
    refine ⟨_, h.body, h.body.evenLaw, hd, hd'.trans_lt (lt_min_iff.mpr hb.2.1),
      hg'.trans_lt ?_, lt_of_lt_of_le ?_ hg⟩
    · simpa using hw _ hd (hd'.trans_lt hb.2.2.1)
    · simpa using hw' _ hd (hd'.trans_lt hb.2.2.2)
  · intro n hn r hr
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht := threshold_pos hn
    obtain ⟨e, he, hb⟩ := exists_between (show (0 : ℝ) <
      min (1 / 64) (min r (threshold n)) by positivity)
    obtain ⟨hu, hh⟩ := lt_min_iff.mp hb
    have h := H n hn e he hu
    obtain ⟨hl, hg, _⟩ := h.comparison hU hn he hu
    refine ⟨_, h.body, h.body.evenLaw, (div_pos (loss_pos n he) (by norm_num)).trans_le hl,
      (h.tvUpper.trans (loss_le hn he (by linarith))).trans_lt hh, ?_⟩
    linarith

end Sharp
end CubeLocal
