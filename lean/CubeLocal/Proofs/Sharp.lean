-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.BM
public import CubeLocal.Proofs.Sharp.Inertia
public import CubeLocal.Proofs.Sharp.Log
public import CubeLocal.Proofs.Sharp.Symmetry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

/-- Exact gap in terms of the fractions removed from volume and inertia. -/
theorem gap_formula (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) (i : Fin n) :
    gap (unif (cornerCut n ε)) =
      ((n : ℝ) + 2) * Real.log (1 - loss n ε) - n * Real.log (1 - inertiaLoss i ε) := by
  have hu' : ε < 1 := by linarith
  have ha := loss_le hn he hu'.le
  have hb := (inertia_bounds i he hu').2
  have hd : (cov (unif (cornerCut n ε))).det =
      ((1 - inertiaLoss i ε) / (3 * (1 - loss n ε))) ^ n := by
    rw [cov_scalar ε i, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, cov_diagonal i he hu']
  rw [gap, (cut_body hn hu).entropy, hd, cut_vol n he hu']
  exact gap_identity _ (by linarith) (by linarith)

/-- An absolute, dimension-uniform error estimate for the first-order term. -/
theorem gap_expansion (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    |gap (unif (cornerCut n ε)) - (2 * n - 2) * loss n ε| ≤ 24 * n * ε * loss n ε := by
  let i : Fin n := ⟨0, by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : loss n ε ≤ 1 / 6 := by
    apply (loss_le_div hn he (by linarith)).trans
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  rw [gap_formula hn he hu i]
  obtain ⟨hl, hh⟩ := inertia_bounds i he (by linarith)
  exact gap_remainder hn he hu (loss_pos n he) (loss_le hn he (by linarith)) hs hl hh

/-- The normalized gap converges to its exact first-order coefficient. -/
theorem gap_limit (hn : 2 ≤ n) :
    Tendsto (fun e : ℝ => gap (unif (cornerCut n e)) / loss n e)
      (𝓝[>] 0) (𝓝 (2 * (n : ℝ) - 2)) := by
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun e : ℝ => 24 * n * e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (24 * (n : ℝ))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with e he hu
  have ha := loss_pos n (show 0 < e from he)
  have hd : gap (unif (cornerCut n e)) / loss n e - (2 * n - 2) =
      (gap (unif (cornerCut n e)) - (2 * n - 2) * loss n e) / loss n e := by
    field_simp
  rw [Real.dist_eq, hd, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact gap_expansion hn he hu

theorem estimates (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) : Estimates n ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨cut_body hn hu, bm_lower hn he hu,
    (bm_upper hn he hu).trans (div_le_self he.le (by linarith)), dist_upper hn he hu,
    gap_expansion hn he hu⟩

theorem dist_lower (hU : UpperBound) (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 64) :
    loss n ε / 24 ≤ distCube (unif (cornerCut n ε)) :=
  ((estimates hn he (by linarith)).comparison hU hn he hu).1

/-- The sharpness of the BM exponent uses only the cut family. -/
theorem bm_examples (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : p < n)
    (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ K : Set (Space n), Body K ∧ 1 < bm K ∧ bm K - 1 < min r (radius n) ∧
      gap (unif K) < c * ((bm K - 1) / 8) ^ p :=
  bm_examples_of_estimates (fun _ hn _ he hu => estimates hn he (by linarith))
    n hn p hp c hc r hr

end Sharp

/-- Sharp powers and the necessary linear dependence on dimension in §4. -/
theorem optimalExponents (hU : UpperBound) : OptimalExponents :=
  Sharp.optimal_of_estimates hU fun _ hn _ he hu => Sharp.estimates hn he (by linarith)

end CubeLocal
