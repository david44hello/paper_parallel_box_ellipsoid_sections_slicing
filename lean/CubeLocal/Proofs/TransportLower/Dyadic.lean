-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Ramp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

def width (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j / 4
def cutSize (m : ℕ) : ℝ := width m / 4

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_le (j : ℕ) : width j ≤ 1 / 4 := by
  unfold width
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem width_anti {j m : ℕ} (hj : j ≤ m) : width m ≤ width j :=
  div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by norm_num)

theorem cutSize_pos (m : ℕ) : 0 < cutSize m := div_pos (width_pos _) (by norm_num)

theorem cutSize_tendsto : Tendsto cutSize atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j / 4 / 4) atTop (𝓝 0)
  simpa only [zero_div] using (h.div_const 4).div_const 4

def total (m : ℕ) (f : ℝ → Space n → ℝ) (x : Space n) :=
  ∑ j ∈ Finset.range m, f (width j) x

theorem total_succ (m : ℕ) (f : ℝ → Space n → ℝ) (x : Space n) :
    total (m + 1) f x = total m f x + f (width m) x := Finset.sum_range_succ _ _

theorem total_int (m : ℕ) {f : ℝ → Space n → ℝ} {μ : Measure (Space n)}
    (hf : ∀ j, Integrable (f (width j)) μ) : Integrable (total m f) μ :=
  integrable_finsetSum (Finset.range m) (f := fun j => f (width j)) (fun j _ => hf j)

theorem total_expect (m : ℕ) {f : ℝ → Space n → ℝ} {μ : Measure (Space n)}
    (hf : ∀ j, Integrable (f (width j)) μ) :
    (∫ x, total m f x ∂μ) = ∑ j ∈ Finset.range m, ∫ x, f (width j) x ∂μ :=
  integral_finsetSum (Finset.range m) (f := fun j => f (width j)) (fun j _ => hf j)

theorem total_difference (hn : 2 ≤ n) (m : ℕ) (he : 0 < ε) (hs : ε ≤ cutSize m) :
    m * (loss n ε / 4) ≤
      (∫ y, total m ramp y ∂U (cube n)) - (∫ x, total m ramp x ∂U (cornerCut n ε)) := by
  have hu : ε < 1 / 4 := by unfold cutSize at hs; linarith [width_le m]
  rw [total_expect m (fun j => ramp_int _ (cube_body n)),
    total_expect m (fun j => ramp_int _ (cut_body hn hu)), ← Finset.sum_sub_distrib]
  have h := Finset.sum_le_sum (s := Finset.range m)
    (f := fun _ => loss n ε / 4)
    (g := fun j => (∫ y, ramp (width j) y ∂U (cube n)) -
      (∫ x, ramp (width j) x ∂U (cornerCut n ε))) (by
        intro j hj
        apply ramp_difference hn he _ (width_le j)
        unfold cutSize at hs
        linarith [width_anti (Finset.mem_range.mp hj).le])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem total_slope (m : ℕ) (x : Space n) {y : Space n} (hy : y ∈ cube n) :
    total m ramp y - total m ramp x ≤ total m weight y * |depth x - depth y| := by
  unfold total
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => ramp_diff_le (width_pos j) x hy

theorem total_weight_le (m : ℕ) (y : Space n) : total m weight y ≤ (width m)⁻¹ := by
  induction m with
  | zero => simp [total, width]
  | succ m ih =>
    rw [total_succ]
    apply (add_le_add ih (weight_bounds (width_pos m) y).2).trans
    unfold width
    rw [pow_succ]
    field_simp
    norm_num

/-- The square of the sum of the slopes is controlled by their squared sum.
Each nonzero slope dominates the sum over all coarser scales. -/
theorem weight_square (m : ℕ) (y : Space n) :
    total m weight y ^ 2 ≤ 3 * total m (fun t x => weight t x ^ 2) y := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total_succ, total_succ]
    have h : total m weight y * weight (width m) y ≤ weight (width m) y ^ 2 := by
      by_cases hy : y ∈ caps n (width m)
      · rw [show weight (width m) y = (width m)⁻¹ from indicator_of_mem hy _, sq]
        exact mul_le_mul_of_nonneg_right (total_weight_le m y) (inv_pos.mpr (width_pos m)).le
      · simp [weight, hy]
    linarith

/-- A single quadratic inequality for the entire sum of tests, so that a
transport plan is charged for its displacement only once. -/
theorem dyadic_test (m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (x : Space n) {y : Space n} (hy : y ∈ cube n) :
    c * total m ramp y - c * total m ramp x ≤ (depth x - depth y) ^ 2 +
      3 * c ^ 2 * total m (fun t z => weight t z ^ 2) y := by
  have hs := mul_le_mul_of_nonneg_left (total_slope m x hy) hc
  have hw := mul_le_mul_of_nonneg_left (weight_square m y) (sq_nonneg c)
  have h := sq_nonneg (|depth x - depth y| - c * total m weight y)
  have ha := sq_nonneg (|depth x - depth y| + c * total m weight y)
  linarith only [hs, hw, h, ha, sq_abs (depth x - depth y)]

theorem weight_sq_eq (t : ℝ) :
    (fun x : Space n => weight t x ^ 2) = (caps n t).indicator (fun _ => (t⁻¹) ^ 2) := by
  funext x
  by_cases hx : x ∈ caps n t <;> simp [weight, hx]

theorem weight_sq_int (n : ℕ) (t : ℝ) :
    Integrable (fun x : Space n => weight t x ^ 2) (U (cube n)) := by
  rw [weight_sq_eq]
  exact event_int (cube_body _) (caps_meas _ _) _

/-- In dimension two every dyadic scale contributes exactly 1/2 to this
quadratic penalty, by the cap volume formula from §4. -/
theorem plane_weight (m : ℕ) :
    (∫ y, total m (fun t z => weight t z ^ 2) y ∂U (cube 2)) = m / 2 := by
  have h (j : ℕ) : (∫ y, weight (width j) y ^ 2 ∂U (cube 2)) = 1 / 2 := by
    have hp := width_pos j
    rw [weight_sq_eq, event_expect (cube_body 2) (caps_meas _ _) (caps_sub _ _),
      cube_vol, caps_vol _ hp (by linarith [width_le j])]
    norm_num [loss, Nat.factorial]
    field_simp
  rw [total_expect m (f := fun t z => weight t z ^ 2)
    (fun j => weight_sq_int 2 (width j))]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end TransportLower
end CubeLocal
