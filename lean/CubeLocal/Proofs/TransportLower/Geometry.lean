-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Coupling

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

/-- The smaller caps have deficit below ε/2, while the cut body has
deficit at least ε. This test works for all n ≥ 2. -/
theorem cap_transport (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    loss n (ε / 4) * (ε ^ 2 / 4) ≤
      radialConst n * (transportSq (unif (iso i ε)) + loss n ε ^ 2) := by
  have hQ := cube_body n
  have hf := event_int hQ (caps_meas n (ε / 4)) (ε ^ 2 / 4)
  have hk : Integrable (fun _ => (0 : ℝ)) (U (cornerCut n ε)) := by simp
  have hg : Integrable (fun _ => (0 : ℝ)) (U (cube n)) := by simp
  have ht : ∀ x ∈ cornerCut n ε, ∀ y ∈ cube n,
      (caps n (ε / 4)).indicator (fun _ => ε ^ 2 / 4) y - 0 ≤
      (depth x - depth y) ^ 2 + 0 := by
    intro x hx y _
    by_cases h : y ∈ caps n (ε / 4)
    · rw [indicator_of_mem h]
      nlinarith [depth_cap h, depth_cut hx]
    · rw [indicator_of_notMem h, sub_zero, add_zero]
      exact sq_nonneg _
  have hh := test_transport hn i he hu hf hk hg ht
  rw [event_expect hQ (caps_meas _ _) (caps_sub _ _), caps_vol n (by positivity) (by linarith),
    cube_vol, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)] at hh
  simpa using hh

def geomConst (n : ℕ) : ℝ := 8 * 4 ^ n * radialConst n

theorem geomConst_pos (hn : 2 ≤ n) : 0 < geomConst n := by
  have := radialConst_pos hn
  unfold geomConst
  positivity

/-- For n ≥ 3 the squared rescaling error is dominated by the geometric term. -/
theorem geometric_lower (hn : 3 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < 1 / geomConst n) :
    loss n ε * ε ^ 2 ≤ geomConst n * transportSq (unif (iso i ε)) := by
  have hn' : 2 ≤ n := by omega
  have hh := cap_transport hn' i he hu
  have hmul : (8 * (4 : ℝ) ^ n) * (loss n (ε / 4) * (ε ^ 2 / 4)) =
      2 * loss n ε * ε ^ 2 := by
    unfold loss
    rw [div_pow]
    field_simp
    norm_num
  have hh' := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 8 * 4 ^ n)
  rw [hmul, ← mul_assoc, ← geomConst] at hh'
  have ha := loss_pos n he
  have hc := geomConst_pos hn'
  have herr : geomConst n * loss n ε ≤ ε ^ 2 := by
    have hb := (loss_le_pow n he).trans (pow_le_pow_of_le_one he.le (by linarith) hn)
    refine (mul_le_mul_of_nonneg_left hb hc.le).trans ?_
    have hc' := (lt_div_iff₀ hc).mp hs
    linarith [mul_le_mul_of_nonneg_right hc'.le (sq_nonneg ε)]
  linarith only [hh', mul_le_mul_of_nonneg_right herr ha.le]

end TransportLower
end CubeLocal
