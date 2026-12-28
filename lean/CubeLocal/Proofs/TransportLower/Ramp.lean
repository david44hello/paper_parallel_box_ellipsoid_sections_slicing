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

variable {t : ℝ}

/-- A triangular function of the squared radial deficit. -/
def ramp (t : ℝ) (x : Space n) := max (1 - depth x / t) 0

/-- Only the second marginal near the corners can contribute positively. -/
def weight (t : ℝ) (y : Space n) := (caps n t).indicator (fun _ => t⁻¹) y

theorem ramp_continuous (n : ℕ) (t : ℝ) : Continuous (ramp (n := n) t) := by
  unfold ramp depth sqNorm
  fun_prop

theorem ramp_int (t : ℝ) {K : Set (Space n)} (hK : Body K) :
    Integrable (ramp t) (U K) :=
  uniform_int hK (ramp_continuous _ _)

theorem ramp_zero (ht : 0 < t) {y : Space n} (hy : y ∈ cube n) (hc : y ∉ caps n t) :
    ramp t y = 0 := by
  have hk : y ∈ cornerCut n t := by_contra fun h => hc ⟨hy, h⟩
  exact max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr (depth_cut hk)))

theorem ramp_mean (hn : 2 ≤ n) (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    (∫ y, ramp t y ∂U (cube n)) ≤ 1 / 4 := by
  have hQ := cube_body n
  have hle : ramp t ≤ᵐ[U (cube n)] (caps n t).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [uniform_mem hQ] with y hy
    by_cases hc : y ∈ caps n t
    · rw [indicator_of_mem hc]
      exact max_le (sub_le_self _ (div_nonneg (sub_nonneg.mpr (sq_le_n hy)) ht.le)) zero_le_one
    · rw [ramp_zero ht hy hc, indicator_of_notMem hc]
  have hb := integral_mono_ae (ramp_int t hQ) (event_int hQ (caps_meas _ _) _) hle
  rw [event_expect hQ (caps_meas _ _) (caps_sub _ _), caps_vol _ ht (by linarith),
    cube_vol, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), mul_one] at hb
  exact hb.trans ((loss_le hn ht (by linarith)).trans ht')

/-- At each scale between 4ε and 1/4 the difference of expectations is
at least a quarter of the full missing mass. -/
theorem ramp_difference (hn : 2 ≤ n) (he : 0 < ε) (hs : 4 * ε ≤ t) (ht' : t ≤ 1 / 4) :
    loss n ε / 4 ≤ (∫ y, ramp t y ∂U (cube n)) -
      (∫ x, ramp t x ∂U (cornerCut n ε)) := by
  have ht : 0 < t := by linarith
  have hQ := cube_body n
  have hK := cut_body hn (show ε < 1 / 4 by linarith)
  have hsub : cornerCut n ε ⊆ cube n := fun _ hx => hx.1
  have hi : IntegrableOn (ramp t) (cube n) :=
    (ramp_continuous _ _).continuousOn.integrableOn_compact hQ.compact
  have hm := caps_meas n ε
  have hfin : volume (caps n ε) ≠ ⊤ :=
    measure_ne_top_of_subset (caps_sub n ε) hQ.compact.measure_lt_top.ne
  have hl : (1 / 2) * vol (caps n ε) ≤ ∫ x in caps n ε, ramp t x := by
    apply setIntegral_ge_of_const_le_real hm hfin _ (hi.mono_set (caps_sub n ε))
    intro x hx
    apply le_max_of_le_left
    have hd : depth x / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith [depth_cap hx])
    linarith
  rw [caps_vol n he (by linarith), caps,
    setIntegral_sdiff (cut_closed n ε).measurableSet hi hsub] at hl
  have hu := ramp_mean hn ht ht'
  have ha := loss_pos n he
  have ha' := loss_le hn he (by linarith)
  have hq : 0 < 1 - loss n ε := by linarith
  rw [uniform_integral hQ, cube_vol] at hu
  rw [uniform_integral hQ, uniform_integral hK, cut_vol n he (by linarith), cube_vol]
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hp] at hu
  field_simp
  linarith only [hl, mul_le_mul_of_nonneg_right hu ha.le,
    mul_nonneg hp.le (sq_nonneg (loss n ε))]

theorem ramp_diff_le (ht : 0 < t) (x : Space n) {y : Space n} (hy : y ∈ cube n) :
    ramp t y - ramp t x ≤ weight t y * |depth x - depth y| := by
  by_cases hc : y ∈ caps n t
  · rw [weight, indicator_of_mem hc, sub_le_iff_le_add, ramp, ramp]
    apply max_le
    · have ha := mul_le_mul_of_nonneg_left (le_abs_self (depth x - depth y)) (inv_pos.mpr ht).le
      rw [div_eq_inv_mul, div_eq_inv_mul]
      linarith [le_max_left (1 - t⁻¹ * depth x) (0 : ℝ)]
    · exact add_nonneg (by positivity) (le_max_right _ _)
  · rw [ramp_zero ht hy hc, weight, indicator_of_notMem hc, zero_mul, zero_sub]
    exact neg_nonpos.mpr (le_max_right _ _)

theorem weight_bounds (ht : 0 < t) (y : Space n) : 0 ≤ weight t y ∧ weight t y ≤ t⁻¹ := by
  by_cases hy : y ∈ caps n t <;> simp [weight, hy, ht.le]

end TransportLower
end CubeLocal
