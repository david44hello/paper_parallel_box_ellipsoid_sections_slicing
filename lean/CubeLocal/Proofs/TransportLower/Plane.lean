-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Dyadic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

/-- For m nested scales, ε ≤ 2⁻ᵐ/16, a test with coefficient a/16
gains a fixed multiple of m a², prior to absorbing the rescaling cost. -/
theorem plane_test (i : Fin 2) (m : ℕ) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε ≤ cutSize m) :
    (m : ℝ) * loss 2 ε ^ 2 ≤ 128 * radialConst 2 *
      (transportSq (unif (iso i ε)) + loss 2 ε ^ 2) := by
  let c := loss 2 ε / 16
  have hc : 0 ≤ c := (div_pos (loss_pos _ he) (by norm_num : (0 : ℝ) < 16)).le
  have hK := cut_body (n := 2) le_rfl (show ε < 1 / 4 by linarith)
  have hf : Integrable (total m ramp) (U (cube 2)) :=
    total_int m (fun _ => ramp_int _ (cube_body 2))
  have hk : Integrable (total m ramp) (U (cornerCut 2 ε)) :=
    total_int m (fun _ => ramp_int _ hK)
  have hg : Integrable (total m (fun t z => weight t z ^ 2)) (U (cube 2)) :=
    total_int m (fun _ => weight_sq_int 2 _)
  have ht := test_transport le_rfl i he hu (hf.const_mul c) (hk.const_mul c)
    (hg.const_mul (3 * c ^ 2)) (fun x _ _ hy => dyadic_test m hc x hy)
  rw [integral_const_mul, integral_const_mul, integral_const_mul, plane_weight] at ht
  have hd := mul_le_mul_of_nonneg_left (total_difference (n := 2) le_rfl m he hs) hc
  unfold c at ht hd
  linarith only [ht, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (loss 2 ε))]

def planeConst := 256 * radialConst 2

theorem planeConst_pos : 0 < planeConst :=
  mul_pos (by norm_num) (radialConst_pos le_rfl)

/-- A lower bound for the orientation-optimized squared transport distance.
For ε = 2⁻ᵐ/16 the extra factor m has logarithmic order. -/
theorem plane_lower (i : Fin 2) (m : ℕ) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε ≤ cutSize m) (hm : planeConst ≤ m) :
    (m : ℝ) * loss 2 ε ^ 2 ≤ planeConst * transportSq (unif (iso i ε)) := by
  have h := plane_test i m he hu hs
  unfold planeConst at hm ⊢
  linarith only [h, mul_le_mul_of_nonneg_right hm (sq_nonneg (loss 2 ε))]

end TransportLower
end CubeLocal
