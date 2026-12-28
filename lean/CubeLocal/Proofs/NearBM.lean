-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.NearBM.Inclusion
public import CubeLocal.Proofs.BMCompact
public import CubeLocal.Proofs.Frame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {K : Set (Space n)}

namespace NearBM

/-- For the comparison parallelotope P = A Q, the map b A⁻¹ sends K into Q
and covers b² Q whenever b K ⊆ P and b P ⊆ K. -/
theorem feasible_of_mutual (A : Frame n) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hKP : dilate b K ⊆ A '' cube n) (hPK : dilate b (A '' cube n) ⊆ K) :
    feasible K (b ^ 2)⁻¹ := by
  let S : Frame n :=
    { toFun := fun x => b • x
      invFun := fun x => b⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hb.ne' x
      right_inv := fun x => smul_inv_smul₀ hb.ne' x
      map_add' := smul_add _
      map_smul' := fun c x => smul_comm _ c x }
  refine ⟨(one_le_inv₀ (by positivity : 0 < b ^ 2)).mpr (pow_le_one₀ hb.le hb'),
    A.symm.trans S, ?_, ?_⟩
  · rw [inv_inv]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨b • A x, hPK ⟨A x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    change b • A.symm (b • A x) = b ^ 2 • x
    rw [map_smul, A.symm_apply_apply, smul_smul, sq]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hKP ⟨x, hx, rfl⟩
    change A y = b • x at he
    change b • A.symm x ∈ cube n
    rwa [← map_smul, ← he, A.symm_apply_apply]

/-- The strict inequality leaves room at the endpoint, so no limit of
optimizing frames or of n-th roots is needed. -/
private theorem ratio_lt {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    ((1 - 2 * r) ^ 2)⁻¹ < 1 + 8 * r := by
  have hb : 0 < 1 - 2 * r := by linarith
  rw [inv_lt_iff_one_lt_mul₀' (by positivity)]
  calc
    1 < (1 - 4 * r) * (1 + 8 * r) := by
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr')]
    _ ≤ (1 - 2 * r) ^ 2 * (1 + 8 * r) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r]) (by positivity)

/-- A small discrepancy from any one parallelotope gives a BM comparison
in its own frame, using the TV distance in the original coordinates. -/
theorem bm_lt_of_tv_frame_lt_pow (hK : Body K) (A : Frame n)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (hd : tv (unif K) (unif (A '' cube n)) < r ^ n) : bm K < 1 + 8 * r := by
  obtain ⟨hKP, hPK⟩ := mutual_inclusions hK (frame_cube A) hr.le (by linarith) hd
  have hfeas := feasible_of_mutual A (by linarith) (by linarith) hKP hPK
  exact lt_of_le_of_lt (csInf_le (s := {t | feasible K t}) ⟨1, fun _ ht => ht.1⟩ hfeas)
    (ratio_lt hr hr')

end NearBM

/-- The BM lower estimate holds against each comparison frame individually. -/
theorem bm_pow_le_tv_frame (hn : 2 ≤ n) (hK : Body K) (hbm : bm K ≤ 1 + radius n)
    (A : Frame n) : ((bm K - 1) / 8) ^ n ≤ tv (unif K) (unif (A '' cube n)) := by
  have hlow : 1 ≤ bm K := (bm_attained hn hK).1
  rcases hlow.eq_or_lt with he | hlt
  · rw [← he, sub_self, zero_div, zero_pow (by omega : n ≠ 0)]
    exact tv_nonneg _ _
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hrad : radius n ≤ 1 / 2 := by
    unfold radius
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hr : 0 < (bm K - 1) / 8 := by linarith
  have hr' : (bm K - 1) / 8 ≤ 1 / 16 := by linarith
  by_contra! hd
  linarith [NearBM.bm_lt_of_tv_frame_lt_pow hK A hr hr' hd]

/-- The geometric part of the BM lower bound in §4. -/
theorem bm_pow_le_distCube (hn : 2 ≤ n) (hK : Body K) (hbm : bm K ≤ 1 + radius n) :
    ((bm K - 1) / 8) ^ n ≤ distCube (unif K) :=
  le_ciInf (bm_pow_le_tv_frame hn hK hbm)

/-- The lower body estimate implies the BM bound with the very same constant. -/
theorem bm_lower_of_body {c : ℝ} (hc : 0 < c) (hb : BodyBound c) : BMLower c := by
  intro n hn K hK hbm
  exact (mul_le_mul_of_nonneg_left (bm_pow_le_distCube hn hK hbm) hc.le).trans
    (hb n hn K hK hbm).1

end CubeLocal
