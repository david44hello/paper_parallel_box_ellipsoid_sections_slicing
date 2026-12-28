-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Near.Levels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Near

variable {n : ℕ} {f : Density n}

/-- A single homothety puts both level inclusions in the required frame. -/
theorem rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ eta n) (hratio : b ≤ a * (1 + eta n))
    (hin : dilate a (cube n) ⊆ level f (smallLevel n))
    (hmid : level f (smallLevel n) ⊆ level f 1)
    (hout : level f 1 ⊆ dilate b (cube n)) : twoLevels f := by
  let A : Frame n :=
    { toFun := fun x => b⁻¹ • x
      invFun := fun x => b • x
      left_inv := fun x => smul_inv_smul₀ hb.ne' x
      right_inv := fun x => inv_smul_smul₀ hb.ne' x
      map_add' := smul_add _
      map_smul' := fun c x => smul_comm _ c x }
  refine ⟨A, ?_, image_mono hmid, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨b • ((1 + eta n)⁻¹ • x), hin ?_, inv_smul_smul₀ hb.ne' _⟩
    let q := b / (1 + eta n) / a
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q ≤ 1 := by
      unfold q
      rw [div_le_iff₀ ha, one_mul, div_le_iff₀ (by positivity : 0 < 1 + eta n)]
      exact hratio
    have hz : (0 : Space n) ∈ cube n :=
      ⟨fun _ => show (-1 : ℝ) ≤ 0 by norm_num, fun _ => show (0 : ℝ) ≤ 1 by norm_num⟩
    have hqx : q • x ∈ cube n := by
      simpa using (cube_body n).convex hx hz hq (sub_nonneg.mpr hq') (by ring)
    refine ⟨q • x, hqx, ?_⟩
    change a • (q • x) = b • ((1 + eta n)⁻¹ • x)
    rw [smul_smul, smul_smul, show a * q = b * (1 + eta n)⁻¹ by
      unfold q
      rw [mul_div_cancel₀ _ ha.ne', div_eq_mul_inv]]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hout hx
    change b⁻¹ • (b • y) ∈ cube n
    rwa [inv_smul_smul₀ hb.ne']

end Near

/-- Corollary 1.4 in the reference frame. No assumption on the support or
on the existence of an optimizing frame is needed. -/
theorem levels_of_tv_cube {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    (hd : tv f (unif (cube n)) < threshold n) : twoLevels f := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hs : 0 < smallLevel n := by unfold smallLevel; positivity
  have hs' : smallLevel n ≤ 1 := by
    unfold smallLevel
    rw [div_le_iff₀ (by positivity)]
    linarith
  let r := eta n / 8
  have hr : 0 < r := by unfold r eta radius; positivity
  have he : eta n = 8 * r := by unfold r; ring
  have hr' : 8 * r ≤ 1 := by
    rw [← he]
    unfold eta radius
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  have hin := Near.inner hf hs hs' hr (by linarith) hd
  have hout := Near.outer hf hs hs' hr hr' hd hin
  refine Near.rescale (by linarith) (by positivity) (by linarith) ?_
    hin (Near.level_mono hf hs') hout
  rw [he]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr')]

end CubeLocal
