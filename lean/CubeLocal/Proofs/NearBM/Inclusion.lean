-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Overlap
public import CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace NearBM

variable {n : ℕ} {K P : Set (Space n)} {r : ℝ}

/-- The fraction lost from either body is bounded by the total variation. -/
theorem vol_sdiff_le_tv_mul (hK : Body K) (hP : Body P) :
    vol (K \ P) ≤ tv (unif K) (unif P) * vol K := by
  have hsum : vol (K ∩ P) + vol (K \ P) = vol K :=
    measureReal_inter_add_sdiff hP.compact.isClosed.measurableSet hK.compact.measure_ne_top
  have hratio : vol (K ∩ P) / max (vol K) (vol P) ≤ vol (K ∩ P) / vol K :=
    div_le_div_of_nonneg_left ENNReal.toReal_nonneg hK.vol_pos (le_max_left _ _)
  rw [tv_unif_overlap hK hP, sub_mul, one_mul]
  linarith [(le_div_iff₀ hK.vol_pos).mp hratio]

/-- The copy of K contracted towards any point of K by factor r must hit P
if the missing fraction is less than r^n. -/
theorem contraction_hits (hK : Body K) (hP : Body P) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : tv (unif K) (unif P) < r ^ n) {z : Space n} (hz : z ∈ K) :
    ∃ y ∈ K, (1 - r) • z + r • y ∈ P := by
  by_contra! h
  have hsub : AffineMap.homothety z r '' K ⊆ K \ P := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact ⟨hK.convex hz hy (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r), h y hy⟩
  have hvol : vol (AffineMap.homothety z r '' K) = r ^ n * vol K := by
    unfold vol Measure.real
    rw [Measure.addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (abs_nonneg _), abs_of_nonneg (pow_nonneg hr _)]
    simp only [Space, Module.finrank_pi, Fintype.card_fin]
  have hle : vol (AffineMap.homothety z r '' K) ≤ vol (K \ P) :=
    measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hK.compact.measure_ne_top)
  rw [hvol] at hle
  exact (mul_lt_mul_of_pos_right hd hK.vol_pos).not_ge
    (hle.trans (vol_sdiff_le_tv_mul hK hP))

/-- Support comparison for arbitrary symmetric convex bodies. A functional
maximized at z on K is at least 1 - 2r times that maximum throughout the
contracted copy based at z. -/
theorem dilate_subset_of_tv_lt_pow (hK : Body K) (hP : Body P)
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1)
    (hd : tv (unif K) (unif P) < r ^ n) : dilate (1 - 2 * r) K ⊆ P := by
  rintro _ ⟨x, hx, rfl⟩
  change (1 - 2 * r) • x ∈ P
  by_contra h
  obtain ⟨l, a, hP', ha⟩ := geometric_hahn_banach_closed_point hP.convex hP.compact.isClosed h
  obtain ⟨z, hz, hmax⟩ := hK.compact.exists_isMaxOn ⟨x, hx⟩ l.continuous.continuousOn
  obtain ⟨y, hy, hyP⟩ := contraction_hits hK hP hr (by linarith) hd hz
  have hxz : l x ≤ l z := hmax hx
  have hyz : l (-y) ≤ l z := hmax (hK.symm _ hy)
  have ha' := hP' _ hyP
  rw [map_neg] at hyz
  rw [map_smul, smul_eq_mul] at ha
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ha'
  linarith [mul_le_mul_of_nonneg_left hxz (show 0 ≤ 1 - 2 * r by linarith),
    mul_le_mul_of_nonneg_left hyz hr]

/-- The same comparison applies in both directions with no change of scale
depending on the ratio of the two volumes. -/
theorem mutual_inclusions (hK : Body K) (hP : Body P)
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1)
    (hd : tv (unif K) (unif P) < r ^ n) :
    dilate (1 - 2 * r) K ⊆ P ∧ dilate (1 - 2 * r) P ⊆ K := by
  refine ⟨dilate_subset_of_tv_lt_pow hK hP hr hr' hd,
    dilate_subset_of_tv_lt_pow hP hK hr hr' ?_⟩
  rwa [tv_unif_overlap hP hK, inter_comm, max_comm, ← tv_unif_overlap hK hP]

end NearBM
end CubeLocal
