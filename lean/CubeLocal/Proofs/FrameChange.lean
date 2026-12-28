-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

def reframe {n : ℕ} (A : Frame n) (f : Density n) : Density n :=
  fun x => |A.det.val|⁻¹ * f (A.symm x)

private lemma frame_continuous {n : ℕ} (A : Frame n) : Continuous A := by
  have hfun : (A : Space n → Space n) = ((A : Space n →ₗ[ℝ] Space n) : Space n → Space n) := by
    funext x
    simp
  rw [hfun]
  exact LinearMap.continuous_of_finiteDimensional (A : Space n →ₗ[ℝ] Space n)

lemma map_frame_volume {n : ℕ} (A : Frame n) :
    Measure.map A (volume : Measure (Space n)) =
      ENNReal.ofReal |A.det.val|⁻¹ • (volume : Measure (Space n)) := by
  have hdet_eq : LinearMap.det (A : Space n →ₗ[ℝ] Space n) = A.det.val :=
    (LinearEquiv.coe_det A).symm
  have hdet : LinearMap.det (A : Space n →ₗ[ℝ] Space n) ≠ 0 := by
    rw [hdet_eq]
    exact A.det.ne_zero
  have hpos : 0 < |A.det.val| := abs_pos.mpr A.det.ne_zero
  have hfun : (A : Space n → Space n) = ((A : Space n →ₗ[ℝ] Space n) : Space n → Space n) := by
    funext x
    simp
  rw [hfun, Real.map_linearMap_volume_pi_eq_smul_volume_pi]
  · rw [hdet_eq]
    simp only [abs_inv, ENNReal.ofReal_inv_of_pos hpos]
  · exact hdet

private lemma integral_reframe {n : ℕ} (A : Frame n) (h : Space n → ℝ) :
    ∫ x, |A.det.val|⁻¹ * h (A.symm x) = ∫ x, h x := by
  let e : Space n ≃ᵐ Space n :=
    { toEquiv := A.toEquiv
      measurable_toFun := (frame_continuous A).measurable
      measurable_invFun := (frame_continuous A.symm).measurable }
  have he_eq : (e : Space n → Space n) = (A : Space n → Space n) := rfl
  have hmap := integral_map_equiv (μ := (volume : Measure (Space n))) e (fun y => h (A.symm y))
  simp only [he_eq, A.symm_apply_apply] at hmap
  rw [map_frame_volume A, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul] at hmap
  rw [integral_const_mul, hmap]

private lemma vol_image_frame {n : ℕ} (A : Frame n) (K : Set (Space n)) (hk : Body K) :
    vol (A '' K) = |A.det.val| * vol K := by
  have hpos : 0 < |A.det.val| := abs_pos.mpr A.det.ne_zero
  have hmeas : MeasurableSet (A '' K) :=
    (hk.compact.image (frame_continuous A)).isClosed.measurableSet
  have h1 : Measure.map A (volume : Measure (Space n)) (A '' K) =
      (volume : Measure (Space n)) K := by
    rw [Measure.map_apply (frame_continuous A).measurable hmeas,
        A.injective.preimage_image K]
  have h2 : Measure.map A (volume : Measure (Space n)) (A '' K) =
      ENNReal.ofReal |A.det.val|⁻¹ * (volume : Measure (Space n)) (A '' K) := by
    rw [map_frame_volume A]
    simp [Measure.smul_apply, smul_eq_mul]
  have hvol_enn : (volume : Measure (Space n)) (A '' K) =
      ENNReal.ofReal |A.det.val| * (volume : Measure (Space n)) K := by
    calc
      (volume : Measure (Space n)) (A '' K)
          = 1 * (volume : Measure (Space n)) (A '' K) := (one_mul _).symm
      _ = (ENNReal.ofReal |A.det.val| * ENNReal.ofReal |A.det.val|⁻¹) *
            (volume : Measure (Space n)) (A '' K) := by
          rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
      _ = ENNReal.ofReal |A.det.val| *
            (ENNReal.ofReal |A.det.val|⁻¹ * (volume : Measure (Space n)) (A '' K)) := by
          rw [mul_assoc]
      _ = ENNReal.ofReal |A.det.val| * (volume : Measure (Space n)) K := by
          rw [← h2, h1]
  simp only [vol, Measure.real, hvol_enn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le]

theorem reframe_law {n : ℕ} (A : Frame n) {f : Density n} (hf : EvenLaw f) :
    EvenLaw (reframe A f) := by
  refine
    { nonneg := fun x => mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hf.nonneg (A.symm x))
      even := fun x => by
        simp [reframe, map_neg, hf.even]
      usc := fun x y hy => by
        change |A.det.val|⁻¹ * f (A.symm x) < y at hy
        have hpos : 0 < |A.det.val| := abs_pos.mpr A.det.ne_zero
        have hc : 0 < |A.det.val|⁻¹ := inv_pos.mpr hpos
        have hy' : f (A.symm x) < |A.det.val| * y := by
          calc
            f (A.symm x) = |A.det.val| * (|A.det.val|⁻¹ * f (A.symm x)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
            _ < |A.det.val| * y := mul_lt_mul_of_pos_left hy hpos
        have hev : ∀ᶠ z in 𝓝 (A.symm x), f z < |A.det.val| * y :=
          hf.usc (A.symm x) (|A.det.val| * y) hy'
        exact (((frame_continuous A.symm).tendsto x).eventually hev).mono fun x' hx' => by
          change |A.det.val|⁻¹ * f (A.symm x') < y
          calc
            |A.det.val|⁻¹ * f (A.symm x') < |A.det.val|⁻¹ * (|A.det.val| * y) :=
              mul_lt_mul_of_pos_left hx' hc
            _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      concave := fun x y t ht0 ht1 => by
        have hpos : 0 < |A.det.val|⁻¹ := inv_pos.mpr (abs_pos.mpr A.det.ne_zero)
        have hnn : 0 ≤ |A.det.val|⁻¹ := hpos.le
        unfold reframe
        rw [Real.mul_rpow hnn (hf.nonneg _), Real.mul_rpow hnn (hf.nonneg _)]
        have hmul :
            (|A.det.val|⁻¹ ^ (1 - t) * f (A.symm x) ^ (1 - t)) *
              (|A.det.val|⁻¹ ^ t * f (A.symm y) ^ t) =
            |A.det.val|⁻¹ * (f (A.symm x) ^ (1 - t) * f (A.symm y) ^ t) := by
          have hpow : |A.det.val|⁻¹ ^ (1 - t) * |A.det.val|⁻¹ ^ t = |A.det.val|⁻¹ := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          calc
            (|A.det.val|⁻¹ ^ (1 - t) * f (A.symm x) ^ (1 - t)) *
                (|A.det.val|⁻¹ ^ t * f (A.symm y) ^ t) =
                (|A.det.val|⁻¹ ^ (1 - t) * |A.det.val|⁻¹ ^ t) *
                  (f (A.symm x) ^ (1 - t) * f (A.symm y) ^ t) := by ring
            _ = |A.det.val|⁻¹ * (f (A.symm x) ^ (1 - t) * f (A.symm y) ^ t) := by rw [hpow]
        rw [hmul, map_add, map_smul, map_smul]
        exact mul_le_mul_of_nonneg_left (hf.concave (A.symm x) (A.symm y) t ht0 ht1) hnn
      mass := by
        unfold reframe
        rw [integral_reframe A f, hf.mass] }

theorem reframe_unif {n : ℕ} (A : Frame n) (K : Set (Space n)) (hk : Body K) :
    reframe A (unif K) = unif (A '' K) := by
  funext x
  unfold reframe unif
  by_cases hx : x ∈ A '' K
  · have hx' : A.symm x ∈ K := by
      rcases hx with ⟨y, hy, rfl⟩
      simpa using hy
    simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx, vol_image_frame A K hk]
    by_cases hv : vol K = 0
    · simp [hv]
    · have ha : |A.det.val| ≠ 0 := (abs_pos.mpr A.det.ne_zero).ne'
      have hab : |A.det.val| * vol K ≠ 0 := mul_ne_zero ha hv
      calc
        |A.det.val|⁻¹ * (vol K)⁻¹ =
            (|A.det.val|⁻¹ * (vol K)⁻¹) * ((|A.det.val| * vol K) * (|A.det.val| * vol K)⁻¹) := by
          rw [mul_inv_cancel₀ hab, mul_one]
        _ = (|A.det.val|⁻¹ * |A.det.val|) * ((vol K)⁻¹ * vol K) * (|A.det.val| * vol K)⁻¹ := by
          ring
        _ = (|A.det.val| * vol K)⁻¹ := by
          rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hv, one_mul, one_mul]
  · have hx' : A.symm x ∉ K := fun h => hx ⟨A.symm x, h, A.apply_symm_apply x⟩
    simp [hx, hx']

theorem reframe_tv {n : ℕ} (A : Frame n) (f g : Density n) :
    tv (reframe A f) (reframe A g) = tv f g := by
  unfold tv reframe
  congr 1
  have h : ∀ x, |(|A.det.val|⁻¹ * f (A.symm x) - |A.det.val|⁻¹ * g (A.symm x))| =
      |A.det.val|⁻¹ * |f (A.symm x) - g (A.symm x)| := fun x => by
    rw [← mul_sub, abs_mul, abs_inv, abs_abs]
  simp_rw [h]
  exact integral_reframe A (fun x => |f x - g x|)

end CubeLocal
