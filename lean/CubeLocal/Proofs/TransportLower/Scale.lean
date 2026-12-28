-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

variable {K : Set (Space n)} {r : ℝ}

def scaling (n : ℕ) (hr : 0 < r) : Frame n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv := inv_smul_smul₀ hr.ne'
  right_inv := smul_inv_smul₀ hr.ne'
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x

theorem dilate_body (hK : Body K) (hr : 0 < r) : Body (dilate r K) :=
  hK.frame (scaling n hr)

theorem dilate_vol (K : Set (Space n)) (hr : 0 < r) : vol (dilate r K) = r ^ n * vol K := by
  have h := Measure.addHaar_smul_of_nonneg volume hr.le K
  rw [Module.finrank_pi, Fintype.card_fin] at h
  unfold vol Measure.real
  exact (congrArg ENNReal.toReal h).trans (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

theorem cov_integral (hK : Body K) (i j : Fin n) :
    cov (unif K) i j = ∫ x, x i * x j ∂U K := by
  have hf : (fun x => x i * x j * unif K x) =
      K.indicator (fun x => x i * x j / vol K) := by
    ext x
    by_cases hx : x ∈ K <;> simp [hx, unif, div_eq_mul_inv]
  change (∫ x, x i * x j * unif K x) = _
  rw [hf, integral_indicator hK.compact.isClosed.measurableSet, integral_div, uniform_integral hK]

theorem dilate_cov (hK : Body K) (hr : 0 < r) (i j : Fin n) :
    cov (unif (dilate r K)) i j = r ^ 2 * cov (unif K) i j := by
  have hp := frame_preserving (scaling n hr) hK
  have hi : Integrable (fun x : Space n => x i * x j) (U K) :=
    uniform_int hK (by fun_prop)
  rw [cov_integral (dilate_body hK hr), cov_integral hK, ← expect_pull hp hi,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change x i * x j = r ^ 2 * (r⁻¹ * x i * (r⁻¹ * x j))
  field_simp

theorem dilate_gap (hK : Body K) (hr : 0 < r) (hdet : (cov (unif K)).det ≠ 0) :
    gap (unif (dilate r K)) = gap (unif K) := by
  have hd : cov (unif (dilate r K)) = r ^ 2 • cov (unif K) := by
    ext i j
    exact dilate_cov hK hr i j
  rw [gap, gap, (dilate_body hK hr).entropy, hK.entropy, dilate_vol K hr,
    Real.log_mul (by positivity) hK.vol_pos.ne', Real.log_pow, hd, Matrix.det_smul,
    Fintype.card_fin, Real.log_mul (by positivity) hdet, Real.log_pow, Real.log_pow]
  norm_num
  ring

/-- The scalar bringing the corner cut to covariance identity. -/
def factor (i : Fin n) (ε : ℝ) : ℝ :=
  Real.sqrt (3 * (1 - loss n ε) / (1 - inertiaLoss i ε))

def iso (i : Fin n) (ε : ℝ) := dilate (factor i ε) (cornerCut n ε)

theorem factor_spec (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    0 < factor i ε ∧ factor i ε ^ 2 * (1 - inertiaLoss i ε) = 3 * (1 - loss n ε) ∧
    0 ≤ factor i ε ^ 2 - 3 ∧ factor i ε ^ 2 - 3 ≤ 18 * loss n ε ∧ factor i ε ^ 2 ≤ 6 := by
  have ha := loss_pos n he
  have ha' := loss_le hn he (by linarith)
  obtain ⟨hl, hh⟩ := inertia_bounds i he (by linarith)
  have hb : loss n ε ≤ inertiaLoss i ε := by nlinarith
  have hp : 0 < 1 - loss n ε := by linarith
  have hq : 0 < 1 - inertiaLoss i ε := by linarith
  have hf : factor i ε ^ 2 * (1 - inertiaLoss i ε) = 3 * (1 - loss n ε) := by
    unfold factor
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hq.ne']
  have h0 : 0 ≤ factor i ε ^ 2 - 3 := by
    apply le_of_mul_le_mul_right _ hq
    linarith
  have h1 : factor i ε ^ 2 - 3 ≤ 18 * loss n ε := by
    apply le_of_mul_le_mul_right _ hq
    nlinarith
  exact ⟨by unfold factor; positivity, hf, h0, h1, by linarith⟩

theorem iso_body (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    Body (iso i ε) :=
  dilate_body (cut_body hn (by linarith)) (factor_spec hn i he hu).1

theorem iso_cov (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    cov (unif (iso i ε)) = 1 := by
  obtain ⟨hr, hf, _⟩ := factor_spec hn i he hu
  have hp : 0 < 1 - loss n ε := by linarith [loss_le hn he (by linarith)]
  ext j k
  rw [iso, dilate_cov (cut_body hn (by linarith)) hr, cov_scalar ε i]
  by_cases h : j = k
  · subst k
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, cov_diagonal i he (by linarith),
      ← mul_div_assoc, hf, div_self (by positivity)]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, mul_zero]

theorem iso_gap (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    gap (unif (iso i ε)) = gap (unif (cornerCut n ε)) := by
  apply dilate_gap (cut_body hn (by linarith)) (factor_spec hn i he hu).1
  intro h
  have hdet := congrArg Matrix.det (iso_cov hn i he hu)
  have hd : cov (unif (iso i ε)) = factor i ε ^ 2 • cov (unif (cornerCut n ε)) := by
    ext j k
    exact dilate_cov (cut_body hn (by linarith)) (factor_spec hn i he hu).1 j k
  rw [hd, Matrix.det_smul, h, mul_zero, Matrix.det_one] at hdet
  exact zero_ne_one hdet

theorem iso_dist (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    distCube (unif (iso i ε)) ≤ loss n ε := by
  have hr := (factor_spec hn i he hu).1
  have hs : iso i ε ⊆ dilate (factor i ε) (cube n) :=
    image_mono (fun _ hx => hx.1)
  refine (distCube_le _ (scaling n hr)).trans ?_
  change tv _ (unif (dilate (factor i ε) (cube n))) ≤ _
  rw [tv_nested (iso_body hn i he hu) (dilate_body (cube_body n) hr) hs, iso,
    dilate_vol _ hr, dilate_vol _ hr, cube_vol, cut_vol n he (by linarith)]
  rw [div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

end TransportLower
end CubeLocal
