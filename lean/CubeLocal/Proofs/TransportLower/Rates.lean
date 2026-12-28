-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Plane
public import CubeLocal.Proofs.TransportLower.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

variable {v : ℝ}

/-- The natural-power estimate for the caps controls the fractional power in φ. -/
theorem phi_high_le (hn : 3 ≤ n) (he : 0 < ε) (hv : 0 < v)
    (h : v ≤ 3 * n * loss n ε) :
    phi n v ≤ (3 * (n : ℝ)) ^ (1 + 2 / (n : ℝ)) * (loss n ε * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha := loss_pos n he
  rw [phi, ite_eq_right hv.ne', ite_eq_right (by omega : n ≠ 2)]
  apply (Real.rpow_le_rpow hv.le h (by positivity : (0 : ℝ) ≤ 1 + 2 / (n : ℝ))).trans
  rw [Real.mul_rpow (by positivity) ha.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_add ha, Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply (Real.rpow_le_rpow ha.le (loss_le_pow n he) (by positivity : (0 : ℝ) ≤ 2 / n)).trans
  rw [← Real.rpow_natCast_mul he.le, mul_div_cancel₀ _ hn'.ne', Real.rpow_two]

def highConst (n : ℕ) : ℝ :=
  (3 * (n : ℝ)) ^ (1 + 2 / (n : ℝ)) * geomConst n

theorem highConst_pos (hn : 2 ≤ n) : 0 < highConst n := by
  have : 0 < n := by omega
  have := geomConst_pos hn
  unfold highConst
  positivity

theorem high_rate (hn : 3 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < 1 / geomConst n) (hv : 0 < v) (h : v ≤ 3 * n * loss n ε) :
    phi n v ≤ highConst n * transportSq (unif (iso i ε)) := by
  rw [highConst, mul_assoc]
  exact (phi_high_le hn he hv h).trans
    (mul_le_mul_of_nonneg_left (geometric_lower hn i he hu hs) (by positivity))

theorem find_scale {M : ℕ} (he : 0 < ε) (hu : ε < cutSize M) :
    ∃ m : ℕ, M ≤ m ∧ ε ≤ cutSize m ∧ cutSize (m + 1) < ε := by
  have hex : ∃ k, cutSize k < ε := (cutSize_tendsto.eventually (gt_mem_nhds he)).exists
  have hk := Nat.find_spec hex
  have hM : M < Nat.find hex := by
    by_contra! h
    have hle : cutSize M ≤ cutSize (Nat.find hex) :=
      div_le_div_of_nonneg_right (width_anti h) (by norm_num)
    exact (not_lt.mpr hle) (hk.trans hu)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega))
  · rwa [Nat.sub_add_cancel (by omega)]

/-- Converting the count of scales to the logarithmic correction. -/
def logConst : ℝ := Real.log (Real.exp 1 + 49152) + Real.log 4

theorem logConst_pos : 0 < logConst :=
  add_pos (Real.log_pos (by linarith [Real.exp_pos 1])) (Real.log_pos (by norm_num))

private theorem reciprocal_cut (m : ℕ) :
    1 / (loss 2 (cutSize (m + 1)) / 24) = 49152 * 4 ^ m := by
  unfold loss cutSize width
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  rw [pow_succ _ m, h4, show (1 / 2 : ℝ) ^ m = 1 / 2 ^ m by rw [div_pow, one_pow]]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem log_scale (m : ℕ) (hm : 1 ≤ m) (hs : cutSize (m + 1) < ε)
    (hl : loss 2 ε / 24 ≤ v) (hv : 0 < v) :
    Real.log (Real.exp 1 + 1 / v) ≤ logConst * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl' : loss 2 (cutSize (m + 1)) / 24 ≤ v := by
    apply le_trans _ hl
    unfold loss
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (cutSize_pos _).le hs.le _) (by positivity))
      (by norm_num)
  have hinv := one_div_le_one_div_of_le
    (div_pos (loss_pos 2 (cutSize_pos _)) (by norm_num : (0 : ℝ) < 24)) hl'
  rw [reciprocal_cut] at hinv
  have hb : Real.exp 1 + 1 / v ≤ (Real.exp 1 + 49152) * 4 ^ m := by
    have hf := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)
    linarith [mul_le_mul_of_nonneg_left hf (Real.exp_pos 1).le]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, logConst]
  have h0 := Real.log_pos (show 1 < Real.exp 1 + 49152 by linarith [Real.exp_pos 1])
  nlinarith

def planarConst : ℝ := 36 * logConst * planeConst

theorem planarConst_pos : 0 < planarConst :=
  mul_pos (mul_pos (by norm_num) logConst_pos) planeConst_pos

def start : ℕ := ⌈planeConst⌉₊ + 1

theorem plane_rate (i : Fin 2) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < cutSize start) (hv : 0 < v) (hl : loss 2 ε / 24 ≤ v)
    (hh : v ≤ 6 * loss 2 ε) :
    phi 2 v ≤ planarConst * transportSq (unif (iso i ε)) := by
  obtain ⟨m, hm, hm', hs'⟩ := find_scale he hs
  unfold start at hm
  have hp : planeConst ≤ m := Nat.ceil_le.mp (by omega)
  have hlog := log_scale m (by omega) hs' hl hv
  have hq := plane_lower i m he hu hm' hp
  rw [phi, ite_eq_right hv.ne', ite_eq_left rfl]
  have hpos : 0 ≤ Real.log (Real.exp 1 + 1 / v) := by
    apply Real.log_nonneg
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith [one_div_pos.mpr hv]
  apply (mul_le_mul (pow_le_pow_left₀ hv.le hh 2) hlog hpos (sq_nonneg _)).trans
  unfold planarConst
  linarith only [mul_le_mul_of_nonneg_left hq logConst_pos.le]

end TransportLower
end CubeLocal
