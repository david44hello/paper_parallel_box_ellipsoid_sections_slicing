-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.Volume
public import CubeLocal.Proofs.TvSplit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

theorem cut_vol (n : ℕ) (he : 0 < ε) (hu : ε < 1) :
    vol (cornerCut n ε) = 2 ^ n * (1 - loss n ε) := by
  have hd : vol (caps n ε) = vol (cube n) - vol (cornerCut n ε) :=
    measureReal_sdiff (fun _ hx => hx.1) (cut_closed n ε).measurableSet
      (cube_body n).compact.measure_lt_top.ne
  rw [caps_vol n he hu, cube_vol] at hd
  linarith

theorem cut_tv (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    tv (unif (cornerCut n ε)) (unif (cube n)) = loss n ε := by
  have hK := cut_body hn hu
  have hQ := cube_body n
  have hsub : cornerCut n ε ⊆ cube n := fun _ hx => hx.1
  have hv : vol (cornerCut n ε) ≤ vol (cube n) :=
    measureReal_mono hsub hQ.compact.measure_lt_top.ne
  have hf : (fun x => max (unif (cube n) x - unif (cornerCut n ε) x) 0) =
      (caps n ε).indicator (fun _ => (vol (cube n))⁻¹) := by
    funext x
    by_cases hx : x ∈ cornerCut n ε
    · have hi := one_div_le_one_div_of_le hK.vol_pos hv
      rw [one_div, one_div] at hi
      simp [unif, caps, hx, hsub hx, hi]
    · by_cases h : x ∈ cube n <;> simp [caps, unif, h, hx, hQ.vol_pos.le]
  rw [← tv_pos_part hK.evenLaw.mass hQ.evenLaw.mass, hf, integral_indicator (caps_meas n ε),
    setIntegral_const, smul_eq_mul]
  change vol (caps n ε) * _ = _
  rw [caps_vol n he (by linarith), cube_vol]
  field_simp

theorem dist_upper (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    distCube (unif (cornerCut n ε)) ≤ loss n ε := by
  rw [← cut_tv hn he hu]
  have h := distCube_le (unif (cornerCut n ε)) (LinearEquiv.refl ℝ _)
  change distCube (unif (cornerCut n ε)) ≤
    tv (unif (cornerCut n ε)) (unif (id '' cube n)) at h
  simpa using h

end Sharp
end CubeLocal
