-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Proofs.TvSplit
public import CubeLocal.Proofs.UniformBody
public import CubeLocal.Proofs.Entropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Near

variable {n : ℕ} {f : Density n} {s r : ℝ}

/-- Relative error s/8 on the cube implies the exponential lower bound used
both at the corners and in the midpoint estimate. -/
theorem exp_cut (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (-(s / 4)) ≤ 1 - s / 8 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s / 4))
    (show 0 ≤ 1 - s / 8 by linarith)
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]

/-- The integral of the positive discrepancy after the midpoint contraction. -/
private theorem excess_half (hf : EvenLaw f) :
    (∫ x : Space n, max (f ((2 : ℝ)⁻¹ • x) - unif (cube n) ((2 : ℝ)⁻¹ • x)) 0) =
      2 ^ n * tv f (unif (cube n)) := by
  have hg := (cube_body n).evenLaw
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : Space n => max (f x - unif (cube n) x) 0) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [tv_pos_part hg.mass hf.mass, smul_eq_mul] at h
  have hsym : tv (unif (cube n)) f = tv f (unif (cube n)) := by
    unfold tv
    simp_rw [abs_sub_comm (unif (cube n) _) (f _)]
  simpa only [Space, Module.finrank_pi, Fintype.card_fin, hsym] using h

private theorem midpoint_lower (hf : EvenLaw f) {u : ℝ} (hu : 0 < u)
    (hp : Real.exp (s / 2) * u ≤ f 0) {x : Space n}
    (hx : Real.exp (-(s / 4)) * u ≤ f x) :
    (1 + s / 8) * u ≤ f ((2 : ℝ)⁻¹ • x) := by
  have hc := hf.concave 0 x (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  rw [smul_zero, zero_add, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at hc
  refine le_trans ?_ hc
  have hp' := Real.rpow_le_rpow (by positivity) hp (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  have hx' := Real.rpow_le_rpow (by positivity) hx (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  refine le_trans ?_ (mul_le_mul hp' hx' (by positivity)
    (Real.rpow_nonneg (hf.nonneg 0) _))
  rw [← Real.mul_rpow (by positivity) (by positivity), mul_mul_mul_comm,
    ← Real.exp_add, Real.mul_rpow (by positivity) (by positivity),
    ← Real.exp_mul, Real.mul_rpow hu.le hu.le, ← Real.rpow_add hu,
    show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, Real.rpow_one,
    show (s / 2 + -(s / 4)) * (2 : ℝ)⁻¹ = s / 8 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 8)]) hu.le

/-- An excessive peak forces a deficit at x or an excess at x/2. Both are
integrated on the full space so there is no measurability issue at the boundary. -/
theorem peak_le (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 2 * r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n) :
    f 0 ≤ Real.exp (s / 2) * (vol (cube n))⁻¹ := by
  let g := unif (cube n)
  let u := (vol (cube n))⁻¹
  have hu : 0 < u := inv_pos.mpr (cube_body n).vol_pos
  have hg : EvenLaw g := (cube_body n).evenLaw
  let D := fun x => max (g x - f x) 0
  let P := fun x => max (f x - g x) 0
  have hD : Integrable D := (hg.integrable.sub hf.integrable).pos_part
  have hP : Integrable P := (hf.integrable.sub hg.integrable).pos_part
  have hPh := hP.comp_smul (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  by_contra! hp
  have point (x : Space n) : s / 8 * g x ≤ D x + P ((2 : ℝ)⁻¹ • x) := by
    have hD0 : 0 ≤ D x := le_max_right _ _
    have hP0 : 0 ≤ P ((2 : ℝ)⁻¹ • x) := le_max_right _ _
    by_cases hx : x ∈ cube n
    · have hgx : g x = u := indicator_of_mem hx _
      rw [hgx]
      by_cases hlow : f x < Real.exp (-(s / 4)) * u
      · have h := mul_le_mul_of_nonneg_right (exp_cut hs hs') hu.le
        have hD1 : g x - f x ≤ D x := le_max_left _ _
        linarith
      · have hm := midpoint_lower hf hu hp.le (le_of_not_gt hlow)
        have hg' : g ((2 : ℝ)⁻¹ • x) ≤ u := by
          by_cases hy : (2 : ℝ)⁻¹ • x ∈ cube n
          · exact le_of_eq (indicator_of_mem hy _)
          · simpa [g, unif, hy] using hu.le
        have hP1 : f ((2 : ℝ)⁻¹ • x) - g ((2 : ℝ)⁻¹ • x) ≤ P ((2 : ℝ)⁻¹ • x) :=
          le_max_left _ _
        linarith
    · have hgx : g x = 0 := indicator_of_notMem hx _
      rw [hgx, mul_zero]
      exact add_nonneg hD0 hP0
  have h := integral_mono (hg.integrable.const_mul (s / 8)) (hD.add hPh) point
  have hDi : (∫ x, D x) = tv f g := tv_pos_part hf.mass hg.mass
  have hPi : (∫ x, P ((2 : ℝ)⁻¹ • x)) = 2 ^ n * tv f g := excess_half hf
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, hg.mass, integral_add hD hPh, hDi, hPi] at h
  have h₁ : tv f g < s / 16 := hd.trans_le
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le (by linarith)))
  have h₂ : 2 ^ n * tv f g < s / 16 := calc
    _ < 2 ^ n * (s / 16 * r ^ n) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = s / 16 * (2 * r) ^ n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hr')
  linarith

/-- Every translate of the small cube contains a point with small absolute
error. The box need not be inside the reference cube. -/
theorem box_point (hf : EvenLaw f) (hr : 0 < r)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n) (c : Space n) :
    ∃ y : Space n, (∀ i, |y i - c i| ≤ r) ∧
      |f y - unif (cube n) y| < s / 8 * (vol (cube n))⁻¹ := by
  let B := Icc (fun i => c i - r) (fun i => c i + r)
  have hvol : volume.real B = r ^ n * vol (cube n) := by
    rw [cube_vol, ← mul_pow]
    unfold B Measure.real
    rw [Real.volume_Icc_pi_toReal (by intro i; linarith)]
    simp only [show ∀ i, c i + r - (c i - r) = r * 2 from fun i => by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let E := fun x => |f x - unif (cube n) x|
  have hE : Integrable E := (hf.integrable.sub (cube_body n).evenLaw.integrable).abs
  by_contra! h
  have hle : (∫ _x in B, s / 8 * (vol (cube n))⁻¹) ≤ ∫ x, E x := by
    refine le_trans ?_ (setIntegral_le_integral (s := B) hE (ae_of_all _ fun x => abs_nonneg _))
    refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
      hE.integrableOn measurableSet_Icc ?_
    intro y hy
    apply h y
    intro i
    have hl : c i - r ≤ y i := hy.1 i
    have hu : y i ≤ c i + r := hy.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [setIntegral_const, smul_eq_mul, hvol,
    mul_mul_mul_comm, mul_inv_cancel₀ (cube_body n).vol_pos.ne', mul_one] at hle
  change (∫ x, E x) / 2 < s / 16 * r ^ n at hd
  linarith

end Near
end CubeLocal
