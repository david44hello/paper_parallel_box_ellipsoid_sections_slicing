-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.TV

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

theorem cube_inertia (i : Fin n) :
    (∫ x in cube n, x i ^ 2) = 2 ^ n / 3 := by
  let I := Icc (-1 : ℝ) 1
  let μ : Fin n → Measure ℝ := fun _ => volume.restrict I
  have hQ : volume.restrict (cube n) = Measure.pi μ := by
    have hI : cube n = Set.univ.pi (fun _ => I) := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, forall_const, I, mem_cube, abs_le, Set.mem_Icc]
    rw [hI]
    exact Measure.restrict_pi_pi (fun _ => volume) (fun _ => I)
  let f (j : Fin n) (t : ℝ) := if j = i then t ^ 2 else (1 : ℝ)
  have hf (j : Fin n) : (∫ t, f j t ∂μ j) = 2 * (if j = i then 1 / 3 else 1 : ℝ) := by
    change (∫ t in Icc (-1 : ℝ) 1, f j t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)]
    by_cases h : j = i
    · simp only [f, h, ↓reduceIte, integral_pow]
      norm_num
    · simp [f, h]
      norm_num
  have hx (x : Space n) : x i ^ 2 = ∏ j, f j (x j) := by simp [f]
  have : ∀ j, IsFiniteMeasure (μ j) := by
    intro j
    unfold μ I
    infer_instance
  rw [hQ]
  simp_rw [hx, integral_fintype_prod_eq_prod f, hf]
  rw [Finset.prod_mul_distrib]
  simp
  ring

theorem cap_coordinate {x : Space n} (hx : x ∈ caps n ε) (i : Fin n) :
    1 - ε < |x i| := by
  obtain ⟨hQ, hs⟩ := mem_caps.mp hx
  have h := Finset.single_le_sum (f := fun j => 1 - |x j|)
    (fun j _ => sub_nonneg.mpr (mem_cube.mp hQ j)) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  linarith

/-- The removed fraction of one diagonal entry of the cube's unnormalized inertia. -/
def inertiaLoss (i : Fin n) (ε : ℝ) : ℝ :=
  (3 / 2 ^ n) * (∫ x in caps n ε, x i ^ 2)

private theorem sq_integrable (i : Fin n) :
    IntegrableOn (fun x : Space n => x i ^ 2) (cube n) :=
  (show Continuous (fun x : Space n => x i ^ 2) by fun_prop).continuousOn.integrableOn_compact
    (cube_body _).compact

theorem inertia_bounds (i : Fin n) (he : 0 < ε) (hu : ε < 1) :
    3 * (1 - 2 * ε) * loss n ε ≤ inertiaLoss i ε ∧
    inertiaLoss i ε ≤ 3 * loss n ε := by
  have hi := (sq_integrable i).mono_set (caps_sub n ε)
  have hm := caps_meas n ε
  have hfin : volume (caps n ε) ≠ ⊤ := measure_ne_top_of_subset (caps_sub n ε) (cube_body n).compact.measure_lt_top.ne
  have hl : vol (caps n ε) * (1 - 2 * ε) ≤ ∫ x in caps n ε, x i ^ 2 := by
    have h := setIntegral_mono_on (integrableOn_const (C := 1 - 2 * ε) hfin) hi hm
      (fun x hx => by nlinarith [cap_coordinate hx i, sq_abs (x i), sq_nonneg (1 - |x i|)])
    rw [setIntegral_const, smul_eq_mul] at h
    exact h
  have hh : (∫ x in caps n ε, x i ^ 2) ≤ vol (caps n ε) * 1 := by
    have h := setIntegral_mono_on hi (integrableOn_const (C := (1 : ℝ)) hfin) hm
      (fun x hx => by nlinarith [mem_cube.mp hx.1 i, sq_abs (x i), abs_nonneg (x i)])
    rw [setIntegral_const, smul_eq_mul] at h
    exact h
  rw [caps_vol n he hu] at hl hh
  unfold inertiaLoss
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    apply le_of_eq
    field_simp
  · refine (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 3 / 2 ^ n)).trans ?_
    apply le_of_eq
    field_simp

theorem cov_diagonal (i : Fin n) (he : 0 < ε) (hu : ε < 1) :
    cov (unif (cornerCut n ε)) i i = (1 - inertiaLoss i ε) / (3 * (1 - loss n ε)) := by
  have hsub : cornerCut n ε ⊆ cube n := fun _ hx => hx.1
  have hs := (cut_closed n ε).measurableSet
  have hf : (fun x => x i * x i * unif (cornerCut n ε) x) =
      (cornerCut n ε).indicator (fun x => x i ^ 2 / vol (cornerCut n ε)) := by
    funext x
    by_cases hx : x ∈ cornerCut n ε <;> simp [unif, hx, div_eq_mul_inv, sq]
  change (∫ x, x i * x i * unif (cornerCut n ε) x) = _
  rw [hf, integral_indicator hs, integral_div, cut_vol n he hu]
  have hd : (∫ x in caps n ε, x i ^ 2) =
      2 ^ n / 3 - ∫ x in cornerCut n ε, x i ^ 2 := by
    rw [caps, setIntegral_sdiff hs (sq_integrable i) hsub, cube_inertia]
  have ha : 1 - inertiaLoss i ε =
      3 / 2 ^ n * (∫ x in cornerCut n ε, x i ^ 2) := by
    rw [inertiaLoss, hd]
    field_simp
    ring
  rw [ha, div_eq_mul_inv, div_eq_mul_inv _ (3 * _), mul_inv_rev, mul_inv_rev]
  ring

end Sharp
end CubeLocal
