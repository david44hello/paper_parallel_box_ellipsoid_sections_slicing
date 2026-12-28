-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.ThresholdExample

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical

namespace Fibers.Threshold
private theorem cubic (f : ℝ → ℝ) (r s a b c e : ℝ) (hf : ∀ x, f x = a+b*x+c*x^2+e*x^3) :
    (∫ x in r..s, f x) = a*(s-r)+b*(s^2-r^2)/2+c*(s^3-r^3)/3+e*(s^4-r^4)/4 := by
  simp_rw [hf]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  push_cast
  simp only [smul_eq_mul]
  ring

private theorem pieces {g : ℝ → ℝ} (hc : Continuous g) :
    (∫ x in L.axis, width x * g x) =
    (∫ x in (0:ℝ)..1, g x) + (∫ x in (1:ℝ)..3, ((3-x)/2) * g x) := by
  have hg : Continuous (fun x => width x * g x) := by unfold width; fun_prop
  change (∫ x in Ico (0:ℝ) 3, width x * g x) = _
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 1)
      (hg.intervalIntegrable 1 _)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp [width,max_eq_right (sub_nonpos.mpr hx.2)]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)]
    intro x hx
    dsimp only
    rw [width,max_eq_left (sub_nonneg.mpr hx.1)]
    ring

theorem moments :
    (∫ x in L.axis, width x) = 2 ∧
    (∫ x in L.axis, width x * x^2) = 10/3 ∧
    (∫ x in L.axis, width x * width x^2) = 3/2 := by
  refine ⟨?_,?_,?_⟩
  · have h := pieces (g := fun _ => 1) continuous_const
    simp only [mul_one] at h
    rw [h,intervalIntegral.integral_const,cubic _ _ _ (3/2) (-1/2) 0 0 (by intro x; ring)]
    norm_num
  · rw [pieces (g := fun x => x^2) (by fun_prop),integral_pow,
      cubic _ _ _ 0 0 (3/2) (-1/2) (by intro x; ring)]
    norm_num
  · rw [pieces (g := fun x => width x^2) (by unfold width; fun_prop)]
    have hl : (∫ x in (0:ℝ)..1, width x^2) = (∫ _x in (0:ℝ)..1, (1:ℝ)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      simp [width,max_eq_right (sub_nonpos.mpr hx.2)]
    have hr : (∫ x in (1:ℝ)..3, (3-x)/2 * width x^2) =
        (∫ x in (1:ℝ)..3, ((3-x)/2)^3) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)]
      intro x hx
      dsimp only
      rw [width,max_eq_left (sub_nonneg.mpr hx.1)]
      ring
    rw [hl,hr,intervalIntegral.integral_const,cubic _ _ _ (27/8) (-27/8) (9/8) (-1/8)
      (by intro x; ring)]
    norm_num

theorem centered : G Z₀ = log (16/15) := by
  let dims := Parallel.ones 1
  let e := (Fintype.equivFin (Σ i, Fin (dims i))).symm
  let p := scaleProfile L 0 f dims e
  have hs := data_scales data
  have hr := hs.regular e
  have hc := hs.comparison e
  have h : BlocksLaw.Input p f dims :=
    ⟨hs,fun _ _ => rfl,Clock.mass_pos hr hr.interval,hc.1,hs.int_potential⟩
  have he := h.gap_eq (ρ := fun _ => Parallel.rho 1)
    (fun _ => ⟨Parallel.rho_finite 1,Parallel.rho_mean 1⟩) (Parallel.slots 1)
  change G (productDensity L 0 f (Parallel.ones 1) (fun _ => Parallel.rho 1)
    (Parallel.slots 1)) - (∑ _i : Fin 1, G (Parallel.rho 1)) = _ at he
  rw [uniform_factors data,Parallel.rho_gap,Finset.sum_const_zero,sub_zero] at he
  have hh : p.h = width := by
    funext x
    simp [p,scaleProfile,axialDensity,f,dims,Parallel.ones]
  have hmass : p.mass 0 = 2 := by rw [Profile.mass,hh]; exact moments.1
  have hpot : p.avg 0 p.V = 0 := by
    change p.avg 0 (fun _ => 0) = 0
    simp [Profile.avg]
  have hm : p.avg 0 (fun t => t^2) = 5/3 := by
    rw [Profile.avg,hmass,hh]
    change (∫ t in L.axis, width t * t^2) / 2 = _
    rw [moments.2.1]; norm_num
  have hd : BlocksLaw.widthDet p f dims = 3/4 := by
    rw [BlocksLaw.widthDet,Fin.prod_univ_one]
    change (p.avg 0 (fun t => width t^2))^1 = _
    rw [pow_one,Profile.avg,hmass,hh]
    change (∫ t in L.axis, width t * width t^2) / 2 = _
    rw [moments.2.2]; norm_num
  rw [hmass,hpot,hm,hd,mul_zero,exp_zero] at he
  exact he.trans (by congr 1; norm_num)

/-- The relative curvature condition with threshold one is insufficient. -/
theorem threshold_one :
    BoxData L 0 f ∧ Compatible L f m ∧ Controlled 1 L f m ∧
    G Z = 0 ∧ G Z₀ = log (16/15) ∧ G Z < G Z₀ / 2 := by
  refine ⟨data,compatible,controlled,zero,centered,?_⟩
  rw [zero,centered]
  exact half_pos (Real.log_pos (by norm_num))

end Fibers.Threshold
