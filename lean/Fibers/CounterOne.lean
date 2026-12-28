-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.CounterBase

@[expose] public section
noncomputable section
open Real MeasureTheory Set Matrix
open scoped Matrix

namespace Fibers.Counter.First

def s (x : ℝ) := 1 - x/2

def entries (x : ℝ) : Vec 4 := fun i => if i = 0 then (s x)⁻¹ else s x

/-- The four-dimensional profile with one increasing diagonal entry. -/
def exampleM : Profile 4 :=
  ⟨.finite 2, s, fun _ => 0, fun x => diagonal (entries x)⟩

variable {x : ℝ}

theorem pos (hx : x < 2) : 0 < s x := by unfold s; linarith

theorem entry_pos (hx : x < 2) (i : Fin 4) : 0 < entries x i := by
  unfold entries
  split
  · exact inv_pos.mpr (pos hx)
  · exact pos hx

theorem regular : exampleM.Regular := by
  have hs : ContDiff ℝ 1 s := by unfold s; fun_prop
  refine ⟨by decide, show (0 : ℝ) ∈ Ico 0 2 by norm_num, fun x hx => pos hx.2,
    fun x hx => PosDef.diagonal (entry_pos hx.2), fun _ _ =>
      hs.contDiffOn.absolutelyContinuousOnInterval, fun _ _ =>
      contDiffOn_const.absolutelyContinuousOnInterval, ?_, ?_⟩
  · intro i j b hb
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le (show 0 ≤ b from hb.1)]
    by_cases hij : i = j
    · subst j
      simp only [exampleM, diagonal_apply_eq, entries]
      by_cases hi : i = 0
      · simp only [hi, ite_true]
        exact hs.contDiffOn.inv (fun t ht => (pos (ht.2.trans_lt hb.2)).ne')
      simp only [hi, ite_false]
      exact hs.contDiffOn
    simp only [exampleM, diagonal_apply_ne _ hij]
    exact contDiffOn_const
  · change IntegrableOn (fun t => s t * (1 + |(0:ℝ)| + (diagonal (entries t)).trace))
      (Ico 0 2)
    have he : EqOn (fun t => s t * (1 + |(0:ℝ)| + (diagonal (entries t)).trace))
        (fun t => s t + 1 + 3 * s t ^ 2) (Ico 0 2) := by
      intro t ht
      have hp := pos ht.2
      norm_num [trace_diagonal, Fin.sum_univ_four, entries]
      field_simp
      ring
    rw [integrableOn_congr_fun he measurableSet_Ico]
    exact (show Continuous (fun t => s t + 1 + 3 * s t ^ 2) by
      unfold s; fun_prop).integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem ds (x : ℝ) : HasDerivAt s (-1/2) x := by
  rw [neg_div]
  exact ((hasDerivAt_id' x).div_const 2).const_sub 1

theorem mass (hx : x < 2) : exampleM.mass x = s x ^ 2 := by
  apply tail_integral (F := fun t => s t ^ 2) (g := s) hx
  · unfold s; fun_prop
  · unfold s; fun_prop
  · norm_num [s]
  intro t _
  convert (ds t).pow 2 using 1
  norm_num
  ring

theorem speed (hx : x < 2) : exampleM.z x = s x := by
  rw [Profile.z, mass hx]
  change s x ^ 2 / s x = s x
  field_simp [(pos hx).ne']

theorem rate (hx : x < 2) : exampleM.a x = 1/2 := by
  rw [Profile.a, speed hx]
  change -(s x * deriv (fun t => log (s t)) x) = 1/2
  rw [((ds x).log (pos hx).ne').deriv]
  field_simp [(pos hx).ne']

def slopes : Vec 4 := fun i => if i = 0 then -1/4 else 1/4

theorem slope (hx : x < 2) :
    (frame exampleM x)ᵀ * exampleM.M x * frame exampleM x = 1 ∧
    Tangent.B exampleM x (frame exampleM x) = diagonal slopes ∧ exampleM.slopeSq x = 1/4 := by
  have hd (i : Fin 4) :
      exampleM.z x * deriv (fun t => entries t i) x = -2 * entries x i * slopes i := by
    have hp := pos hx
    rw [speed hx]
    by_cases hi : i = 0
    · simp only [entries, hi, ite_true, slopes]
      rw [show deriv (fun t => (s t)⁻¹) x = _ from ((ds x).inv hp.ne').deriv]
      field_simp
      ring
    simp only [entries, hi, ite_false, slopes, (ds x).deriv]
    ring
  obtain ⟨hn,hB,hs⟩ := rates (p := exampleM) (fun _ => rfl) (entry_pos hx) hd
  refine ⟨hn,hB,?_⟩
  rw [hs]
  norm_num [Fin.sum_univ_four, slopes]

theorem det (hx : x < 2) : (exampleM.M x).det = s x ^ 2 := by
  have hp := pos hx
  norm_num [exampleM, det_diagonal, Fin.prod_univ_four, entries]
  field_simp

theorem zero_V (x : ℝ) : exampleM.avg x exampleM.V = 0 := by
  simp [Profile.avg, exampleM]

theorem defects (hx : x < 2) : exampleM.D x = 0 ∧ exampleM.Dstar x = 0 := by
  rw [Profile.D, Profile.Dstar, zero_V, det hx, Real.log_pow]
  change 2 * log (s x) + 2 * 0 - (↑(2 : ℕ) * log (s x)) = 0 ∧
    2 * log (s x) + 2 * 0 - (↑(2 : ℕ) * log (s x)) = 0
  norm_num

theorem second : 3 * exampleM.avg 0 (fun t => t ^ 2) = 2 := by
  have hint : (∫ t in Ico (0 : ℝ) 2, s t * t ^ 2) = 2/3 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
    have he : ∀ t : ℝ, s t * t ^ 2 = t ^ 2 - t ^ 3 / 2 := by intro t; unfold s; ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div,
      integral_pow, integral_pow]
    norm_num
  rw [Profile.avg, mass (by norm_num)]
  change 3 * ((∫ t in Ico (0 : ℝ) 2, s t * t ^ 2) / s 0 ^ 2) = 2
  rw [hint]
  norm_num [s]

theorem square_tail (hx : x < 2) :
    (∫ t in Ico x 2, s t * s t) = 2 / 3 * s x ^ 3 := by
  apply tail_integral (F := fun t => 2 / 3 * s t ^ 3) hx
  · unfold s; fun_prop
  · unfold s; fun_prop
  · norm_num [s]
  intro t _
  convert ((ds t).pow 3).const_mul (2 / 3) using 1
  norm_num
  ring

theorem inverse_tail (hx : x < 2) :
    (∫ t in Ico x 2, s t * (s t)⁻¹) = 2 - x := by
  have he : EqOn (fun t => s t * (s t)⁻¹) (fun _ => 1) (Ico x 2) :=
    fun _ ht => mul_inv_cancel₀ (pos ht.2).ne'
  rw [setIntegral_congr_fun measurableSet_Ico he, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const]
  simp

theorem tail_matrix (hx : x < 2) :
    exampleM.A x = diagonal fun i => if i = 0 then 2 / s x else 2 / 3 * s x := by
  rw [average (p := exampleM) (m := entries) (fun _ => rfl)]
  congr 1
  funext i
  rw [Profile.avg, mass hx]
  have hp := pos hx
  change (∫ t in Ico x 2, s t * entries t i) / s x ^ 2 = _
  by_cases hi : i = 0
  · simp only [entries, hi, ite_true, inverse_tail hx]
    field_simp
    unfold s
    ring
  simp only [entries, hi, ite_false, square_tail hx]
  field_simp

theorem no_comparison (hx : x < 2) : ¬ (exampleM.M x - exampleM.A x).PosSemidef := by
  intro h
  have he := h.diag_nonneg (i := 0)
  rw [tail_matrix hx, Matrix.sub_apply] at he
  simp only [exampleM, diagonal_apply_eq, entries, ite_true] at he
  have hp := pos hx
  field_simp at he
  linarith

theorem det_average : (exampleM.A 0).det = 16/27 := by
  rw [tail_matrix (by norm_num), det_diagonal, Fin.prod_univ_four]
  norm_num [s]

theorem values : exampleM.lhs = 32/27 ∧ exampleM.rhs = 1 := by
  rw [Profile.lhs, second, det_average, Profile.rhs, mass (by norm_num), zero_V]
  norm_num [s]

end Fibers.Counter.First
