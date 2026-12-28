-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.CounterBase

@[expose] public section
noncomputable section
open Real MeasureTheory Set Matrix
open scoped Matrix

namespace Fibers.Counter.Second

def u (x : ℝ) := 1 - x
def h (x : ℝ) := u x ^ (1/4 : ℝ)
def V (x : ℝ) := 1/4 * log (u x)

/-- Scalar profile with a decreasing, unbounded potential. -/
def exampleV : Profile 1 :=
  ⟨.finite 1, h, V, fun x => diagonal (fun _ => u x)⟩

variable {x : ℝ}

theorem pos (hx : x < 1) : 0 < u x := sub_pos.mpr hx

theorem hpos (hx : x < 1) : 0 < h x := rpow_pos_of_pos (pos hx) _

theorem log_h (hx : x < 1) : log (h x) = V x := Real.log_rpow (pos hx) _

theorem smooth_u : ContDiff ℝ 1 u := by unfold u; fun_prop

theorem smooth_V (hx : x < 1) : ContDiffOn ℝ 1 V (Icc 0 x) :=
  contDiffOn_const.mul (smooth_u.contDiffOn.log fun _ ht => (pos (ht.2.trans_lt hx)).ne')

theorem cont_h : Continuous h :=
  smooth_u.continuous.rpow_const (fun _ => Or.inr (by norm_num))

theorem cont_hlog : Continuous (fun t => h t * log (h t)) :=
  Real.continuous_mul_log.comp cont_h

theorem regular : exampleV.Regular := by
  refine ⟨by decide, show (0:ℝ) ∈ Ico 0 1 by norm_num, fun x hx => hpos hx.2,
    fun x hx => PosDef.diagonal (fun _ => pos hx.2), ?_, ?_, ?_, ?_⟩
  · intro b hb
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le (show 0 ≤ b from hb.1)]
    apply (smooth_V hb.2).exp.congr
    intro t ht
    have ht' := ht.2.trans_lt hb.2
    change h t = exp (V t)
    rw [← log_h ht', Real.exp_log (hpos ht')]
  · intro b hb
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le (show 0 ≤ b from hb.1)]
    exact smooth_V hb.2
  · intro i j b _
    have he : i = j := Subsingleton.elim _ _
    subst j
    simp only [exampleV, diagonal_apply_eq]
    exact smooth_u.contDiffOn.absolutelyContinuousOnInterval
  · change IntegrableOn (fun t => h t * (1 + |V t| +
      (diagonal (fun _ : Fin 1 => u t)).trace)) (Ico 0 1)
    have he : EqOn (fun t => h t * (1 + |V t| + (diagonal (fun _ : Fin 1 => u t)).trace))
        (fun t => h t + |h t * log (h t)| + h t * u t) (Ico 0 1) := by
      intro t ht
      simp only [trace_diagonal, Fin.sum_univ_one, log_h ht.2, abs_mul,
        abs_of_pos (hpos ht.2)]
      ring
    rw [integrableOn_congr_fun he measurableSet_Ico]
    exact ((cont_h.add cont_hlog.abs).add
      (cont_h.mul smooth_u.continuous)).integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem du (x : ℝ) : HasDerivAt u (-1) x := (hasDerivAt_id' x).const_sub 1

theorem dh (hx : x < 1) : HasDerivAt h (-h x / (4 * u x)) x := by
  have hd := (du x).rpow_const (p := 1/4) (Or.inl (pos hx).ne')
  have hp := pos hx
  have he : -h x / (4 * u x) = -1 * (1/4) * u x ^ ((1/4 : ℝ) - 1) := by
    unfold h
    rw [Real.rpow_sub hp, Real.rpow_one]
    ring
  rw [he]
  exact hd

/-- Weighted power moments of the remaining distance to the endpoint. -/
theorem power_tail (hx : x < 1) (k : ℕ) :
    (∫ t in Ico x 1, h t * u t ^ k) = 4 / (5 + 4 * k) * h x * u x ^ (k+1) := by
  let c : ℝ := 4 / (5 + 4 * k)
  apply tail_integral (F := fun t => c * h t * u t ^ (k+1)) hx
  · exact (continuous_const.mul cont_h).mul (smooth_u.continuous.pow _)
  · exact cont_h.mul (smooth_u.continuous.pow _)
  · simp [u]
  intro t ht
  have hp := pos ht
  convert ((dh ht).const_mul c).mul ((du t).pow (k+1)) using 1
  simp only [Pi.pow_apply]
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  unfold c
  field_simp
  ring

theorem mass (hx : x < 1) : exampleV.mass x = 4/5 * h x * u x := by
  change (∫ t in Ico x 1, h t) = _
  simpa using power_tail hx 0

theorem speed (hx : x < 1) : exampleV.z x = 4/5 * u x := by
  have hh := hpos hx
  rw [Profile.z, mass hx]
  change 4/5 * h x * u x / h x = _
  field_simp

theorem rate (hx : x < 1) : exampleV.a x = 1/5 := by
  have hp := pos hx
  have hh := hpos hx
  rw [Profile.a, speed hx]
  change -(4/5 * u x * deriv (fun t => log (h t)) x) = 1/5
  rw [((dh hx).log hh.ne').deriv]
  field_simp

theorem slope (hx : x < 1) :
    (frame exampleV x)ᵀ * exampleV.M x * frame exampleV x = 1 ∧
    Tangent.B exampleV x (frame exampleV x) = diagonal (fun _ => 2/5) ∧
    exampleV.slopeSq x = 4/25 := by
  have hd : exampleV.z x * deriv u x = -2 * u x * (2/5) := by
    rw [speed hx, (du x).deriv]
    ring
  obtain ⟨hn,hB,hs⟩ := rates (p := exampleV) (m := fun t _ => u t) (b := fun _ => 2/5)
    (fun _ => rfl) (fun _ => pos hx) (fun _ => hd)
  refine ⟨hn,hB,?_⟩
  rw [hs]
  norm_num

theorem tail_matrix (hx : x < 1) :
    exampleV.A x = diagonal fun _ => 5/9 * u x := by
  rw [average (p := exampleV) (m := fun t _ => u t) (fun _ => rfl)]
  congr 1
  funext i
  rw [Profile.avg, mass hx]
  change (∫ t in Ico x 1, h t * u t) / _ = _
  have h1 := power_tail hx 1
  norm_num at h1
  rw [h1]
  have hh := hpos hx
  have hp := pos hx
  field_simp

theorem comparison (hx : x < 1) : (exampleV.M x - exampleV.A x).PosSemidef := by
  rw [tail_matrix hx]
  change (diagonal (fun _ : Fin 1 => u x) - _).PosSemidef
  rw [diagonal_sub]
  refine PosSemidef.diagonal fun _ => ?_
  change 0 ≤ u x - 5/9 * u x
  linarith [pos hx]

theorem det_average : (exampleV.A 0).det = 5/9 := by
  rw [tail_matrix (by norm_num), det_diagonal, Fin.prod_univ_one]
  norm_num [u]

theorem second : exampleV.avg 0 (fun t => t ^ 2) = 32/117 := by
  have hi (k : ℕ) : IntegrableOn (fun t => h t * u t ^ k) (Ico (0:ℝ) 1) :=
    (cont_h.mul (smooth_u.continuous.pow k)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he : ∀ t : ℝ, h t * t ^ 2 =
      h t * u t ^ 0 - 2 * (h t * u t ^ 1) + h t * u t ^ 2 := by
    intro t
    unfold u
    ring
  rw [Profile.avg, mass (by norm_num)]
  change (∫ t in Ico (0:ℝ) 1, h t * t ^ 2) / _ = _
  simp_rw [he]
  have hsub : IntegrableOn (fun t => h t * u t ^ 0 - 2 * (h t * u t ^ 1))
      (Ico (0:ℝ) 1) := (hi 0).sub ((hi 1).const_mul 2)
  rw [integral_add hsub (hi 2),
    integral_sub (hi 0) ((hi 1).const_mul 2), integral_const_mul, power_tail (by norm_num) 0,
    power_tail (by norm_num) 1, power_tail (by norm_num) 2]
  norm_num [h, u]

/-- The continuous product h log h allows integration across the singular
endpoint, even though V itself has no finite limiting value there. -/
theorem entropy_tail (hx : x < 1) :
    (∫ t in Ico x 1, h t * V t) = 4/5 * (h x * log (h x) - h x / 5) * u x := by
  have he : EqOn (fun t => h t * V t) (fun t => h t * log (h t)) (Ico x 1) :=
    fun _ ht => congrArg (h _ * ·) (log_h ht.2).symm
  rw [setIntegral_congr_fun measurableSet_Ico he]
  apply tail_integral (F := fun t => 4/5 * (h t * log (h t) - h t / 5) * u t) hx
  · exact (continuous_const.mul (cont_hlog.sub (cont_h.div_const 5))).mul smooth_u.continuous
  · exact cont_hlog
  · simp [u]
  intro t ht
  have hp := pos ht
  have hh := hpos ht
  have d := dh ht
  convert (((d.mul (d.log hh.ne')).sub (d.div_const 5)).const_mul (4/5)).mul (du t) using 1
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem average_V (hx : x < 1) : exampleV.avg x exampleV.V = V x - 1/5 := by
  rw [Profile.avg, mass hx]
  change (∫ t in Ico x 1, h t * V t) / _ = _
  rw [entropy_tail hx, log_h hx]
  have hp := pos hx
  have hh := hpos hx
  field_simp

theorem defects (hx : x < 1) : exampleV.D x = 0 ∧ exampleV.Dstar x = -2/5 := by
  rw [Profile.D, Profile.Dstar, average_V hx]
  simp only [exampleV, det_diagonal, Fin.prod_univ_one, log_h hx, V]
  constructor <;> ring

theorem values : exampleV.lhs = 160/351 ∧ exampleV.rhs = (16/25) * exp (-2/5) := by
  rw [Profile.lhs, second, det_average, Profile.rhs, mass (by norm_num), average_V (by norm_num)]
  norm_num [h, u, V]

theorem strict : exampleV.rhs < exampleV.lhs := by
  have hlow : (36:ℝ)/25 ≤ exp (2/5) := by
    rw [show (2:ℝ)/5 = 1/5 + 1/5 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp ((1:ℝ)/5)]
  rw [values.1, values.2, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _)]
  linarith

end Fibers.Counter.Second
