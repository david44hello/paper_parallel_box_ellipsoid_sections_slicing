-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendVaryMoment

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendBounds
open BendCenter
variable {n : ℕ} (d : Data n)

/-- Fraction of mass on the sloping part. -/
def θ := d.P / d.p

theorem θ_pos : 0 < θ d := div_pos d.P_pos d.p_pos

theorem θ_mul_p : θ d * d.p = d.P := div_mul_cancel₀ _ d.p_pos.ne'

theorem θ_le_one : θ d ≤ 1 :=
  (div_le_one d.p_pos).mpr (by linarith only [d.p_eq, d.ht])

theorem θ_lt_one (ht : 0 < d.t) : θ d < 1 :=
  (div_lt_one d.p_pos).mpr (by linarith only [d.p_eq, ht])

theorem one_sub_θ : 1 - θ d = d.t / d.p := by
  apply (eq_div_iff d.p_pos.ne').mpr
  linarith only [θ_mul_p d, d.p_eq]

theorem p_S : d.p * d.S = d.S₀ := by
  rw [Data.S, d.p_avg]
  simpa [Data.S₀] using d.raw_z (fun _ => 1) continuous_const

theorem T_pos : 0 < d.T :=
  pos_of_mul_pos_right (d.p_T.symm ▸ d.T₀_pos : 0 < d.p*d.T) d.p_pos.le

theorem S_le_half : d.S ≤ 1/2 := BendVary.S_half d
theorem T_le_S : d.T ≤ d.S := (BendVary.T_lt_S d).le
theorem S_sq_lt_T : d.S^2 < d.T := sub_pos.mp (BendVary.variance_pos d)

/-! Integration by parts against a product of widths. The derivative is
expanded with one factor erased, so all formulas hold at the right endpoint. -/

private def density (s : Finset (Fin n)) (z : ℝ) := ∏ i ∈ s, (1 - d.b i * z)

private def loss (s : Finset (Fin n)) (z : ℝ) :=
  ∑ i ∈ s, d.b i * density d (s.erase i) z

private theorem width_nonneg (i : Fin n) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ 1 - d.b i * z :=
  sub_nonneg.mpr ((mul_le_of_le_one_left hz.1 (d.hb i).2).trans hz.2)

private theorem density_nonneg (s : Finset (Fin n)) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ density d s z :=
  Finset.prod_nonneg fun i _ => width_nonneg d i hz

private theorem loss_nonneg (s : Finset (Fin n)) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ loss d s z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (d.hb i).1 (density_nonneg d _ hz)

private theorem factor (i : Fin n) (z : ℝ) :
    d.h₀ z = (1 - d.b i * z) * density d (Finset.univ.erase i) z :=
  (Finset.mul_prod_erase _ (fun j => 1 - d.b j * z) (Finset.mem_univ i)).symm

private theorem density_deriv (s : Finset (Fin n)) (z : ℝ) :
    HasDerivAt (density d s) (-loss d s z) z := by
  have h (i : Fin n) (_ : i ∈ s) : HasDerivAt (fun x => 1 - d.b i * x) (-d.b i) z := by
    simpa using ((hasDerivAt_id' z).const_mul (d.b i)).const_sub 1
  unfold loss density
  simpa only [smul_eq_mul, mul_neg, neg_mul, Finset.sum_neg_distrib, mul_comm]
    using HasDerivAt.fun_finsetProd (f := fun i x => 1 - d.b i * x) h

private theorem parts (s : Finset (Fin n)) {F f : ℝ → ℝ}
    (hF : ∀ z, HasDerivAt F (f z) z) (hf : Continuous f) (h0 : F 0 = 0) :
    (∫ z in (0:ℝ)..1, f z * density d s z) =
      F 1 * density d s 1 + ∫ z in (0:ℝ)..1, F z * loss d s z := by
  have hl : Continuous (fun z => -loss d s z) := by unfold loss density; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ => hF z) (fun z _ => density_deriv d s z)
    (hf.intervalIntegrable 0 1) (hl.intervalIntegrable _ _)
  simp only [h0, zero_mul, sub_zero, mul_neg, intervalIntegral.integral_neg] at h
  linarith only [h]

private theorem parts_nonneg (s : Finset (Fin n)) {F f : ℝ → ℝ}
    (hF : ∀ z, HasDerivAt F (f z) z) (hf : Continuous f) (h0 : F 0 = 0)
    (h : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ F z) :
    0 ≤ ∫ z in (0:ℝ)..1, f z * density d s z := by
  rw [parts d s hF hf h0]
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact add_nonneg (mul_nonneg (h 1 h1) (density_nonneg d s h1))
    (intervalIntegral.integral_nonneg zero_le_one fun z hz =>
      mul_nonneg (h z hz) (loss_nonneg d s hz))

/-- The paper's P times uᵢ, with the width cancelled before integrating. -/
def u₀ (i : Fin n) := ∫ z in (0:ℝ)..1,
  z * (d.b i * ∏ j ∈ Finset.univ.erase i, (1 - d.b j * z))

/-- Cancellation is valid on the open interval also when bᵢ = 1. -/
theorem u₀_eq_integral (i : Fin n) :
    u₀ d i = ∫ z in (0:ℝ)..1, d.b i * z / (1 - d.b i * z) * d.h₀ z := by
  unfold u₀
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro z hz
  have hw : 0 < 1 - d.b i * z :=
    sub_pos.mpr ((mul_le_of_le_one_left hz.1.le (d.hb i).2).trans_lt hz.2)
  dsimp only
  rw [factor d i z, ← mul_assoc (d.b i * z / (1 - d.b i * z)), div_mul_cancel₀ _ hw.ne']
  unfold density
  ring

theorem u₀_nonneg (i : Fin n) : 0 ≤ u₀ d i :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hz =>
    mul_nonneg hz.1 (mul_nonneg (d.hb i).1 (density_nonneg d _ hz))

theorem sum_u₀_eq : ∑ i, u₀ d i = d.P - d.h₀ 1 := by
  have h := parts d Finset.univ (F := fun z => z) (f := fun _ => 1)
    hasDerivAt_id' continuous_const rfl
  simp only [one_mul, loss, Finset.mul_sum] at h
  rw [intervalIntegral.integral_finsetSum
    (f := fun i z => z * (d.b i * density d (Finset.univ.erase i) z))
    (by intro i _; apply Continuous.intervalIntegrable; unfold density; fun_prop)] at h
  change d.P = d.h₀ 1 + ∑ i, u₀ d i at h
  linarith only [h]

theorem sum_u₀_le : ∑ i, u₀ d i ≤ d.P := by
  rw [sum_u₀_eq]
  exact sub_le_self _ (d.h₀_nonneg ⟨zero_le_one, le_rfl⟩)

theorem u₀_le (i : Fin n) : u₀ d i ≤ d.P :=
  (Finset.single_le_sum (fun j _ => u₀_nonneg d j) (Finset.mem_univ i)).trans (sum_u₀_le d)

/-- The primitive of 2a³-a, for a = 1-bz, is z a² (1-bz/2). Its
nonnegativity survives integration by parts against the other factors. -/
theorem P_le_two_C (i : Fin n) : d.P ≤ 2 * d.C i := by
  let F := fun z : ℝ => z * (1 - d.b i * z)^2 * (1 - d.b i * z / 2)
  let f := fun z : ℝ => 2 * (1 - d.b i * z)^3 - (1 - d.b i * z)
  have hF (z : ℝ) : HasDerivAt F (f z) z := by
    have hb := (hasDerivAt_id' z).const_mul (d.b i)
    convert ((hasDerivAt_id' z).fun_mul ((hb.const_sub 1).fun_pow 2)).fun_mul
      ((hb.div_const 2).const_sub 1) using 1
    dsimp [f]
    ring
  have h := parts_nonneg d (Finset.univ.erase i) hF (by unfold f; fun_prop)
    (by simp [F]) (by
      intro z hz
      exact mul_nonneg (mul_nonneg hz.1 (sq_nonneg _)) (by linarith [width_nonneg d i hz]))
  have he (z : ℝ) : f z * density d (Finset.univ.erase i) z =
      2 * ((1 - d.b i * z)^2 * d.h₀ z) - d.h₀ z := by
    rw [factor d i]
    unfold f
    ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (d.cont_h₀.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h
  exact sub_nonneg.mp h

theorem half_le_A (i : Fin n) : 1 / 2 ≤ d.A i := by
  apply (mul_le_mul_iff_right₀ d.p_pos).mp
  rw [d.p_A, d.p_eq]
  linarith only [P_le_two_C d i, d.ht]

/-- The pointwise inequality 4w(1-w) ≤ 1 for w = bᵢz suffices here. -/
theorem four_sq_mul_T₀_le (i : Fin n) : 4 * d.b i ^ 2 * d.T₀ ≤ u₀ d i := by
  unfold Data.T₀ u₀
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro z hz
  rw [factor d i z]
  change _ ≤ z * (d.b i * density d (Finset.univ.erase i) z)
  have h := mul_nonneg (mul_nonneg (d.hb i).1 hz.1)
    (mul_nonneg (sq_nonneg (1 - 2 * d.b i * z))
      (density_nonneg d (Finset.univ.erase i) hz))
  linarith only [h]

theorem T_mul_B_le : d.T * d.B d.b ≤ θ d / 2 := by
  apply (mul_le_mul_iff_right₀ (mul_pos two_pos d.p_pos)).mp
  calc
    _ = ∑ i, 2 * d.T₀ * (d.b i ^ 2 / d.A i) := by
      rw [Data.B, ← Finset.mul_sum, ← d.p_T]
      ring
    _ ≤ ∑ i, u₀ d i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_div_assoc, div_le_iff₀ (d.A_pos i)]
      linarith only [four_sq_mul_T₀_le d i,
        mul_le_mul_of_nonneg_left (half_le_A d i) (u₀_nonneg d i)]
    _ ≤ d.P := sum_u₀_le d
    _ = _ := by linarith only [θ_mul_p d]

private theorem mass_erase (i : Fin n) :
    (∫ z in (0:ℝ)..1, density d (Finset.univ.erase i) z) = d.P + u₀ d i := by
  unfold Data.P u₀
  rw [← intervalIntegral.integral_add (d.cont_h₀.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [factor d i z]
  unfold density
  ring

/-- Tangent inequality for the cube, integrated against the density with
one width erased. This includes the flat part of mass t at width 1. -/
private theorem cube_tangent (i : Fin n) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ r^3 * (d.p * d.A i) + 2*d.p^3 * (d.p + u₀ d i) - 3*d.p^2*r*d.p := by
  have hp := d.p_pos
  have h : 0 ≤ ∫ z in (0:ℝ)..1,
      r^3 * ((1 - d.b i * z)^2 * d.h₀ z) +
        2*d.p^3 * density d (Finset.univ.erase i) z - 3*d.p^2*r * d.h₀ z := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro z hz
    rw [factor d i z]
    have ha := width_nonneg d i hz
    convert mul_nonneg (mul_nonneg (sq_nonneg (r * (1 - d.b i * z) - d.p))
      (show 0 ≤ r * (1 - d.b i * z) + 2*d.p by positivity))
      (density_nonneg d (Finset.univ.erase i) hz) using 1
    ring
  rw [intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; unfold density; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, mass_erase] at h
  change 0 ≤ r^3 * d.C i + 2*d.p^3 * (d.P + u₀ d i) - 3*d.p^2*r*d.P at h
  have ht := mul_nonneg d.ht (mul_nonneg (sq_nonneg (r-d.p))
    (show 0 ≤ r + 2*d.p by positivity))
  rw [d.p_A]
  linarith only [h, ht, congrArg (fun x => 2*d.p^3*x - 3*d.p^2*r*x) d.p_eq]

theorem sq_le_mul_A (i : Fin n) : d.p^2 ≤ (d.p + u₀ d i)^2 * d.A i := by
  have hr := add_pos_of_pos_of_nonneg d.p_pos (u₀_nonneg d i)
  apply (mul_le_mul_iff_right₀ (mul_pos hr d.p_pos)).mp
  linarith only [cube_tangent d i _ hr.le]

theorem inv_A_sub_one_le (i : Fin n) : 1 / d.A i - 1 ≤ 3 * u₀ d i / d.p := by
  have hu : u₀ d i ≤ d.p := (u₀_le d i).trans (by linarith only [d.p_eq, d.ht])
  have he : (d.p + u₀ d i)^2 ≤ d.p * (d.p + 3 * u₀ d i) := by
    linarith only [mul_le_mul_of_nonneg_left hu (u₀_nonneg d i)]
  have ha := d.A_pos i
  have hp := d.p_pos
  field_simp
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [sq_le_mul_A d i, mul_le_mul_of_nonneg_right he ha.le]

theorem sum_inv_A_sub_one_le : ∑ i, (1 / d.A i - 1) ≤ 3 * θ d := by
  calc
    _ ≤ ∑ i, 3 * u₀ d i / d.p := Finset.sum_le_sum fun i _ => inv_A_sub_one_le d i
    _ = 3 * ((∑ i, u₀ d i) / d.p) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sum_u₀_le d) d.p_pos.le) (by norm_num)

/-! Conditional versions of the width bounds. Setting t = 0 keeps all
the tail integrals unchanged and removes the mass at width one. -/

theorem sum_u_tail_le : ∑ i, u₀ d i / d.P ≤ 1 := by
  rw [← Finset.sum_div]
  exact (div_le_one d.P_pos).mpr (sum_u₀_le d)

theorem half_le_A_tail (i : Fin n) : 1 / 2 ≤ d.C i / d.P := by
  apply (le_div_iff₀ d.P_pos).mpr
  linarith only [P_le_two_C d i]

/-- Weighted Jensen in cross-multiplied form. For w = bᵢz, the two factors
on the right are the integrals of w/(1-w) and w(1-w) against h₀. -/
theorem weighted_sq_le (i : Fin n) :
    (d.b i * d.S₀)^2 ≤ u₀ d i * (d.b i * d.S₀ - d.b i^2 * d.T₀) := by
  rcases (d.hb i).1.eq_or_lt with hb | hb
  · simp [← hb]
  let m := d.b i * d.S₀
  let k := m - d.b i^2 * d.T₀
  have hk : 0 < k := by
    have h : d.T₀ < d.S₀ := by
      rw [← d.p_T, ← p_S]
      exact mul_lt_mul_of_pos_left (BendVary.T_lt_S d) d.p_pos
    have h' := mul_le_of_le_one_left d.T₀_pos.le (d.hb i).2
    unfold k m
    linarith only [mul_lt_mul_of_pos_left (h'.trans_lt h) hb]
  have h : 0 ≤ ∫ z in (0:ℝ)..1,
      k^2 * (z * (d.b i * density d (Finset.univ.erase i) z)) +
      ((m^2 - 2*m*k) * d.b i) * (z * d.h₀ z) - (m^2 * d.b i^2) * (z^2 * d.h₀ z) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro z hz
    rw [factor d i z]
    convert mul_nonneg (mul_nonneg hb.le hz.1)
      (mul_nonneg (sq_nonneg (m*(1 - d.b i*z) - k))
        (density_nonneg d (Finset.univ.erase i) hz)) using 1
    ring
  rw [intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
  change 0 ≤ k^2 * u₀ d i + (m^2 - 2*m*k) * d.b i * d.S₀ - m^2 * d.b i^2 * d.T₀ at h
  apply (mul_le_mul_iff_right₀ hk).mp
  unfold k m at *
  linarith only [h]

private def tail : Data n := ⟨0, d.b, le_rfl, d.hb⟩

private theorem tail_p : (tail d).p = d.P := by
  rw [Data.p_eq]
  exact zero_add _

private theorem tail_A (i : Fin n) : (tail d).A i = d.C i / d.P := by
  apply (eq_div_iff d.P_pos.ne').mpr
  rw [mul_comm, ← tail_p, Data.p_A]
  exact zero_add _

theorem inv_A_tail_le (i : Fin n) :
    1 / (d.C i / d.P) ≤ (1 + u₀ d i / d.P)^2 := by
  rw [← tail_A]
  have h := sq_le_mul_A (tail d) i
  rw [tail_p] at h
  change d.P^2 ≤ (d.P + u₀ d i)^2 * (tail d).A i at h
  have ha := (tail d).A_pos i
  have hp := d.P_pos
  field_simp
  linarith only [h]

theorem A_mix (i : Fin n) : d.A i = 1 - θ d + θ d * (d.C i / d.P) := by
  apply mul_left_cancel₀ d.p_pos.ne'
  rw [d.p_A, one_sub_θ, θ]
  have hp := d.p_pos
  have hP := d.P_pos
  field_simp

theorem inv_A_mix_le (i : Fin n) :
    1 / d.A i - 1 ≤ θ d * (1 / (d.C i / d.P) - 1) := by
  have ha := d.A_pos i
  have hc := div_pos (d.C_pos i) d.P_pos
  have hm := A_mix d i
  generalize d.C i / d.P = c at hc hm ⊢
  field_simp
  rw [hm]
  linarith only [mul_nonneg (mul_nonneg (θ_pos d).le (sub_nonneg.mpr (θ_le_one d)))
    (sq_nonneg (1 - c))]

theorem sum_inv_A_tail_sub_one_le : ∑ i, (1 / (d.C i / d.P) - 1) ≤ 3 := by
  have h := sum_inv_A_sub_one_le (tail d)
  simp_rw [tail_A] at h
  exact h.trans (by linarith only [θ_le_one (tail d)])

theorem sum_inv_A_mix_le :
    ∑ i, (1 / d.A i - 1) ≤ θ d * ∑ i, (1 / (d.C i / d.P) - 1) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => inv_A_mix_le d i

/-! Moments of the sloping part. -/

/-- Integration by parts with the primitive z(Pz-2S₀)² expresses the
Cauchy inequality for a decreasing mixture of uniforms directly. -/
theorem four_S₀_sq_le : 4 * d.S₀^2 ≤ 3 * d.P * d.T₀ := by
  let f := fun z : ℝ => 3 * d.P^2 * z^2 - 8 * d.P * d.S₀ * z + 4 * d.S₀^2
  have hF (z : ℝ) : HasDerivAt (fun x => x * (d.P*x - 2*d.S₀)^2) (f z) z := by
    convert (hasDerivAt_id' z).fun_mul
      ((((hasDerivAt_id' z).const_mul d.P).sub_const (2*d.S₀)).fun_pow 2) using 1
    dsimp [f]
    ring
  have h := parts_nonneg d Finset.univ hF (by unfold f; fun_prop)
    (by simp) (fun z hz => mul_nonneg hz.1 (sq_nonneg _))
  change 0 ≤ ∫ z in (0:ℝ)..1, f z * d.h₀ z at h
  have he (z : ℝ) : f z * d.h₀ z = 3*d.P^2 * (z^2 * d.h₀ z) -
      8*d.P*d.S₀ * (z * d.h₀ z) + 4*d.S₀^2 * d.h₀ z := by unfold f; ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
  change 0 ≤ 3*d.P^2*d.T₀ - 8*d.P*d.S₀*d.S₀ + 4*d.S₀^2*d.P at h
  apply (mul_le_mul_iff_right₀ d.P_pos).mp
  linarith only [h]

theorem S_sq_le : d.S^2 ≤ 3 * θ d * d.T / 4 := by
  have h := four_S₀_sq_le d
  rw [← p_S, ← d.p_T, ← θ_mul_p] at h
  apply (mul_le_mul_iff_right₀ (pow_pos d.p_pos 2)).mp
  linarith only [h]

theorem h₀_le_one {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : d.h₀ z ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => width_nonneg d i hz)
    (fun i _ => sub_le_self _ (mul_nonneg (d.hb i).1 hz.1))

theorem P_le_one : d.P ≤ 1 := by
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (d.cont_h₀.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ hz => h₀_le_one d hz)
    _ = _ := by simp

/-- Among densities at most one of mass P on [0,1], the indicator of
[0,P] minimizes the integral of every increasing function. -/
theorem fill {f : ℝ → ℝ} (hf : Continuous f) (hm : MonotoneOn f (Icc (0:ℝ) 1)) :
    (∫ z in (0:ℝ)..d.P, f z) ≤ ∫ z in (0:ℝ)..1, f z * d.h₀ z := by
  have hP : d.P ∈ Icc (0:ℝ) 1 := ⟨d.P_pos.le, P_le_one d⟩
  let g := fun z => f z * d.h₀ z - f d.P * d.h₀ z
  have hg : Continuous g := by unfold g; fun_prop
  have hl : (∫ z in (0:ℝ)..d.P, f z - f d.P) ≤ ∫ z in (0:ℝ)..d.P, g z := by
    apply intervalIntegral.integral_mono_on hP.1
      ((hf.sub continuous_const).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans hP.2⟩
    change f z - f d.P ≤ g z
    unfold g
    rw [← sub_mul]
    linarith only [mul_nonneg (sub_nonneg.mpr (hm hz' hP hz.2))
      (sub_nonneg.mpr (h₀_le_one d hz'))]
  have hr : 0 ≤ ∫ z in d.P..1, g z := by
    apply intervalIntegral.integral_nonneg hP.2
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hP.1.trans hz.1,hz.2⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hm hP hz' hz.1) (d.h₀_nonneg hz'))
  have h := hl.trans (le_add_of_nonneg_right hr)
  rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)] at h
  unfold g at h
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul] at h
  change (∫ z in (0:ℝ)..d.P, f z) - d.P * f d.P ≤
    (∫ z in (0:ℝ)..1, f z * d.h₀ z) - f d.P * d.P at h
  linarith only [h]

theorem S_lower : θ d * d.P / 2 ≤ d.S := by
  have h := fill d (f := fun z => z) continuous_id (fun _ _ _ _ h => h)
  rw [integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  change d.P^2 / 2 ≤ d.S₀ at h
  apply (mul_le_mul_iff_right₀ d.p_pos).mp
  rw [p_S]
  linarith only [h, congrArg (fun x => x*d.P) (θ_mul_p d)]

theorem T_lower : θ d * d.P^2 / 3 ≤ d.T := by
  have h := fill d (f := fun z => z^2) (by fun_prop)
    (fun _ hx _ _ h => pow_le_pow_left₀ hx.1 h 2)
  rw [integral_pow] at h
  norm_num at h
  change d.P^3 / 3 ≤ d.T₀ at h
  apply (mul_le_mul_iff_right₀ d.p_pos).mp
  rw [d.p_T]
  linarith only [h, congrArg (fun x => x*d.P^2) (θ_mul_p d)]

/-! Strict lower bound on the Schur complement in the x coordinate.
The name d.J is already used for the unnormalized second moment. -/

theorem U_eq : d.U = d.t * d.S + d.T := by
  apply mul_left_cancel₀ d.p_pos.ne'
  rw [d.p_U, ← p_S, ← d.p_T]
  ring

theorem Q_sub_eq :
    d.Q - d.t * d.p / 3 = θ d * d.t * (d.t - d.P) / 3 + 2*d.t*d.S + d.T := by
  apply mul_left_cancel₀ d.p_pos.ne'
  rw [mul_sub, d.p_Q, Data.J, ← p_S, ← d.p_T]
  have h : d.p * (θ d * d.t * (d.t - d.P) / 3) =
      d.P * d.t * (d.t - d.P) / 3 := by
    rw [← θ_mul_p d]
    ring
  rw [mul_add, mul_add, h, d.p_eq]
  ring

theorem Q_eq :
    d.Q = d.t^2 * (1 + 2*θ d) / 3 + 2*d.t*d.S + d.T := by
  have h := θ_mul_p d
  rw [d.p_eq] at h
  have hq := Q_sub_eq d
  rw [d.p_eq] at hq
  linarith only [hq, congrArg (fun x => d.t * x) h]

/-- In the unscaled variables, the polynomial left over after the moment
bounds is 4p² - w t (5t+4P), where w = 3TB ≤ 3P/(2p). -/
private theorem remainder_pos :
    0 < 4*d.p^2 - (3*d.T*d.B d.b)*d.t*(5*d.t + 4*d.P) := by
  have hw : 3*d.T*d.B d.b ≤ 3*θ d / 2 := by linarith only [T_mul_B_le d]
  have hb : 0 ≤ 3*d.T*d.B d.b := mul_nonneg (mul_nonneg (by norm_num) (T_pos d).le)
    (d.B_nonneg d.b)
  have h₁ := mul_le_mul_of_nonneg_left
    (show 5*d.t + 4*d.P ≤ 5*d.p by linarith only [d.p_eq, d.P_pos])
    (mul_nonneg hb d.ht)
  have h₂ := mul_le_mul_of_nonneg_right hw (mul_nonneg d.ht d.p_pos.le)
  have h₃ : 4 * d.t * d.P ≤ d.p^2 := by rw [d.p_eq]; linarith only [sq_nonneg (d.t-d.P)]
  linarith only [h₁, h₂, h₃, pow_pos d.p_pos 2, congrArg (fun x => x * d.t) (θ_mul_p d)]

private theorem gap_pos :
    0 < (d.Q - d.t*d.p/3) * (1 + 3*d.T*d.B d.b) - 3*d.B d.b*d.U^2 := by
  rw [Q_sub_eq, U_eq]
  have h₁ := mul_le_mul_of_nonneg_left (S_lower d) d.ht
  have h₂ := mul_le_mul_of_nonneg_left (S_sq_le d)
    (mul_nonneg (d.B_nonneg d.b) (sq_nonneg d.t))
  have h₃ := mul_pos (θ_pos d) (remainder_pos d)
  rw [d.p_eq] at h₃
  linarith only [h₁, h₂, h₃, T_lower d]

theorem J_lower_mul :
    d.t * d.p / 3 < d.Q - 3*d.B d.b*d.U^2 / (1 + 3*d.T*d.B d.b) := by
  have hden : 0 < 1 + 3*d.T*d.B d.b := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg (by norm_num) (T_pos d).le) (d.B_nonneg d.b))
  rw [lt_sub_comm, div_lt_iff₀ hden]
  exact sub_pos.mp (gap_pos d)

theorem J_lower (ht : 0 < d.t) :
    d.t^2 / (3 * (1 - θ d)) < d.Q - 3*d.B d.b*d.U^2 / (1 + 3*d.T*d.B d.b) := by
  rw [one_sub_θ, show d.t^2 / (3 * (d.t / d.p)) = d.t * d.p / 3 by
    have hp := d.p_pos
    field_simp]
  exact J_lower_mul d

theorem J_pos : 0 < d.Q - 3*d.B d.b*d.U^2 / (1 + 3*d.T*d.B d.b) :=
  lt_of_le_of_lt (div_nonneg (mul_nonneg d.ht d.p_pos.le) (by norm_num)) (J_lower_mul d)

/-- Scalar upper bound used at the bend, before estimating the diagonal block. -/
theorem t_sq_div_J_lt (ht : 0 < d.t) :
    d.t^2 / (d.Q - 3*d.B d.b*d.U^2 / (1 + 3*d.T*d.B d.b)) < 3 * (1 - θ d) := by
  rw [div_lt_iff₀ (J_pos d), mul_comm]
  exact (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr (θ_lt_one d ht)))).mp (J_lower d ht)

end Fibers.BendBounds
