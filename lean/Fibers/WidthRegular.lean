-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Widths

@[expose] public section
noncomputable section
open Set Real MeasureTheory
open scoped Matrix
namespace Fibers.Scales
open Clock

variable {m d : ℕ} {L : Length} {V : ℝ → ℝ} {f : ℝ → Vec m} {dims : Fin m → ℕ}
  (h : Scales L V f dims)

include h

omit h in
private theorem half_mem {x : ℝ} (hx : x ∈ L.axis) : x/2 ∈ L.axis :=
  Length.initial hx ⟨div_nonneg (axis_nonneg hx) (by norm_num),half_le_self (axis_nonneg hx)⟩

/-- Midpoint control works even on an unbounded axis. -/
theorem density_midpoint {x : ℝ} (hx : x ∈ L.axis) :
    axialDensity V f dims x ≤ (axialDensity V f dims (x/2))^2 := by
  have hmid := h.weight.1.2 h.length hx (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,h.origin,one_div,inv_mul_eq_div] at hmid
  unfold axialDensity
  rw [mul_pow, ← Finset.prod_pow, sq (Real.exp _), ← Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (Finset.prod_le_prod₀ (fun i _ => (pow_pos (h.width_mem hx i).1 _).le) ?_)
    (Finset.prod_nonneg fun i _ => (pow_pos (h.width_mem hx i).1 _).le) (Real.exp_pos _).le
  intro i _
  have hw := (h.widths i).2.2.1.2 h.length hx
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,(h.widths i).1,one_div,inv_mul_eq_div] at hw
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (h.width_mem hx i).1.le (by
    nlinarith only [hw,sq_nonneg (f (x/2) i - 1)]) _

theorem integrable_cost {g : ℝ → ℝ} (hg : ContinuousOn g L.axis)
    (hb : ∀ x ∈ L.axis, |g x| ≤ -Real.log (axialDensity V f dims x)) :
    IntegrableOn (fun x => axialDensity V f dims x * g x) L.axis := by
  have h0 : Integrable (L.axis.indicator (axialDensity V f dims)) :=
    (integrable_indicator_iff (measurableSet_axis _)).mpr h.mass
  have hi := (h0.comp_div (by norm_num : (2:ℝ) ≠ 0)).const_mul (2:ℝ)
  refine hi.integrableOn.mono'
    ((h.density_ac.continuousOn.mul hg).aestronglyMeasurable (measurableSet_axis _)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_axis L)] with x hx
  have hp := h.density_pos hx
  rw [indicator_of_mem (half_mem hx),Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  have he : -Real.log (axialDensity V f dims x) ≤ 2 * (Real.sqrt (axialDensity V f dims x))⁻¹ := by
    have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp))
    rw [Real.log_inv,Real.log_sqrt hp.le] at ht
    linarith
  have hs := Real.sqrt_le_iff.mpr ⟨(h.density_pos (half_mem hx)).le,h.density_midpoint hx⟩
  refine (mul_le_mul_of_nonneg_left ((hb x hx).trans he) hp.le).trans ?_
  have hx' := Real.sqrt_pos.mpr hp
  calc
    _ = 2 * Real.sqrt (axialDensity V f dims x) := by
      field_simp
      nlinarith only [Real.sq_sqrt hp.le]
    _ ≤ _ := by linarith

theorem int_potential : IntegrableOn (fun x => axialDensity V f dims x * V x) L.axis := by
  refine h.integrable_cost h.potential_ac.continuousOn ?_
  intro x hx
  have he := Real.log_le_log (h.density_pos hx) (h.density_le hx)
  rw [Real.log_exp] at he
  rw [abs_of_nonneg (h.potential_nonneg hx)]
  linarith

theorem int_log_width (i : Fin m) :
    IntegrableOn (fun x => axialDensity V f dims x * Real.log (f x i)) L.axis := by
  refine h.integrable_cost ((h.width_ac i).continuousOn.log fun x hx => (h.width_mem hx i).1.ne') ?_
  intro x hx
  have hprod : axialDensity V f dims x ≤ f x i := by
    unfold axialDensity
    refine (mul_le_of_le_one_left
      (Finset.prod_nonneg fun j _ => (pow_pos (h.width_mem hx j).1 _).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.potential_nonneg hx)))).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine (mul_le_of_le_one_right (pow_pos (h.width_mem hx i).1 _).le
      (Finset.prod_le_one₀ (fun j _ => (pow_pos (h.width_mem hx j).1 _).le)
        (fun j _ => pow_le_one₀ (h.width_mem hx j).1.le (h.width_mem hx j).2))).trans ?_
    exact pow_le_of_le_one (h.width_mem hx i).1.le (h.width_mem hx i).2 (h.dimensions i).ne'
  rw [abs_of_nonpos (Real.log_nonpos (h.width_mem hx i).1.le (h.width_mem hx i).2)]
  exact neg_le_neg (Real.log_le_log (h.density_pos hx) hprod)

theorem regular (e : Fin d ≃ Σ i, Fin (dims i)) : (scaleProfile L V f dims e).Regular := by
  have hd : 0 < d := by
    let i : Fin m := ⟨0,h.factors⟩
    exact Nat.zero_lt_of_lt (e.symm ⟨i,⟨0,h.dimensions i⟩⟩).isLt
  have hM (i j : Fin d) : L.localAC
      (fun x => (scaleProfile L V f dims e).M x i j) := by
    by_cases he : i = j
    · subst j
      simp only [scaleProfile,Matrix.diagonal_apply_eq]
      exact (h.width_ac _).pow _
    simp only [scaleProfile,Matrix.diagonal_apply_ne _ he]
    exact .const _
  refine ⟨hd,h.length,fun _ hx => h.density_pos hx,?_,h.density_ac,h.potential_ac,hM,?_⟩
  · intro x hx
    exact Matrix.PosDef.diagonal fun i => pow_pos (h.width_mem hx (e i).1).1 _
  · let p := scaleProfile L V f dims e
    have ht : ContinuousOn (fun x => (p.M x).trace) L.axis :=
      continuousOn_finsetSum _ (fun i _ => (hM i i).continuousOn)
    have hi : IntegrableOn (fun x => p.h x * (p.M x).trace) L.axis := by
      have hdens : IntegrableOn p.h L.axis := h.mass
      refine (hdens.mul_const (d:ℝ)).mono'
        ((h.density_ac.continuousOn.mul ht).aestronglyMeasurable (measurableSet_axis _)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_axis L)] with x hx
      change ‖axialDensity V f dims x * (Matrix.diagonal (fun i => f x (e i).1 ^ 2)).trace‖ ≤
        axialDensity V f dims x * (d:ℝ)
      rw [Matrix.trace_diagonal, Real.norm_of_nonneg (mul_nonneg (h.density_pos hx).le
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
      apply mul_le_mul_of_nonneg_left _ (h.density_pos hx).le
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        pow_le_one₀ (h.width_mem hx (e i).1).1.le (h.width_mem hx (e i).1).2 (n := 2))
    apply ((h.mass.add h.int_potential).add hi).congr
    filter_upwards [ae_restrict_mem (measurableSet_axis L)] with x hx
    simp only [Pi.add_apply, p, scaleProfile, axialDensity, abs_of_nonneg (h.potential_nonneg hx),mul_add,mul_one]

end Fibers.Scales
