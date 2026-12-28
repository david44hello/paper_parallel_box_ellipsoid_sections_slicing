-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Profile

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

noncomputable section
namespace Fibers.Profile

def flat (d : ℕ) : Profile d where
  L := .finite 1
  h := fun _ => 1
  V := fun _ => 0
  M := fun _ => 1

variable {d : ℕ}

private theorem constant_ac (c : ℝ) (L : Length) : L.localAC (fun _ => c) := by
  intro b _
  exact (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem flat_regular (hd : 0 < d) : (flat d).Regular := by
  refine ⟨hd, ?_, fun _ _ => zero_lt_one, fun _ _ => Matrix.PosDef.one,
    constant_ac 1 _, constant_ac 0 _, fun i j => constant_ac ((1 : Mat d) i j) _, ?_⟩
  · exact ⟨le_rfl, zero_lt_one⟩
  · change IntegrableOn (fun _ => (1 : ℝ) * (1 + |(0 : ℝ)| + (1 : Mat d).trace)) (Ico (0:ℝ) 1)
    exact integrableOn_const (by simp [Real.volume_Ico])

theorem flat_mass (x : ℝ) (hx : x < 1) : (flat d).mass x = 1-x := by
  simp [mass, flat, Length.tail, Real.volume_Ico,
    Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le)]

theorem flat_A (x : ℝ) (hx : x < 1) : (flat d).A x = 1 := by
  ext i j
  simp only [A, Matrix.of_apply, avg, flat_mass x hx]
  simp [flat, Length.tail, Real.volume_Ico, Measure.real,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le)]
  field_simp [sub_pos.mpr hx]

theorem flat_conditions (d : ℕ) : (flat d).Conditions := by
  constructor
  · intro x hx
    rw [flat_A x hx.2]
    change ((1 : Mat d) - 1).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  · intro x _
    simp [D, flat]
  · intro x _
    simp [Dstar, avg, flat]
  · filter_upwards with x
    have hm : (flat d).dotM x = 0 := by
      ext i j
      simp [dotM, flat]
    unfold slopeSq
    rw [hm]
    simp [a, flat]

theorem flat_comparison (d : ℕ) : (flat d).Comparison := by
  have hv : (flat d).avg 0 (flat d).V = 0 := by simp [avg, flat]
  have hmass := flat_mass (d := d) 0 zero_lt_one
  have hq : (flat d).avg 0 (fun t => t^2) = 1/3 := by
    rw [avg, hmass]
    change (∫ t in Ico (0 : ℝ) 1, 1 * t^2) / (1 - 0) = 1 / 3
    simp only [one_mul, sub_zero, div_one]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have heq : (flat d).lhs = (flat d).rhs := by
    rw [lhs, rhs, hq, flat_A 0 zero_lt_one, Matrix.det_one, hmass, hv]
    norm_num
  refine ⟨?_, heq.le, iff_of_true heq ?_⟩
  · exact (show Continuous (fun t : ℝ => 1 * t^2) by fun_prop).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · exact ⟨1, rfl, fun _ _ => rfl, fun x _ => by simp [D, flat], Or.inl (fun _ _ => rfl)⟩

theorem flat_witness (hd : 0 < d) :
    ∃ p : Profile d, p.Regular ∧ p.Conditions ∧ p.Comparison ∧ p.lhs = 1 := by
  refine ⟨flat d, flat_regular hd, flat_conditions d, flat_comparison d, ?_⟩
  have hg := (flat_comparison d).2.2.mpr
    ⟨1, rfl, fun _ _ => rfl, fun x _ => by simp [D, flat], Or.inl (fun _ _ => rfl)⟩
  rw [hg, rhs, flat_mass 0 zero_lt_one]
  simp [avg, flat]

end Fibers.Profile
