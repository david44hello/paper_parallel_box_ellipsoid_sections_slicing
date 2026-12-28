-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.ProfileFlow
public import Fibers.SpectralGrowth

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped Matrix

namespace Fibers.Profile
open Clock

variable {d : ℕ} {p : Profile d} (reg : p.Regular) (cond : p.Conditions)
include reg cond

theorem regular_survival : p.tailData.Regular :=
  tail_regular_of_half reg cond (fun _ ht => A_posDef reg (clock_mem reg ht))
    (fun _ ht => Spectral.half_matrix reg cond (integrableOn_h_mul_entry reg) ht)

/-- Theorem 2.1, inequality on the original interval, including infinite endpoints. -/
theorem inequality :
    IntegrableOn (fun t => p.h t * t ^ 2) p.L.axis ∧ p.lhs ≤ p.rhs :=
  ⟨profile_second_moment reg cond,
    (sign_iff reg (A_posDef reg reg.interval).det_pos).1.mpr
      (regular_survival reg cond).comparison⟩

theorem equality_data (he : p.lhs = p.rhs) :
    (∀ x ∈ p.L.axis, p.V x = p.V 0 ∧ p.D x = 0) ∧
    ((∀ x ∈ p.L.axis, p.A x = p.M x) ∨
      ∃ (B : Mat d) (i : Fin d), Bᵀ * p.M 0 * B = 1 ∧
        Bᵀ * p.A 0 * B = Matrix.diagonal (fun j => if j = i then 1/2 else 1)) := by
  have he' := (sign_iff reg (A_posDef reg reg.interval).det_pos).2.mp he
  obtain ⟨hc,heq⟩ := (regular_survival reg cond).rigidity he'
  constructor
  · intro x hx
    have hv := hc _ (logSurvival_nonneg reg hx)
    simp only [tailData, Function.comp_apply, clock_logSurvival reg hx, clock_zero reg] at hv
    exact ⟨hv.1, sub_eq_zero.mpr hv.2.symm⟩
  · rcases heq with h | h
    · left
      intro x hx
      simpa only [tailData, Function.comp_apply, clock_logSurvival reg hx] using
        h _ (logSurvival_nonneg reg hx)
    · right
      simpa only [tailData, Function.comp_apply, clock_zero reg] using h 0 le_rfl

end Fibers.Profile
