-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Affine

@[expose] public section
open MeasureTheory Set Real
open scoped BigOperators Matrix

noncomputable section
namespace Fibers
open scoped Classical

namespace Profile
variable {d : ℕ} (p : Profile d)

theorem radial_of_conditions (comparison : ProfileClaim)
    (conditions : ∀ (n : ℕ) (f : Profile n), f.Regular → f.Radial → f.Conditions) :
    RadialClaim := by
  intro n f hf hr
  have hc := conditions n f hf hr
  exact ⟨hc, comparison n f hf hc⟩

theorem D_eq_zero (reg : p.Regular) (rad : p.Radial) {x : ℝ} (hx : x ∈ p.L.axis) :
    p.D x = 0 := by
  have hdet := (reg.matrix x hx).det_pos
  unfold D
  rw [rad.density x hx, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 hdet).ne',
    Real.log_exp, Real.log_sqrt hdet.le]
  ring

end Profile
end Fibers
