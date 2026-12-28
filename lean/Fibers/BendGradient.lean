-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientSplit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter MeasureTheory
variable {n : ℕ}

/-!
# First and split derivatives of the common-bend objective

`gradient_formulas` proves both coordinate identities for the actual F supplied
by BendFunction. Only interior stationarity is used from `Conditions`.
`endpoint_gradient` holds for arbitrary admissible data. In particular the two
identities apply on the face t = 0. There are no additional smoothness inputs.
-/

theorem gradient_formulas (d : Data n) (hc : Conditions d) : Formulas d (F d) :=
  Gradient.formulas d hc

theorem endpoint_gradient (d : Data n) :
    deriv (endpoint d) 1 = d.h₀ 1 * D d (d.t+1) / d.p :=
  Gradient.endpoint_identity d

theorem endpoint_D_zero (d : Data n) (hi : ∀ i, Interior d i)
    (he : deriv (endpoint d) 1 = 0) : D d (d.t+1) = 0 := by
  have hp : 0 < d.h₀ 1 :=
    Finset.prod_pos fun i _ => sub_pos.mpr (by simpa using (hi i).2)
  rw [endpoint_gradient, div_eq_iff d.p_pos.ne', zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hp.ne'

/-- This reduction uses the sign analysis for the
specified F at a positive maximizer with two interior indices. -/
theorem variationLaws_of_gradient
    (hs : ∀ {k : ℕ} (d : Data k), Extremal d → Conditions d → TwoInterior d → Signs d (F d)) :
    VariationLaws := by
  intro k d hd hc hi
  exact ⟨F d, gradient_formulas d hc, hs d hd hc hi⟩

theorem remaining_of_gradient
    (hs : ∀ {k : ℕ} (d : Data k), Extremal d → Conditions d → TwoInterior d → Signs d (F d)) :
    RemainingSlopes :=
  remaining_of_signs (variationLaws_of_gradient hs)

theorem bendClaim_of_gradient
    (hs : ∀ {k : ℕ} (d : Data k), Extremal d → Conditions d → TwoInterior d → Signs d (F d)) :
    Fibers.BendClaim :=
  bendClaim_of_remaining (remaining_of_gradient hs)

end Fibers.BendVary
