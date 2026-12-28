-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendVarySplit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

/-!
# Common-bend variation

* `unit_R_lt` identifies the all-unit objective with the scalar unit calculation.
* `exists_max_of_gt` uses the compact chart u = 1/(1+t). `extremal_of_ge` also
  handles equality, allowing a drop in dimension only for strict improvements.
* `conditions_of_max` proves all four variation tests on the extended log objective.
* `remaining_of_exclusion` is the reduction with the two-interior exclusion as input.
  `remaining_of_signs` proves that exclusion given the derivative identities and
  the sign information on F. Both statements include the face t = 0.
-/

/-- The one remaining exclusion, restricted to actual positive maximizers.
The two indices may carry the same slope. -/
def Exclusion : Prop :=
  ∀ {k : ℕ} (d : Data k), Extremal d → Conditions d → ¬ TwoInterior d

theorem remaining_of_exclusion (h : Exclusion) : RemainingSlopes := by
  apply remaining_iff_no_extremal.mpr
  intro k d hd
  exact h d hd (conditions_of_max hd.maximum) hd.two_interior

theorem bendClaim_of_exclusion (h : Exclusion) : Fibers.BendClaim :=
  bendClaim_of_remaining (remaining_of_exclusion h)

/-- It suffices to establish the first and split derivative formulas and the
single sign-change test for F at an extremal vector with two interior indices. -/
def VariationLaws : Prop :=
  ∀ {k : ℕ} (d : Data k), Extremal d → Conditions d → TwoInterior d →
    ∃ F, Formulas d F ∧ Signs d F

theorem exclusion_of_signs (h : VariationLaws) : Exclusion := by
  intro k d hd hc hi
  obtain ⟨F,he,hs⟩ := h d hd hc hi
  exact no_two_of_signs hd.pos hc he hs hi

theorem remaining_of_signs (h : VariationLaws) : RemainingSlopes :=
  remaining_of_exclusion (exclusion_of_signs h)

theorem bendClaim_of_signs (h : VariationLaws) : Fibers.BendClaim :=
  bendClaim_of_remaining (remaining_of_signs h)

end Fibers.BendVary
