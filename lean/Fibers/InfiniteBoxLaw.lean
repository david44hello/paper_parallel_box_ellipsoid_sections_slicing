-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.InfiniteBoxProduct

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.InfiniteBox
open MeasureTheory Real
variable {n : ℕ}

open Parallel
variable {V : ℝ → ℝ}

def profile (n : ℕ) (V : ℝ → ℝ) : Fibers.Profile n :=
  ⟨.infinite, fun t => exp (-V t), V, fun _ => 1⟩

namespace UnitRay
variable (h : UnitRay V)
include h

theorem mass_one (n : ℕ) : (profile n V).mass 0 = 1 := by
  change (∫ t in Ici (0:ℝ), exp (-V t)) = 1
  rw [integral_Ici_eq_integral_Ioi, h.norm]

theorem avg_eq (n : ℕ) (g : ℝ → ℝ) :
    (profile n V).avg 0 g = ∫ t in Ioi (0:ℝ), g t * exp (-V t) := by
  rw [Profile.avg, h.mass_one, div_one]
  change (∫ t in Ici (0:ℝ), exp (-V t) * g t) = _
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [mul_comm (exp _) (g _)]

theorem input (hn : 0 < n) : BlocksLaw.Input (profile n V) (fun _ => 1) (ones n) := by
  have hi : IntegrableOn (fun t => exp (-V t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact h.integrable
  obtain ⟨hq,he⟩ := Slack.Ray.moments h.convex h.mono h.zero h.norm
  refine ⟨⟨hn, fun _ => Nat.one_pos, le_rfl, ⟨h.convex,h.mono⟩, h.zero, ?_, ?_⟩,
    ?_, (h.mass_one n).symm ▸ one_pos, ?_, ?_⟩
  · intro i
    exact ⟨rfl, fun _ _ => one_pos, concaveOn_const _ (convex_Ici _), fun _ _ _ _ _ => le_rfl⟩
  · simpa [profile, Length.axis, Length.tail] using hi
  · intro t _
    simp [profile]
  · change IntegrableOn (fun t => exp (-V t) * t^2) (Ici 0)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [mul_comm (exp _) (_ ^ 2)] using hq
  · change IntegrableOn (fun t => exp (-V t) * V t) (Ici 0)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [mul_comm (exp _) (V _)] using he

theorem law_gap (hn : 0 < n) : FiniteLaw (straight n V) ∧
    G (straight n V) = log (exp (2*energy V) / (3*second V)) := by
  have hr : BlocksLaw.Factors (dims := ones n) (fun _ => rho 1) :=
    fun _ => ⟨rho_finite 1, rho_mean 1⟩
  have hw : BlocksLaw.widthDet (profile n V) (fun _ => 1) (ones n) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [h.avg_eq, h.norm]
  have he := (h.input hn).gap_eq hr (slots n)
  rw [straight_eq]
  refine ⟨(h.input hn).finite hr (slots n), ?_⟩
  rw [hw, h.mass_one, h.avg_eq, h.avg_eq] at he
  simp only [rho_gap, Finset.sum_const_zero, sub_zero, one_pow, one_mul, mul_one] at he
  exact he

end UnitRay
end Fibers.InfiniteBox
