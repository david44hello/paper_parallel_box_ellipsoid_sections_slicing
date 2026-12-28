-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.TVAssembly
public import Fibers.PlaneCut
public import Fibers.Plane
public import Fibers.InfiniteBox

@[expose] public section
noncomputable section
namespace Fibers

theorem Stability.slice_estimate : Stability.SliceEstimate :=
  fun P h j hb => PlaneCut.G_le P h j hb

/-- Theorem 5.1. Both constants work in every dimension and for both kinds
of endpoint. Only the second comparison and rigidity require center control. -/
theorem stability (hm : Plane.MeckesSlide) : StabilityClaim := by
  obtain ⟨c,hc,hp⟩ := Plane.planeClaim hm
  have ht : Stability.FiniteBound (Stability.linearCost c) :=
    Stability.finite_bound Stability.slice_estimate hc (fun K hk hs => (hp K hk hs).2)
  obtain ⟨θ,hθ,hf⟩ := Stability.finite_reduction ht
  let C := max (Stability.linearCost c) InfiniteBox.constant
  have hC : 0 < C := InfiniteBox.constant_pos.trans_le (le_max_right _ _)
  refine ⟨C,θ,hC,hθ,?_⟩
  intro n L V f m h hs
  cases L with
  | infinite => exact InfiniteBox.stability_case (le_max_right _ _) h hs
  | finite b =>
    obtain ⟨⟨hz,hz₀,hctl⟩,hd⟩ := hf h hs
    have hpos : 0 < Stability.linearCost c := by
      have := Slack.constant_pos
      unfold Stability.linearCost
      positivity
    have hg := nonneg_of_mul_nonneg_right ((Plane.distance_nonneg _).trans hd) hpos
    have htv := hd.trans (mul_le_mul_of_nonneg_right (show Stability.linearCost c ≤ C
      from le_max_left _ _) hg)
    refine ⟨hz,hz₀,htv,fun hθ' => ?_⟩
    obtain ⟨hg',heq⟩ := hctl hθ'
    refine ⟨hg',htv.trans ?_,heq⟩
    rw [mul_assoc, mul_comm (2:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hg') hC.le

end Fibers
