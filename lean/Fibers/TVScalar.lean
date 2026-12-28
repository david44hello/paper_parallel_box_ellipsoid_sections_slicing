-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarGap
public import Fibers.TVScalarMass
public import Fibers.TVScalarShear

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

/-! Section 5, scalar reduction to a planar slice.

* `slicing` chooses a maximum at time zero and gives the two bounds in terms of G₀.
* `dominant` supplies the normalizer, tail, and logarithmic estimates in terms of Δ.
* `Cut` records both sides of the threshold for the original other-factor function.
* `B_expectation` identifies every mean with its integral against the original width.
* `shear` and `shear_box` apply to either kind of support in `Geometry`.
-/

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

theorem shear_exists (P : HalfProfile L V f) {m : ℝ → Vec d}
    (hc : Compatible (.finite L) (fun x i => f i x) m) :
    ∃ k : Vec d, ∀ x : ℝ, |x| < L → ∀ i, |m x i - k i * x| ≤ 1 - f i |x| :=
  ⟨shearSlope (.finite L) (fun x i => f i x) m, fun x hx i =>
    shear hc ⟨le_rfl,P.len⟩ P.init i ⟨abs_nonneg x,hx⟩⟩

/-- Any index over the threshold works for the scalar slice estimates. -/
theorem dominant (P : HalfProfile L V f) (j : Fin d)
    (hj : 3 / 4 ≤ delta (Stability.base L V f) (f j)) :
    L ≤ 40 ∧ ∃ b ∈ Ioc 0 L, Cut L V f j b ∧
      p L V f b ≤ 2 * Δ L V f j ∧ |s b (f j) - 1| ≤ 4 * Δ L V f j ∧
      0 < s b (f j) ∧ IsProbabilityMeasure (B b (f j)) ∧
      2 * log (s b (f j)) - log (3 * square (B b (f j)) id) -
        log (square (B b (f j)) (f j)) ≤
          centeredGap (Stability.base L V f) V f + 3300 * Δ L V f j := by
  obtain ⟨b,hb,C,ht,hs⟩ := cut_estimates P j
  exact ⟨dominant_length P j hj,b,hb,C,ht,hs,s_pos P j hb,B_prob P j hb,gap_bound P C hj⟩

theorem Δ_le_gap (P : HalfProfile L V f) (j : Fin d)
    (hmax : ∀ i, delta (Stability.base L V f) (f i) ≤ delta (Stability.base L V f) (f j))
    (hj : 3 / 4 ≤ delta (Stability.base L V f) (f j)) :
    Δ L V f j ≤ Slack.constant * centeredGap (Stability.base L V f) V f := by
  have hh := Slack.stabinitial P j hmax
  rw [initial, ite_eq_right hj.not_gt] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

/-- The one-dimensional split with a common maximizing index. The last two
bounds are ready to use in comparing with the normalized planar law. -/
theorem slicing (hd : 0 < d) (P : HalfProfile L V f) :
    ∃ j, (∀ i, delta (Stability.base L V f) (f i) ≤ delta (Stability.base L V f) (f j)) ∧
      ((delta (Stability.base L V f) (f j) < 3 / 4 ∧
        p L V f 1 ≤ 2 * Slack.constant * centeredGap (Stability.base L V f) V f) ∨
       (3 / 4 ≤ delta (Stability.base L V f) (f j) ∧ L ≤ 40 ∧
        Δ L V f j ≤ Slack.constant * centeredGap (Stability.base L V f) V f ∧
        ∃ b ∈ Ioc 0 L, Cut L V f j b ∧
          p L V f b ≤ 2 * Δ L V f j ∧ |s b (f j) - 1| ≤ 2 * Δ L V f j ∧
          (s b (f j) - 1 + 2 * p L V f b + |s b (f j) - 1|) / 2 ≤
            2 * Slack.constant * centeredGap (Stability.base L V f) V f ∧
          sliceGap b (f j) ≤ (1 + 3300 * Slack.constant) * centeredGap (Stability.base L V f) V f)) := by
  obtain ⟨j,hmax⟩ := Slack.max_exists hd (Stability.base L V f) f
  refine ⟨j,hmax,?_⟩
  rcases lt_or_ge (delta (Stability.base L V f) (f j)) (3/4) with hj | hj
  · exact Or.inl ⟨hj, small P j hmax hj⟩
  have hD := Δ_le_gap P j hmax hj
  obtain ⟨b,C⟩ := exists_cut P j
  refine Or.inr ⟨hj, dominant_length P j hj, hD, b, C.mem, C,
    (mass_bounds P C).1.2, mass_error P C, ?_, ?_⟩
  · linarith only [normalization_cost P C,hD]
  linarith only [gap_bound P C hj,hD]

end Fibers.TVScalar
