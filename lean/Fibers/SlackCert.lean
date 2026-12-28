-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.CubicPoly

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Cubic

/-- Homogenized lower bound for the polynomial used in Section 2.
The first summand controls dispersion and the second controls a single active width. -/
def remainder (m l x : ℝ) := (x - l) * m ^ 11 + l * (m - l) ^ 2 * m ^ 9

set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

theorem cert1 {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := t + u + v
    remainder m u (u + v) ≤ B m u (u + v) := by
  dsimp only
  apply sub_nonneg.mp
  unfold remainder B A C Y
  ring_nf
  positivity

theorem cert2 {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := t + u + v
    remainder m t (m + u) ≤ B m t (m + u) := by
  dsimp only
  apply sub_nonneg.mp
  unfold remainder B A C Y
  ring_nf
  positivity

theorem cert3 {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := t + u + v
    remainder m (t + v) (m + u + v) ≤ B m (t + v) (m + u + v) := by
  dsimp only
  apply sub_nonneg.mp
  unfold remainder B A C Y
  ring_nf
  positivity

end Fibers.Slack
