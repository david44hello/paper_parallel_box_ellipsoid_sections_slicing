-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Cubic

noncomputable section

def Y (e w l : ℝ) : ℝ :=
  3 * e ^ 3 + 6 * w * e ^ 2 + 6 * w ^ 2 * e + 4 * w ^ 3 + 2 * w * l ^ 2

def C (m l n : ℝ) : ℝ := m * (m + l) * Y (2 * m + l) (n - l) l

def A (m l n : ℝ) : ℝ :=
  (6 * m ^ 2 - 4 * n * m + n ^ 2 + n * l) * (m + l) * Y (2 * m + l) (n - l) l
    - 18 * m ^ 3 * (2 * m + l) ^ 3

def B (m l n : ℝ) : ℝ :=
  A m l n * (A m l n - (n - m) * C m l n) - n * l * C m l n ^ 2

/- The spare monomials give strictness directly, including when l = 0.
   Each ring normalization is over the reals with integer coefficients. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem lower_cert {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 6 ≤ A (t + u + v) u (u + v) ∧
    v ^ 12 + u * t ^ 11 ≤ B (t + u + v) u (u + v) := by
  constructor
  · apply sub_nonneg.mp
    unfold A Y
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold B A C Y
    ring_nf
    positivity

theorem middle_cert {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := t + u + v
    (m + u) ^ 6 ≤ A m t (m + u) ∧
    u ^ 12 + v ^ 12 ≤ B m t (m + u) := by
  dsimp only
  constructor
  · apply sub_nonneg.mp
    unfold A Y
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold B A C Y
    ring_nf
    positivity

theorem upper_cert {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := t + u + v
    (m + u + v) ^ 6 ≤ A m (t + v) (m + u + v) ∧
    u ^ 12 + v ^ 12 ≤ B m (t + v) (m + u + v) := by
  dsimp only
  constructor
  · apply sub_nonneg.mp
    unfold A Y
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold B A C Y
    ring_nf
    positivity

end
end Fibers.Cubic
