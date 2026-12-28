-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

/-- Volume below a cut in density, stopping when log density has fallen by t. -/
def shell (f : Density n) (u t : ℝ) : Set (Space n) :=
  {x | u * Real.exp (-t) ≤ f x ∧ f x < u}

def shellKernel (n : ℕ) (t : ℝ) : ℝ := (t - (n + 1 : ℝ)) * Real.exp (-t)

def tailExcess (f : Density n) (u : ℝ) (x : Space n) : ℝ :=
  if f x < u then f x * (Real.log (u / f x) - n) else 0

end CubeLocal
