-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BendVary

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Fibers.BendVary
open BendCenter

variable {n : ℕ} (d : Data n)

/-- Coefficients obtained by eliminating the axial coordinate in the
inverse covariance. -/
def beta : ℝ := 3*d.r / (1+3*d.r*d.B d.b)
def alpha : ℝ := 3*d.B d.b / (1+3*d.r*d.B d.b)
def diagWeight (i : Fin n) : ℝ := 1 / d.A i - beta d * d.b i ^ 2 / d.A i ^ 2
def D (x : ℝ) : ℝ :=
  x^2/d.Q + alpha d * (d.z x - d.U/d.Q*x)^2 +
    (∑ i, diagWeight d i * (d.w i x)^2) - ((n:ℝ)+3)

def F (v : ℝ) : ℝ :=
  A d v * d.avg (fun x => D d x * d.z x / (1-v*d.z x))
    + 2*(d.S-v*d.T) - 2*beta d * (v*(1-v*d.S)/A d v)

def kernel (v x : ℝ) : ℝ :=
  D d x * ((d.z x)^2-2*d.S*d.z x+d.T) / (1-v*d.z x)^2

def correction (v : ℝ) : ℝ :=
  2 * beta d * ((1-v*d.S)^2 - v^2*(d.T-d.S^2)) / A d v ^ 2

end Fibers.BendVary
