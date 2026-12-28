-- Adapted from https://github.com/mathschaeffner/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Ambient/Basic.lean
-- Apache-2.0, see licenses/LICENSE.elliptic. Selected declarations and revised imports.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Ambient carriers

The common finite-dimensional carriers used by the PDE libraries. The
inherited norm on `Vec d` is the finite-product supremum norm; Euclidean
quadratic structure is defined explicitly in `PDEFoundation.Ambient.EuclideanNorm`.
-/

@[expose] public section

namespace PDE

/-- The native coordinate model of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

end PDE
