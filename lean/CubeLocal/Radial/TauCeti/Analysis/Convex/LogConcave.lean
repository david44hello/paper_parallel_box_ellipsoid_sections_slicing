-- Adapted from https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Convex/LogConcave.lean
-- Apache-2.0, see licenses/LICENSE.tauceti. Selected declarations and revised imports.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Convex.LogConcave. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Convex.Mul
-- Proof-only: convexity of powers of a nonnegative convex function.

/-!
# Log-concave functions

A function `f : E → ℝ≥0∞` on a real vector space is *log-concave* if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` whenever `0 ≤ a`, `0 ≤ b` and `a + b = 1`. For a
positive real-valued function this says exactly that its logarithm is concave
(`TauCeti.logConcave_ofReal_exp_iff`), while the value `0` allowed by `ℝ≥0∞` makes the indicator
of a convex set log-concave.

Taking values in `ℝ≥0∞` is what makes the notion stable under integration: the marginal
`x ↦ ∫⁻ y, f (x, y) ∂ν` of a log-concave function is log-concave whenever `ν` satisfies the
Prékopa–Leindler inequality, with no finiteness hypothesis on the integrals
(`TauCeti.LogConcave.lintegral_prod_right`, in
`TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic`). Marginals of this kind are the measures of
the slices of a convex body, and are the objects of Vaaler's cube-slicing theorem.

## Main definitions

* `TauCeti.LogConcave f`: the function `f : E → ℝ≥0∞` is log-concave.

## Main results

* `TauCeti.logConcave_ofReal_exp_iff`: `x ↦ exp (g x)` is log-concave if and only if `g` is
  concave.
* `TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm`: the Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` is
  log-concave.
* `TauCeti.logConcave_indicator_iff`: the indicator of a set at a nonzero value is log-concave if
  and only if the set is convex.
* `TauCeti.LogConcave.convex_support`, `TauCeti.LogConcave.convex_ge`,
  `TauCeti.LogConcave.convex_gt`: the support and the superlevel sets of a log-concave function
  are convex.
* `TauCeti.LogConcave.mul`, `TauCeti.LogConcave.comp_affineMap`: products and affine
  substitutions (in particular linear maps and translations) preserve log-concavity.
* `TauCeti.LogConcave.apply_le_apply_zero`: an even log-concave function is largest at the
  origin.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Definition C.3.1 and Remark C.3.2.

The definition and the convexity statements are adapted from the Apache-2.0 formalization of
Vaaler's theorem in `rwst/Subspace-Theorems` (file `ArithmeticHeights/LogConcave.lean`), by
Ralf Stephan.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `f : E → ℝ≥0∞` on a real vector space is **log-concave** if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` for all `x`, `y` and all weights `0 ≤ a`, `0 ≤ b` with
`a + b = 1`. For positive real-valued `f` this says that `Real.log ∘ f` is concave. -/
def LogConcave (f : E → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem logConcave_def {f : E → ℝ≥0∞} :
    LogConcave f ↔ ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  Iff.rfl

namespace LogConcave

variable {f g : E → ℝ≥0∞}

/-- The defining inequality of a log-concave function. -/
theorem rpow_mul_rpow_le (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  hf ha hb hab

/-- The minimum of two values of a log-concave function is at most its value at any convex
combination of the two points. -/
theorem ge_on_segment' (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : min (f x) (f y) ≤ f (a • x + b • y) := by
  calc min (f x) (f y) = min (f x) (f y) ^ a * min (f x) (f y) ^ b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
    _ ≤ f x ^ a * f y ^ b := by gcongr <;> simp
    _ ≤ f (a • x + b • y) := hf ha hb hab

/-- **Every strict superlevel set of a log-concave function is convex.** -/
theorem convex_gt (hf : LogConcave f) (r : ℝ≥0∞) : Convex ℝ {x | r < f x} :=
  fun _ hx _ hy _ _ ha hb hab ↦ (lt_min hx hy).trans_le (hf.ge_on_segment' ha hb hab)

/-- **The support of a log-concave function is convex** (Bombieri–Gubler, Remark C.3.2). -/
theorem convex_support (hf : LogConcave f) : Convex ℝ (Function.support f) := by
  simpa only [Function.support, pos_iff_ne_zero] using hf.convex_gt 0

end LogConcave

end TauCeti
