-- Adapted from https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/MeasureTheory/Constructions/HaarToSphere.lean
-- Apache-2.0, see licenses/LICENSE.tauceti. Selected declarations and revised imports.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.Constructions.HaarToSphere. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Integration in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive
Haar measure `μ`.  Mathlib's `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`
identifies `μ` on `E \ {0}` with the product of the surface measure `μ.toSphere` on the unit
sphere and the radial measure `r ^ (d - 1) dr` on `(0, ∞)`, but upstream only integrates radial
functions against it (`MeasureTheory.integral_fun_norm_addHaar`).  This file records the
integral formula for an arbitrary integrable function, in both orders of integration,

`∫ x, f x ∂μ = ∫ u ∈ S, ∫ r in (0, ∞), r ^ (d - 1) • f (r • u) ∂μ.toSphere`
`             = ∫ r in (0, ∞), r ^ (d - 1) • ∫ u ∈ S, f (r • u) ∂μ.toSphere`,

and uses the first for a radial fundamental theorem of calculus: for a `C¹` function `f` with
compact support,

`∫ x, ‖x‖ ^ (-d) * f' x x ∂μ = -(d * μ (ball 0 1)) * f 0`.

In the language of distributions the second formula says that the vector field `x / ‖x‖ ^ d`
has divergence `d μ(ball 0 1) δ₀`; it is the flux computation behind the fundamental solution of
the Laplacian.

Measurable sets with null positive-ray slices are Haar-null; radial graphs are a special case.
Haar almost-everywhere predicates also transfer to sphere directions and positive radii.

Public formalization references:
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).

## Main declarations

* `TauCeti.integral_volumeIoiPow`: integration against Mathlib's radial measure
  `MeasureTheory.Measure.volumeIoiPow k` is integration on `(0, ∞)` against the weight `r ^ k`.
* `TauCeti.integral_eq_integral_toSphere_integral_Ioi`: integration in polar coordinates, with
  the sphere variable outermost.
* `TauCeti.integral_eq_integral_Ioi_integral_toSphere`: integration in polar coordinates, with
  the radial variable outermost.
* `TauCeti.integrable_iff_integrable_prod_toSphere`: a function is integrable if and only if its
  transport to the product of the unit sphere and the positive half-line is integrable.
* `TauCeti.lintegral_volumeIoiPow`, `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`: the
  analogues of the first two for nonnegative functions, with no integrability hypothesis.
* `TauCeti.lintegral_fun_norm_addHaar`: the lower integral of a radial function `x ↦ f ‖x‖` is
  `d μ(ball 0 1) ∫⁻ r in (0, ∞), rᵈ⁻¹ f r`; `TauCeti.setLIntegral_preimage_norm_Ioo_le` bounds its
  integral over an annulus.
* `TauCeti.quasiMeasurePreserving_norm`: the norm maps `μ` to a measure absolutely continuous with
  respect to Lebesgue measure on `ℝ`, so almost-everywhere properties of radii hold at almost every
  point; `TauCeti.ae_restrict_preimage_norm` is the restricted form.
* `TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self`: the radial fundamental theorem
  of calculus.
* `ContinuousOn.integral_toSphere_smul`: the sphere integrals `r ↦ ∫ u ∈ S, f (r • u)` depend
  continuously on the radius `r ∈ [0, R]` when `f` is continuous on the closed ball of radius
  `R`; `ContinuousOn.integral_toSphere_smul_uncurry` allows the integrand to depend on the
  direction `u` as well, and the radius to range over `[a, R]` for `f` continuous on a shell.
* `TauCeti.setIntegral_ball_zero_eq_integral_Ioo`,
  `TauCeti.integral_Ioo_pow_mul_toSphere_real_univ`: integration over a ball about the origin in
  polar coordinates, and the corresponding formula for the measure of the ball.
* `TauCeti.setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo`: integration over a spherical
  shell about the origin in polar coordinates.
* `TauCeti.integrableOn_fun_norm_sub_addHaar`: a function of the distance to a point `c` is
  integrable on a ball about `c` if and only if its radial integrand is integrable.
* `TauCeti.setIntegral_ball_fun_norm_addHaar`: the integral of a radial function over a ball about
  the origin in polar coordinates.
* `MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm`: the profile of a
  locally integrable radial function is locally integrable on `(0, ∞)`.
* `TauCeti.integrable_iff_integrableOn_Ioi_of_radial`,
  `TauCeti.integral_eq_smul_integral_Ioi_of_radial`,
  `TauCeti.integral_eq_mul_integral_Ioi_of_radial`: integrability and polar-coordinate integral of
  a radial function along a unit ray.
* `LinearIsometryEquiv.map_toSphere`: a linear isometric equivalence carries the surface
  measure of `μ` to the surface measure of the image of `μ`.
* `MeasureTheory.Measure.isNegInvariant_toSphere`, `MeasureTheory.Measure.integral_coe_toSphere`,
  `MeasureTheory.Measure.integral_inner_coe_toSphere`: the sphere measure is antipodally
  invariant and has barycentre zero.
* `MeasureTheory.Measure.toSphere_singleton`: points are null in dimension at least two.
* `ContinuousOn.hasDerivAt_setIntegral_ball`: the derivative in the radius of the integral of a
  continuous function over a ball is its integral over the sphere of that radius.

The antipodal-invariance and singleton lemmas are adapted from Giada Franz's local
formalization of Hersch's balancing lemma.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstruct a nonzero vector from its unit direction and positive radius. -/
theorem homeomorphUnitSphereProd_snd_smul_fst (x : ({0}ᶜ : Set E)) :
    ((homeomorphUnitSphereProd E x).2 : ℝ) •
      ((homeomorphUnitSphereProd E x).1 : E) = (x : E) := by
  simpa only [homeomorphUnitSphereProd_symm_apply_coe] using
    congrArg (fun y : ({0}ᶜ : Set E) ↦ (y : E))
      ((homeomorphUnitSphereProd E).symm_apply_apply x)

end TauCeti

namespace TauCeti

open _root_.MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lower Lebesgue integration against `MeasureTheory.Measure.volumeIoiPow k` is integration on
`(0, ∞)` against the weight `r ^ k`. No measurability hypothesis is needed. -/
theorem lintegral_volumeIoiPow (k : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * h r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_subtype_comap measurableSet_Ioi (fun r ↦ ENNReal.ofReal (r ^ k) * h r)]
  simp only [Pi.mul_apply]

/-- **Integration in polar coordinates**, for nonnegative functions. A measurable function
`f : E → ℝ≥0∞` on a finite-dimensional real normed space is integrated by first integrating along
each ray `r ↦ r • u`, against the radial Jacobian `r ^ (d - 1)`, and then over the unit sphere
against `μ.toSphere`. No integrability hypothesis is needed. -/
theorem lintegral_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E))) ∂μ.toSphere := by
  calc ∫⁻ x, f x ∂μ = ∫⁻ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
          ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (homeomorphUnitSphereProd E).measurableEmbedding]
        refine lintegral_congr fun x ↦ ?_
        exact (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm
    _ = _ := by
        have hm : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ (p.2 : ℝ) • (p.1 : E) := by
          fun_prop
        refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (lintegral_congr fun u ↦ ?_)
        exact lintegral_volumeIoiPow _ fun r ↦ f (r • (u : E))

end TauCeti


