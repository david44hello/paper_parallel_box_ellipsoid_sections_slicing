-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Face
public import CubeLocal.Proofs.Face.Pullback
public import CubeLocal.Proofs.DirectFace.Bands

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open scoped NNReal

/-- Direct product estimates on the uniform cube, without a semigroup assumption. -/
theorem gridCheeger (n : ℕ) : GridCheeger n := Direct.grid n

theorem cheegerBase (n : ℕ) : CheegerBase n := (gridCheeger n).base
theorem cheegerSquare (n : ℕ) : CheegerSquare n := (gridCheeger n).square
theorem cheegerClip (n : ℕ) : CheegerClip n := (gridCheeger n).clip

/-- Lemma 3.1 for every convex Lipschitz function, using the functional
inequality with c = 23/10 and the two proved marginal transports. -/
theorem face_estimates_direct {f : Space n → ℝ} {K : ℝ≥0} {δ : ℝ}
    (hc : ConvexOn ℝ (cube n) f) (hl : LipschitzOnWith K f (cube n)) (ho : Osc f δ) :
    Estimates f δ :=
  face_estimates hc hl ho (cheegerBase n) (cheegerSquare n) (cheegerClip n)

/-- Smooth formulation of the functional inequality with the fderiv gradient. -/
theorem bobkov_c1 {f : Space n → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∀ x ∈ cube n, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ n) * (1 - ∫ x, f x ∂μ n) ≤
      ∫ x, Real.sqrt ((f x * (1-f x))^2 + (23/10 : ℝ)^2 *
        sqNorm (weighted x (grad f x))) ∂μ n := by
  have hd : Direct.d f = fun x => weighted x (grad f x) := by
    ext x j
    exact (show HasDerivAt _ _ _ from part_grad (hf.differentiable (by decide)) x j).deriv
  have hi : Integrable (fun x => len (Direct.d f x)) (μ n) := by
    rw [hd]
    exact int (cont_len.comp (continuous_pi (energy_cont hf)))
  have hh := Direct.bobkov n ∅ f hf.continuous hb
    (by intro x _ j; rw [hd]; exact part_grad (hf.differentiable (by decide)) x j) hi
  simpa only [Direct.J,Direct.profile,Direct.combine,Direct.c,hd,len_sq,sqNorm] using hh
end Face
end CubeLocal
