-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Upper
public import CubeLocal.Proofs.Sharp
public import CubeLocal.Proofs.Body
public import CubeLocal.Proofs.NearBM
public import CubeLocal.Proofs.TransportLower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- Theorem 1.3, both upper bounds, for even log-concave densities in dimension at least two. -/
theorem theorem_1_3 : UpperBound := upper

/-- Corollary 1.4 follows from the two-level lower bound of Theorem 1.2.
The weak and total variation neighborhood estimates are included. -/
theorem corollary_1_4_of_density {c : ℝ} (h : DensityBound c) : Neighborhood c :=
  neighborhood_of_bounds h upper

/-- The sharpness assertions of Proposition 1.5. -/
theorem proposition_1_5_optimal : OptimalExponents := optimalExponents upper

/-- Reduction of Theorem 1.1, including equality, to Proposition 2.1. -/
theorem theorem_1_1_of_fit {C : ℝ} (hC : 0 < C) (h : Fitted C) : BodyBound C⁻¹ :=
  body_of_fit hC h

/-- Proposition 1.5. Its lower bound uses the same constant as Theorem 1.1. -/
theorem proposition_1_5_of_body {c : ℝ} (hc : 0 < c) (hb : BodyBound c) :
    BMLower c ∧ OptimalExponents :=
  ⟨bm_lower_of_body hc hb, proposition_1_5_optimal⟩

/-- Theorem 9.1, sharpness of both rates in every fixed dimension,
after optimizing over orthogonal orientations. -/
theorem theorem_9_1_sharp : TransportSharp := transportSharp upper

end CubeLocal
