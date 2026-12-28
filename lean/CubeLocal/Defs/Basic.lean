-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- We use ordinary real coordinates, with the Euclidean quadratic form written as a sum. -/
abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Frame (n : ℕ) := Space n ≃ₗ[ℝ] Space n
abbrev Density (n : ℕ) := Space n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def cube (n : ℕ) : Set (Space n) := Icc (fun _ => -1) (fun _ => 1)
def dilate (r : ℝ) (K : Set (Space n)) : Set (Space n) := (fun x => r • x) '' K
def vol (K : Set (Space n)) : ℝ := volume.real K
def unif (K : Set (Space n)) : Density n := K.indicator (fun _ => (vol K)⁻¹)

structure Body (K : Set (Space n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interiorNonempty : (interior K).Nonempty
  symm : ∀ x ∈ K, -x ∈ K

def parallelotope (K : Set (Space n)) : Prop := ∃ A : Frame n, K = A '' cube n

def logConcave (f : Density n) : Prop :=
  ∀ x y : Space n, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

structure EvenLaw (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  even : ∀ x, f (-x) = f x
  usc : UpperSemicontinuous f
  concave : logConcave f
  mass : (∫ x, f x) = 1

def law (f : Density n) : Measure (Space n) := volume.withDensity fun x => ENNReal.ofReal (f x)
def entropy (f : Density n) : ℝ := -(∫ x, f x * Real.log (f x))

/-- All laws here are even. Their first moments vanish. -/
def cov (f : Density n) : Mat n := Matrix.of fun i j => ∫ x, x i * x j * f x
def gap (f : Density n) : ℝ := 2 * entropy f - n * Real.log 12 - Real.log (cov f).det
def tv (f g : Density n) : ℝ := (∫ x, |f x - g x|) / 2
def distCube (f : Density n) : ℝ := ⨅ A : Frame n, tv f (unif (A '' cube n))
def uniformImage (f : Density n) : Prop :=
  ∃ A : Frame n, f =ᵐ[volume] unif (A '' cube n)

def feasible (K : Set (Space n)) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ A : Frame n, dilate r⁻¹ (cube n) ⊆ A '' K ∧ A '' K ⊆ cube n
def bm (K : Set (Space n)) : ℝ := sInf {r | feasible K r}
def level (f : Density n) (t : ℝ) : Set (Space n) := {x | Real.exp (-t) * f 0 ≤ f x}
def radius (n : ℕ) : ℝ := 1 / (1000000 * (n : ℝ))
def smallLevel (n : ℕ) : ℝ := 1 / (10000000 * (n : ℝ))
def eta (n : ℕ) : ℝ := radius n / 32
def threshold (n : ℕ) : ℝ := smallLevel n / 16 * (eta n / 8) ^ n

def twoLevels (f : Density n) : Prop :=
  ∃ A : Frame n, dilate (1 + eta n)⁻¹ (cube n) ⊆ A '' level f (smallLevel n) ∧
    A '' level f (smallLevel n) ⊆ A '' level f 1 ∧ A '' level f 1 ⊆ cube n

/-- Basic weak neighborhoods are given by finitely many bounded continuous test functions. -/
def weakNear (f : Density n) (P : Density n → Prop) : Prop :=
  ∃ tests : Finset (BoundedContinuousFunction (Space n) ℝ), ∃ ε : ℝ, 0 < ε ∧
    ∀ g : Density n, EvenLaw g →
      (∀ φ ∈ tests, |(∫ x, φ x * g x) - ∫ x, φ x * f x| < ε) → P g

def sqNorm (x : Space n) : ℝ := ∑ i, (x i)^2
def cost (z : Space n × Space n) : ℝ := sqNorm (z.1 - z.2)

/-- The quadratic cost is integrated before taking the infimum. -/
def w2sq (f g : Density n) : ℝ :=
  sInf {c | ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧
    μ.map Prod.snd = law g ∧ Integrable cost μ ∧ c = ∫ z, cost z ∂μ}

def ortho (O : Frame n) : Prop := ∀ x, sqNorm (O x) = sqNorm x
def transportSq (f : Density n) : ℝ :=
  ⨅ O : {O : Frame n // ortho O}, w2sq f (unif (dilate (Real.sqrt 3) (O.val '' cube n)))

def phi (n : ℕ) (v : ℝ) : ℝ :=
  if v = 0 then 0 else if n = 2 then v ^ 2 * Real.log (Real.exp 1 + 1 / v)
  else v ^ (1 + 2 / (n : ℝ))

def cornerCut (n : ℕ) (ε : ℝ) : Set (Space n) :=
  {x ∈ cube n | ∑ i, |x i| ≤ (n : ℝ) - ε}

def BodyBound (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (Space n), Body K → bm K ≤ 1 + radius n →
    c * distCube (unif K) ≤ gap (unif K) ∧
    12 ^ n * (cov (unif K)).det ≤ vol K ^ 2 ∧
    (vol K ^ 2 = 12 ^ n * (cov (unif K)).det ↔ parallelotope K)

def DensityBound (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → twoLevels f →
    c * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f)

def upperFn (n : ℕ) (d : ℝ) : ℝ := (4 * n + 4) * d - Real.log (1 - 3 * n * d)

def UpperBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → distCube f < 1 / (3 * n : ℝ) →
    gap f ≤ upperFn n (distCube f) ∧
    (distCube f ≤ 1 / (6 * n : ℝ) → gap f ≤ 12 * n * distCube f)

def nearConclusion {n : ℕ} (c : ℝ) (f : Density n) : Prop :=
  twoLevels f ∧ c * distCube f ≤ gap f ∧ gap f ≤ 12 * n * distCube f

def Neighborhood (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    (∀ f : Density n, EvenLaw f → distCube f < threshold n → nearConclusion c f) ∧
    ∀ A : Frame n, weakNear (unif (A '' cube n)) (nearConclusion c)

def BMLower (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (Space n), Body K → bm K ≤ 1 + radius n →
    c * ((bm K - 1) / 8) ^ n ≤ gap (unif K)

/-- Arbitrarily close counterexamples to every stronger exponent or sublinear factor. -/
def OptimalExponents : Prop :=
  (∀ (n : ℕ), 2 ≤ n → ∀ p : ℝ, p < n → ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set (Space n), Body K ∧ 1 < bm K ∧ bm K - 1 < min ε (radius n) ∧
      gap (unif K) < c * ((bm K - 1) / 8) ^ p) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ p q : ℝ, p < 1 → 1 < q → ∀ c C : ℝ, 0 < c → 0 < C →
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (Space n), Body K ∧ EvenLaw (unif K) ∧
      0 < distCube (unif K) ∧ distCube (unif K) < min ε (threshold n) ∧
      gap (unif K) < c * distCube (unif K) ^ p ∧ C * distCube (unif K) ^ q < gap (unif K)) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set (Space n), Body K ∧ EvenLaw (unif K) ∧ 0 < distCube (unif K) ∧
      distCube (unif K) < min ε (threshold n) ∧ b * n * distCube (unif K) ≤ gap (unif K))

def TransportBound (C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → cov f = 1 →
    (distCube f < 1 / (64 * (n : ℝ)^2) → transportSq f ≤ C * phi n (distCube f)) ∧
    (distCube f < threshold n → transportSq f ≤ C * phi n (gap f))

def TransportSharp : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K : Set (Space n), Body K ∧ EvenLaw (unif K) ∧ cov (unif K) = 1 ∧
      0 < distCube (unif K) ∧ distCube (unif K) < min ε (threshold n) ∧
      0 < gap (unif K) ∧ gap (unif K) < ε ∧
      b * phi n (distCube (unif K)) ≤ transportSq (unif K) ∧
      b * phi n (gap (unif K)) ≤ transportSq (unif K)

/-- Isotropic constant of an origin-symmetric convex body. -/
def isotropicConstant {n : ℕ} (K : Set (Space n)) : ℝ :=
  ((cov (unif K)).det / vol K ^ 2) ^ (((2 * n : ℕ) : ℝ)⁻¹)

end CubeLocal
