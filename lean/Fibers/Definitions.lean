-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

/-- Differential entropy in nats. Use with integrable log-density weighted by the law. -/
def entropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x) ∂μ)

/-- A density and the finiteness conditions for real-valued entropy. -/
structure Law {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f μ
  mass : (∫ x, f x ∂μ) = 1
  logInt : Integrable (fun x => f x * Real.log (f x)) μ

/-- Cube deficit using a covariance matrix, in the sign convention positive near a cube. -/
def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  2 * h - (Fintype.card ι : ℝ) * Real.log 12 - Real.log C.det

end LogConcaveEntropy278
end

noncomputable section
open MeasureTheory
namespace LogConcaveEntropy278.Affine
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
/-- Mean vector computed one coordinate at a time. -/
def mean (f : Vec n → ℝ) : Vec n := fun i => ∫ x, x i * f x

/-- Covariance about the mean, with respect to the density `f`. -/
def cov (f : Vec n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, (x - mean f) i * (x - mean f) j * f x

/-- Finiteness of the second moment in each coordinate. -/
def FiniteSecondMoments (f : Vec n → ℝ) : Prop :=
  ∀ i, Integrable (fun x => x i ^ 2 * f x)
end LogConcaveEntropy278.Affine
end

section
open MeasureTheory Set Real
open scoped BigOperators Matrix

noncomputable section
namespace Fibers
open scoped Classical

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The right endpoint is excluded, even when it is finite. -/
inductive Length
  | finite (b : ℝ)
  | infinite

def Length.tail (L : Length) (x : ℝ) : Set ℝ :=
  match L with
  | .finite b => Ico x b
  | .infinite => Ici x

def Length.axis (L : Length) : Set ℝ := L.tail 0
def Length.valid (L : Length) : Prop := 0 ∈ L.axis

def Length.localAC (L : Length) (f : ℝ → ℝ) : Prop :=
  ∀ b ∈ L.axis, AbsolutelyContinuousOnInterval f 0 b

structure Profile (d : ℕ) where
  L : Length
  h : ℝ → ℝ
  V : ℝ → ℝ
  M : ℝ → Mat d

namespace Profile
variable {d : ℕ} (p : Profile d)

def mass (x : ℝ) : ℝ := ∫ t in p.L.tail x, p.h t
def avg (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in p.L.tail x, p.h t * f t) / p.mass x
def A (x : ℝ) : Mat d :=
  Matrix.of fun i j => p.avg x (fun t => p.M t i j)
def z (x : ℝ) : ℝ := p.mass x / p.h x
def a (x : ℝ) : ℝ := -(p.z x * deriv (fun t => Real.log (p.h t)) x)
def dotM (x : ℝ) : Mat d :=
  Matrix.of fun i j => p.z x * deriv (fun t => p.M t i j) x
/-- By cyclicity, the squared slope is one quarter the trace of the
square of the relative derivative, without a choice of square root. -/
def slopeSq (x : ℝ) : ℝ := (((p.M x)⁻¹ * p.dotM x)^2).trace / 4
def D (x : ℝ) := 2 * Real.log (p.h x) + 2 * p.V x - Real.log (p.M x).det
def Dstar (x : ℝ) := 2 * Real.log (p.h x) + 2 * p.avg x p.V - Real.log (p.M x).det

structure Regular : Prop where
  dim : 0 < d
  interval : p.L.valid
  hpos : ∀ x ∈ p.L.axis, 0 < p.h x
  matrix : ∀ x ∈ p.L.axis, (p.M x).PosDef
  ac_h : p.L.localAC p.h
  ac_V : p.L.localAC p.V
  ac_M : ∀ i j, p.L.localAC (fun t => p.M t i j)
  integrable : IntegrableOn (fun t => p.h t * (1 + |p.V t| + (p.M t).trace)) p.L.axis

structure Conditions : Prop where
  comparison : ∀ x ∈ p.L.axis, (p.M x - p.A x).PosSemidef
  pointwise : ∀ x ∈ p.L.axis, 0 ≤ p.D x
  averaged : ∀ x ∈ p.L.axis, 0 ≤ p.Dstar x
  slope : ∀ᵐ x ∂volume.restrict p.L.axis, p.slopeSq x ≤ p.a x * (1 - p.a x)

def lhs : ℝ := 3 * p.avg 0 (fun t => t ^ 2) * (p.A 0).det
def rhs : ℝ := p.mass 0 ^ 2 * Real.exp (2 * p.avg 0 p.V)

def Rigid : Prop :=
  ∃ b : ℝ, p.L = .finite b ∧
    (∀ x ∈ p.L.axis, p.V x = p.V 0) ∧ (∀ x ∈ p.L.axis, p.D x = 0) ∧
    ((∀ x ∈ p.L.axis, p.M x = p.M 0) ∨
     ∃ (C : Mat d) (i : Fin d), C.det ≠ 0 ∧ ∀ x ∈ p.L.axis,
       Cᵀ * p.M x * C = Matrix.diagonal (fun j => if j = i then (1 - x/b)^2 else 1))

def radius (v : Vec d) (x : ℝ) : ℝ :=
  (Real.sqrt (dotProduct v ((p.M x)⁻¹.mulVec v)))⁻¹

structure Radial : Prop where
  density : ∀ x ∈ p.L.axis, p.h x = Real.exp (-p.V x) * Real.sqrt (p.M x).det
  convex : ConvexOn ℝ p.L.axis p.V
  increasing : MonotoneOn p.V p.L.axis
  concave : ∀ v ≠ 0, ConcaveOn ℝ p.L.axis (p.radius v)
  decreasing : ∀ v ≠ 0, AntitoneOn (p.radius v) p.L.axis

/-- Theorem 2.1, including the finiteness of the axial second moment. -/
def Comparison : Prop :=
  IntegrableOn (fun t => p.h t * t ^ 2) p.L.axis ∧
  p.lhs ≤ p.rhs ∧ (p.lhs = p.rhs ↔ p.Rigid)

def ProfileClaim : Prop :=
  ∀ (n : ℕ) (f : Profile n), f.Regular → f.Conditions → f.Comparison

def RadialClaim : Prop :=
  ∀ (n : ℕ) (f : Profile n), f.Regular → f.Radial → f.Conditions ∧ f.Comparison
end Profile
end Fibers
end
end

noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278
open scoped Classical

namespace Fibers

variable {d : ℕ}

def G (f : Vec d → ℝ) := gap (entropy volume f) (Affine.cov f)
def FiniteLaw (f : Vec d → ℝ) : Prop :=
  Law volume f ∧ Affine.FiniteSecondMoments f ∧ (Affine.cov f).PosDef

def Body {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def Symmetric {E : Type} [Neg E] (K : Set E) : Prop := ∀ x, x ∈ K ↔ -x ∈ K

def cube (n : ℕ) : Set (Vec n) := {x | ∀ i, |x i| ≤ 1}
def ball (n : ℕ) : Set (Vec n) := {x | ∑ i, (x i)^2 ≤ 1}

def CenteredBox (K : Set (Vec d)) : Prop :=
  ∃ A : Vec d ≃ₗ[ℝ] Vec d, K = A '' cube d

def TranslateOf (S K : Set (Vec d)) (c : Vec d) : Prop :=
  ∃ A : Vec d ≃ₗ[ℝ] Vec d, K = (fun x => c + A x) '' S

def uniform (K : Set (Vec d)) : Vec d → ℝ :=
  K.indicator (fun _ => (volume.real K)⁻¹)

def Sharp (K : Set (Vec d)) : Prop :=
  0 ≤ G (uniform K) ∧ (G (uniform K) = 0 ↔ CenteredBox K)

def totalVariation (f g : Vec d → ℝ) := (∫ x, |f x - g x|) / 2
def distance (f : Vec d → ℝ) :=
  sInf {r : ℝ | ∃ K, CenteredBox K ∧ r = totalVariation f (uniform K)}

def normalize (w : Vec d → ℝ) : Vec d → ℝ := fun x => w x / (∫ y, w y)
def head (x : Vec (d+1)) : ℝ := x 0
def rest (x : Vec (d+1)) : Vec d := fun i => x i.succ
def sectionAt (K : Set (Vec (d+1))) (x : ℝ) : Set (Vec d) :=
  {y | Fin.cons x y ∈ K}
def weighted (K : Set (Vec (d+1))) (V : ℝ → ℝ) :=
  normalize (K.indicator (fun x => exp (-V |head x|)))

def Weight (L : Length) (V : ℝ → ℝ) : Prop :=
  ConvexOn ℝ L.axis V ∧ MonotoneOn V L.axis

structure Axial (K : Set (Vec (d+1))) (b : ℝ) (V : ℝ → ℝ) : Prop where
  dimension : 0 < d
  pos : 0 < b
  body : Body K
  symmetric : Symmetric K
  projection : head '' K = Icc (-b) b
  weight : Weight (.finite b) V

def ParallelClaim : Prop :=
  ∀ (n : ℕ) (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ), Axial K b V →
  (∃ c v : Vec n, ∀ᵐ x ∂volume.restrict (Ioo (-b) b),
    TranslateOf (cube n) (sectionAt K x) (c + x • v)) →
  FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
  (G (weighted K V) = 0 ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧ CenteredBox K)

def EllipsoidClaim : Prop :=
  ∀ (n : ℕ) (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ), Axial K b V →
  ∀ (c v : Vec n), (∀ x ∈ Ioo (-b) b, TranslateOf (ball n) (sectionAt K x) (c + x • v)) →
  FiniteLaw (weighted K V) ∧ G (uniform (ball n)) ≤ G (weighted K V) ∧
  (2 ≤ n → 0 < G (uniform (ball n))) ∧
  (G (weighted K V) = G (uniform (ball n)) ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧
   ((∀ x ∈ Ioo (-b) b, sectionAt K x = (fun y => x • v + y) '' sectionAt K 0) ∨
    (n = 1 ∧ ∀ x ∈ Ioo (-b) b, sectionAt K x =
      (fun y => x • v + (1 - |x| / b) • y) '' sectionAt K 0)))

def EdgeClaim : Prop :=
  ∀ (k n : ℕ) (_ : 0 < k) (_ : 0 < n) (K : Set (Vec k × Vec n)), Body K →
    let Ω := interior (Prod.fst '' K)
    let S := fun x => {y | (x,y) ∈ K}
    Ω ⊆ closure {x ∈ Ω | ∃ c, TranslateOf (cube n) (S x) c} →
    ∃ (A : Vec n ≃ₗ[ℝ] Vec n) (f c : Vec k → Vec n),
      (∀ i, ConcaveOn ℝ Ω (fun x => f x i + c x i) ∧
        ConcaveOn ℝ Ω (fun x => f x i - c x i)) ∧
      ∀ x ∈ Ω, (∀ i, 0 < f x i) ∧ S x =
        (fun s => A (fun i => c x i + s i * f x i)) '' cube n

def PlaneClaim : Prop := ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Vec 2),
  Body K → Symmetric K → Sharp K ∧ distance (uniform K) ≤ C * G (uniform K)

def movingSet (L : Length) (f m : ℝ → Vec d) : Set (Vec (d+1)) :=
  {z | |head z| ∈ L.axis ∧ ∀ i, |rest z i - m (head z) i| ≤ f |head z| i}

structure BoxData (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec d) : Prop where
  dimension : 0 < d
  length : L.valid
  weight : Weight L V
  origin : V 0 = 0
  widths : ∀ i, f 0 i = 1 ∧ (∀ t ∈ L.axis, 0 < f t i) ∧
    ConcaveOn ℝ L.axis (fun t => f t i) ∧ AntitoneOn (fun t => f t i) L.axis
  mass : IntegrableOn (fun t => exp (-V t) * ∏ i, f t i) L.axis

def Compatible (L : Length) (f m : ℝ → Vec d) : Prop :=
  (∀ x : ℝ, |x| ∈ L.axis → m (-x) = -m x) ∧
    ∀ i, ConcaveOn ℝ {x : ℝ | |x| ∈ L.axis} (fun x => f |x| i + m x i) ∧
      ConcaveOn ℝ {x : ℝ | |x| ∈ L.axis} (fun x => f |x| i - m x i)

def Controlled (θ : ℝ) (L : Length) (f m : ℝ → Vec d) : Prop :=
  ∀ i, ConcaveOn ℝ (L.axis ∩ Ioi 0) (fun t => θ * f t i + m t i) ∧
       ConcaveOn ℝ (L.axis ∩ Ioi 0) (fun t => θ * f t i - m t i)

def Shape (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec d) (dims : Fin d → ℕ) : Prop :=
  ∃ b, L = .finite b ∧ (∀ x ∈ L.axis, V x = V 0) ∧
    ((∀ x ∈ L.axis, ∀ i, f x i = 1) ∨
     ∃ j, dims j = 1 ∧ ∀ x ∈ L.axis, ∀ i, f x i = if i = j then 1 - x / b else 1)

def StabilityClaim : Prop :=
  ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
  ∀ (n : ℕ) (L : Length) (V : ℝ → ℝ) (f m : ℝ → Vec n), BoxData L V f → Compatible L f m →
    let Z := weighted (movingSet L f m) V
    let Z₀ := weighted (movingSet L f 0) V
    FiniteLaw Z ∧ FiniteLaw Z₀ ∧ distance Z ≤ C * G Z₀ ∧
    (Controlled θ L f m →
      G Z₀ / 2 ≤ G Z ∧ distance Z ≤ 2*C*G Z ∧
      (G Z = 0 ↔ Shape L V f (fun _ => 1) ∧ ∃ v : Vec n,
        ∀ x : ℝ, |x| ∈ L.axis → m x = x • v))

def commonBend (t : ℝ) (b : Vec d) (m : ℝ → Vec d) : Set (Vec (d+1)) :=
  {z | |head z| ≤ t + 1 ∧ ∀ i,
    |rest z i - m (head z) i| ≤ 1 - b i * max (|head z| - t) 0}

def BendClaim : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (t : ℝ) (_ : 0 ≤ t) (b : Vec n) (_ : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (m : ℝ → Vec n), (∀ x ∈ Icc (-(t+1)) (t+1), m (-x) = -m x) →
    Body (commonBend t b m) → Symmetric (commonBend t b m) → Sharp (commonBend t b m)

end Fibers
end

noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278
open scoped Classical
namespace Fibers

variable {d m n : ℕ}

/-- An axial coordinate and all block coordinates occupy independent slots. -/
abbrev Slots (dims : Fin m → ℕ) := Option (Σ i : Fin m, Fin (dims i))

def productDensity (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec m)
    (dims : Fin m → ℕ) (ρ : ∀ i, Vec (dims i) → ℝ) (e : Slots dims ≃ Fin n) : Vec n → ℝ :=
  normalize fun y =>
    let t := |y (e none)|
    if t ∈ L.axis then
      exp (-V t) * ∏ i, ρ i (fun k => y (e (some ⟨i,k⟩)) / f t i)
    else 0

structure Scales (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec m) (dims : Fin m → ℕ) : Prop where
  factors : 0 < m
  dimensions : ∀ i, 0 < dims i
  length : L.valid
  weight : Weight L V
  origin : V 0 = 0
  widths : ∀ i, f 0 i = 1 ∧ (∀ t ∈ L.axis, 0 < f t i) ∧
    ConcaveOn ℝ L.axis (fun t => f t i) ∧ AntitoneOn (fun t => f t i) L.axis
  mass : IntegrableOn (fun t => exp (-V t) * ∏ i, f t i ^ dims i) L.axis

/-- Theorem 4.1 in joint density coordinates. The conditional scale
Jacobians cancel the powers of the widths in the axial law. -/
def BlocksClaim : Prop :=
  ∀ (k N : ℕ) (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec k) (dims : Fin k → ℕ)
    (ρ : ∀ i, Vec (dims i) → ℝ) (e : Slots dims ≃ Fin N), Scales L V f dims →
    (∀ i, FiniteLaw (ρ i) ∧ Affine.mean (ρ i) = 0) →
    let Z := productDensity L V f dims ρ e
    FiniteLaw Z ∧ ∑ i, G (ρ i) ≤ G Z ∧ (G Z = ∑ i, G (ρ i) ↔ Shape L V f dims)

def BaseDensity (p : Profile d) (x : ℝ) : ℝ :=
  if |x| ∈ p.L.axis then p.h |x| / (2 * p.mass 0) else 0

def jointDensity (p : Profile d) (ρ : ℝ → Vec d → ℝ) (z : Vec (d+1)) :=
  BaseDensity p (head z) * ρ (head z) (rest z)

def S (ρ : ℝ → Vec d → ℝ) (t : ℝ) :=
  (entropy volume (ρ t) + entropy volume (ρ (-t))) / 2

def C (ρ : ℝ → Vec d → ℝ) (t : ℝ) : Mat d :=
  (2 : ℝ)⁻¹ • (Affine.cov (ρ t) + Affine.cov (ρ (-t)))

def meanC (p : Profile d) (ρ : ℝ → Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => p.avg 0 (fun t => C ρ t i j)

structure Conditional (p : Profile d) (ρ : ℝ → Vec d → ℝ) : Prop where
  joint : FiniteLaw (jointDensity p ρ)
  base : Law volume (BaseDensity p)
  fibers : ∀ᵐ x : ℝ, |x| ∈ p.L.axis → FiniteLaw (ρ x)
  mean : ∃ c v : Vec d, ∀ᵐ x : ℝ, |x| ∈ p.L.axis → Affine.mean (ρ x) = c + x • v
  entropies : Integrable (fun x => BaseDensity p x * entropy volume (ρ x))

def MajorantClaim : Prop :=
  ∀ (k : ℕ) (p : Profile k) (ρ : ℝ → Vec k → ℝ), p.Regular → p.Conditions →
    Conditional p ρ → (∀ᵐ t ∂volume.restrict p.L.axis, Real.log (p.h t) + p.V t ≤ S ρ t) →
    ((12 : ℝ) • meanC p ρ).det ≤ (p.A 0).det →
    0 ≤ G (jointDensity p ρ) ∧
      (G (jointDensity p ρ) = 0 ↔
        (∀ᵐ t ∂volume.restrict p.L.axis, Real.log (p.h t) + p.V t = S ρ t) ∧
        ((12 : ℝ) • meanC p ρ).det = (p.A 0).det ∧ p.lhs = p.rhs)

/-- Coordinates consist of the common line followed by the independent bases. -/
def base (K : Set (Vec (d+1))) : Set (Vec d) := rest '' K

def halfChordMean (K : Set (Vec (d+1))) :=
  (∫ y in base K, volume.real {t : ℝ | Fin.cons t y ∈ K}) / (2 * volume.real (base K))

def enlarge (K : Set (Vec (d+1))) (a : ℝ) : Set (Vec (d+1)) :=
  {z | ∃ w ∈ K, rest z = rest w ∧ |head z - head w| ≤ a}

def alongLine (dims : Fin m → ℕ) (K : ∀ i, Set (Vec (dims i + 1)))
    (e : Slots dims ≃ Fin n) : Set (Vec n) :=
  {z | ∃ w : ∀ i, Vec (dims i + 1), (∀ i, w i ∈ K i) ∧
    z (e none) = ∑ i, head (w i) ∧ ∀ i j, z (e (some ⟨i,j⟩)) = rest (w i) j}

def LineClaim : Prop :=
  ∀ (k N : ℕ) (_ : 0 < k) (dims : Fin k → ℕ) (K : ∀ i, Set (Vec (dims i + 1)))
    (e : Slots dims ≃ Fin N), (∀ i, Body (K i) ∧ Symmetric (K i)) →
    let p := ∑ i, halfChordMean (K i)
    let plus := fun i => enlarge (K i) (p - halfChordMean (K i))
    let Z := alongLine dims K e
    (∑ i, G (uniform (plus i))) ≤ G (uniform Z) ∧ ((∀ i, Sharp (plus i)) → Sharp Z)

abbrev PlaneSum (k : ℕ) := Fin k → Vec 2

def difference (v w : Fin m) (a : Fin m → Fin m → Vec 2) : PlaneSum m :=
  Pi.single v (a v w) - Pi.single w (a w v)

/-- A linear quotient described by its surjectivity and exact kernel.
Every ordered edge contributes the same relation up to sign as its reverse. -/
def TreeClaim : Prop :=
  ∀ (k N : ℕ) (T : SimpleGraph (Fin k)) (_ : T.IsTree)
    (K : Fin k → Set (Vec 2)) (a : Fin k → Fin k → Vec 2)
    (Q : PlaneSum k →ₗ[ℝ] Vec N),
    (∀ v, Body (K v) ∧ Symmetric (K v)) → (∀ v w, T.Adj v w → a v w ≠ 0) →
    Function.Surjective Q →
    LinearMap.ker Q = Submodule.span ℝ {r | ∃ v w, T.Adj v w ∧ r = difference v w a} →
    let Z := Q '' {z | ∀ i, z i ∈ K i}
    N = k+1 ∧ Body Z ∧ Sharp Z

end Fibers
end

noncomputable section
open MeasureTheory Set Real
namespace LogConcaveEntropy278
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The isotropic constant in dimension n is (det Cov / volume²)^(1/(2n)). -/
def isotropicConstant (v : ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  (C.det / v ^ 2) ^ ((2 * (Fintype.card ι : ℝ))⁻¹)
end LogConcaveEntropy278
open LogConcaveEntropy278 (isotropicConstant)
namespace Fibers
/-- The isotropic constant for the uniform law in its ambient coordinates. -/
def isotropic {d : ℕ} (B : Set (Vec d)) :=
  isotropicConstant (volume.real B) (LogConcaveEntropy278.Affine.cov (uniform B))

def unitCylinder (d : ℕ) : Set (Vec (d+1)) :=
  {x | |head x| ≤ 1 ∧ rest x ∈ ball d}

def SlicingBox : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (K : Set (Vec (d+1))) (L : ℝ), Body K → Symmetric K →
    head '' K = Icc (-L) L →
    (∃ c v : Vec d, ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TranslateOf (cube d) (sectionAt K x) (c + x • v)) →
    isotropic K ≤ 1 / sqrt 12 ∧ (isotropic K = 1 / sqrt 12 ↔ CenteredBox K)

def SlicingEllipsoid : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (K : Set (Vec (d+1))) (L : ℝ), Body K → Symmetric K →
    head '' K = Icc (-L) L →
    (∃ c v : Vec d, ∀ x ∈ Ioo (-L) L, TranslateOf (ball d) (sectionAt K x) (c + x • v)) →
    isotropic K ≤ isotropic (unitCylinder d) ∧
    (isotropic K = isotropic (unitCylinder d) ↔
      ∃ T : Vec (d+1) ≃ₗ[ℝ] Vec (d+1), K = T '' unitCylinder d) ∧
    (2 ≤ d → isotropic (unitCylinder d) < 1 / sqrt 12)

/-- The scalar uniform specialization uses the natural slot order.
In the second shape exactly one axial pair is a diamond. -/
def IntervalClaim : Prop :=
  ∀ (d : ℕ) (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec d), BoxData L V f →
    let B := movingSet L f 0
    let Z := weighted B V
    FiniteLaw Z ∧ 0 ≤ G Z ∧ (G Z = 0 ↔ Shape L V f (fun _ => 1)) ∧
    (G Z = 0 → Z = uniform B)

/-- Transverse change of basis and change of origin along each chord.
A complement of the fixed line is the graph of a linear functional. -/
def changeComplement {d : ℕ} (B : Vec d ≃ₗ[ℝ] Vec d) (l : Vec d →ₗ[ℝ] ℝ)
    (z : Vec (d+1)) : Vec (d+1) := Fin.cons (head z + l (rest z)) (B (rest z))

def ComplementClaim : Prop :=
  ∀ (d : ℕ) (K : Set (Vec (d+1))), Body K →
    ∀ (B : Vec d ≃ₗ[ℝ] Vec d) (l : Vec d →ₗ[ℝ] ℝ),
      halfChordMean (changeComplement B l '' K) = halfChordMean K
end Fibers
end
