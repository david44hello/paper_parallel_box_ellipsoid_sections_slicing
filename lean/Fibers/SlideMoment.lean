-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Inputs.Published
@[expose] public section
noncomputable section

open Set MeasureTheory LogConcaveEntropy278 Fibers.Plane
open scoped Classical

namespace Fibers.Slide

/-! The planar moment calculation is independent of the polygon construction.
We integrate over two independent copies of Lebesgue measure on the body.
In the determinant the quadratic term of a parallel motion vanishes, so
convexity follows before integration. -/

def pairMeasure (K : Region) : Measure (Vec 2 × Vec 2) :=
  (volume.restrict K).prod (volume.restrict K)

def cross (x y : Vec 2) : ℝ := x 0 * y 1 - x 1 * y 0
def squareArea (z : Vec 2 × Vec 2) := cross z.1 z.2 ^ 2

def productCoord (i j : Fin 2) (x : Vec 2) := x i * x j

variable {K : Region}

theorem mean_zero (hK : CubeLocal.Body K) : Affine.mean (Fibers.uniform K) = 0 := by
  have even (x : Vec 2) : Fibers.uniform K (-x) = Fibers.uniform K x := by
    have h : -x ∈ K ↔ x ∈ K := ⟨fun hx => by simpa using hK.symm _ hx, hK.symm _⟩
    simp [Fibers.uniform, indicator, h]
  funext i
  change (∫ x, x i * Fibers.uniform K x) = 0
  have e := integral_neg_eq_self (fun x : Vec 2 => x i * Fibers.uniform K x) volume
  simp only [Pi.neg_apply, even, neg_mul, integral_neg] at e
  linarith

theorem entry (hK : CubeLocal.Body K) (i j : Fin 2) :
    Affine.cov (Fibers.uniform K) i j =
    (∫ x in K, productCoord i j x) * (volume.real K)⁻¹ := by
  simp only [Affine.cov, Matrix.of_apply, mean_zero hK, sub_zero]
  have h : (fun x : Vec 2 => x i * x j * Fibers.uniform K x) =
      K.indicator (fun x => productCoord i j x * (volume.real K)⁻¹) := by
    ext x
    by_cases hx : x ∈ K <;> simp [Fibers.uniform, hx, productCoord]
  rw [h, integral_indicator hK.compact.measurableSet, integral_mul_const]

theorem pair_integrable (hK : IsCompact K) {g : Vec 2 × Vec 2 → ℝ} (hg : Continuous g) :
    Integrable g (pairMeasure K) := by
  rw [pairMeasure, Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (hK.prod hK)

/-- Expanding the square and separating the two factors gives twice the
determinant of the matrix of unnormalized second moments. -/
theorem integral_squareArea (hK : IsCompact K) :
    (∫ z, squareArea z ∂pairMeasure K) =
      2 * ((∫ x in K, productCoord 0 0 x) * (∫ x in K, productCoord 1 1 x) -
        (∫ x in K, productCoord 0 1 x) * (∫ x in K, productCoord 1 0 x)) := by
  let f := productCoord 0 0
  let g := productCoord 1 1
  let h := productCoord 0 1
  let j := productCoord 1 0
  have e : squareArea = fun z => f z.1 * g z.2 + g z.1 * f z.2 - 2 * (h z.1 * j z.2) := by
    funext z
    unfold squareArea cross f g h j productCoord
    ring
  have hp (i k : Fin 2) : Integrable (productCoord i k) (volume.restrict K) :=
    (show Continuous (productCoord i k) by unfold productCoord; fun_prop).continuousOn.integrableOn_compact hK
  have fg := (hp 0 0).mul_prod (hp 1 1)
  have gf := (hp 1 1).mul_prod (hp 0 0)
  have hj := (hp 0 1).mul_prod (hp 1 0)
  rw [e, pairMeasure]
  dsimp only [f, g, h, j]
  rw [integral_sub, integral_add fg gf, integral_const_mul, integral_prod_mul,
    integral_prod_mul, integral_prod_mul]
  · ring
  · exact fg.add gf
  · exact hj.const_mul 2

theorem objective_integral (hK : CubeLocal.Body K) :
    objective K = (∫ z, squareArea z ∂pairMeasure K) / (2 * (volume.real K)^4) := by
  rw [objective, Matrix.det_fin_two, entry hK, entry hK, entry hK, entry hK,
    integral_squareArea hK.compact]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Arbitrary parallel motion. The speed need not be an affine function. -/
def motion (d : Vec 2) (v : Vec 2 → ℝ) (t : ℝ) (x : Vec 2) := x + (t * v x) • d

def movedArea (d : Vec 2) (v : Vec 2 → ℝ) (t : ℝ) (z : Vec 2 × Vec 2) :=
  squareArea (Prod.map (motion d v t) (motion d v t) z)

theorem cross_motion (d : Vec 2) (v : Vec 2 → ℝ) (t : ℝ) (x y : Vec 2) :
    cross (motion d v t x) (motion d v t y) =
      cross x y + t * (v x * cross d y + v y * cross x d) := by
  simp only [motion, cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem movedArea_le (d : Vec 2) (v : Vec 2 → ℝ) (s t : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z : Vec 2 × Vec 2) :
    movedArea d v (a*s + b*t) z ≤ a * movedArea d v s z + b * movedArea d v t z := by
  have sq (x y : ℝ) : (a * x + b * y)^2 ≤ a * x^2 + b * y^2 := by
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    linear_combination h + (a * x^2 + b * y^2) * hab
  simp only [movedArea, squareArea, Prod.map_fst, Prod.map_snd, cross_motion]
  have affine (u w : ℝ) : (u + (a*s + b*t)*w)^2 ≤ a * (u + s*w)^2 + b * (u + t*w)^2 := by
    rw [show u + (a*s + b*t)*w = a * (u + s*w) + b * (u + t*w) by
      linear_combination -u * hab]
    exact sq _ _
  exact affine _ _

theorem movedArea_integrable (hK : IsCompact K) (d : Vec 2) {v : Vec 2 → ℝ}
    (hv : Continuous v) (t : ℝ) : Integrable (movedArea d v t) (pairMeasure K) := by
  apply pair_integrable hK
  unfold movedArea squareArea cross motion
  simp only [Prod.map_fst, Prod.map_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- Convexity for any parallel motion of symmetric bodies with a continuous
speed and measure-preserving transport of the original body. -/
theorem objective_convex {D : Set ℝ} (hD : Convex ℝ D) (hK : IsCompact K)
    (d : Vec 2) {v : Vec 2 → ℝ} (hv : Continuous v) {P : ℝ → Region}
    (hb : ∀ t ∈ D, CubeLocal.Body (P t))
    (ha : ∀ t ∈ D, volume.real (P t) = volume.real K)
    (hm : ∀ t ∈ D, MeasurePreserving (motion d v t) (volume.restrict K) (volume.restrict (P t)))
    (he : ∀ t ∈ D, MeasurableEmbedding (motion d v t)) :
    ConvexOn ℝ D (fun t => objective (P t)) := by
  have eq (t : ℝ) (ht : t ∈ D) :
      objective (P t) = (∫ z, movedArea d v t z ∂pairMeasure K) / (2 * (volume.real K)^4) := by
    rw [objective_integral (hb t ht), ha t ht]
    have m := hm t ht
    have e := he t ht
    exact congrArg (fun r : ℝ => r / (2 * (volume.real K)^4))
      ((m.prod m).integral_comp (e.prodMap e) squareArea).symm
  have hi := movedArea_integrable hK d hv
  refine ⟨hD, ?_⟩
  intro s hs t ht a b h₁ h₂ h
  have hst : a*s + b*t ∈ D := hD hs ht h₁ h₂ h
  have hle : (∫ z, movedArea d v (a*s+b*t) z ∂pairMeasure K) ≤
      a * (∫ z, movedArea d v s z ∂pairMeasure K) + b * (∫ z, movedArea d v t z ∂pairMeasure K) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hi s).const_mul a) ((hi t).const_mul b)]
    exact integral_mono (hi _) (((hi s).const_mul a).add ((hi t).const_mul b))
      (movedArea_le d v s t h₁ h₂ h)
  simp only [smul_eq_mul, eq _ hs, eq _ ht, eq _ hst]
  rw [← mul_div_assoc, ← mul_div_assoc b, ← add_div]
  exact div_le_div_of_nonneg_right hle (by positivity)

end Fibers.Slide
