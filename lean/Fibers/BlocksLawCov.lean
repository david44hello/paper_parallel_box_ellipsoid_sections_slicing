-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawMoments
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

open scoped Matrix

/-- Reindex just the coordinates. No positivity conclusion is assumed here. -/
def C (p : Profile d) (f : ℝ → Vec m) (ρ : ∀ i, Vec (dims i) → ℝ) (e : Slots dims ≃ Fin N) :=
  (Affine.cov (productDensity p.L p.V f dims ρ e)).submatrix e e

/-- The quadratic form is the integral of a square times the density. -/
theorem cov_psd {g : Vec N → ℝ} (hl : Law volume g) (hm : Affine.FiniteSecondMoments g) :
    (Affine.cov g).PosSemidef := by
  let v (x : Vec N) := x - Affine.mean g
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    simp only [star_trivial, Affine.cov, Matrix.of_apply, mul_comm]
  intro w
  have hi (i j : Fin N) :=
    ((Affine.integrable_shifted_mul hl hm (Affine.mean g) i j).mul_const (w j)).const_mul (w i)
  have he : (∫ x, (∑ i, w i * v x i) ^ 2 * g x) = star w ⬝ᵥ (Affine.cov g).mulVec w := by
    have hh (x : Vec N) : (∑ i, w i * v x i) ^ 2 * g x =
        ∑ i, ∑ j, w i * ((v x i * v x j * g x) * w j) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hh]
    unfold v
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, integral_mul_const]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, Affine.cov, Matrix.of_apply]
  rw [← he]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hl.nonneg x)

namespace Input
variable (H : Input p f dims) (R : Factors ρ) (e : Slots dims ≃ Fin N)
include H R

theorem entry (a b : Slots dims) :
    Integrable (fun z => lookup z a * lookup z b * joint p f ρ z) ∧
      C p f ρ e a b = ∫ z, lookup z a * lookup z b * joint p f ρ z := by
  have hi := (H.assemble_integrable R e (fun y => y (e a) * y (e b))).mp
    (Affine.integrable_coord_mul (H.product_entropy R e).1 (H.second_moments R e) _ _)
  have he := H.assemble_int R e (fun y => y (e a) * y (e b))
  simp only [assembled] at hi he
  refine ⟨hi, ?_⟩
  simp only [C, Matrix.submatrix_apply, Affine.cov, Matrix.of_apply, H.mean_zero R e, sub_zero]
  exact he

theorem cov_axis : C p f ρ e none none = p.avg 0 (fun t => t^2) := by
  rw [(H.entry R e none none).2]
  simpa only [lookup, sq] using (H.second_axis R).2

theorem cov_block (i : Fin m) (j k : Fin (dims i)) :
    C p f ρ e (some ⟨i,j⟩) (some ⟨i,k⟩) =
      p.avg 0 (fun t => f t i ^ 2) * Affine.cov (ρ i) j k :=
  (H.entry R e _ _).2.trans (H.second_block R i j k).2

theorem cov_cross_axis (i : Fin m) (j : Fin (dims i)) :
    C p f ρ e (some ⟨i,j⟩) none = 0 := by
  obtain ⟨hi, he⟩ := H.entry R e (some ⟨i,j⟩) none
  refine he.trans ((integral_prod _ hi).trans ?_)
  have ht (x : ℝ) : (∫ y : Blocks dims, y i j * x * joint p f ρ (x,y)) = 0 := by
    have hh (y : Blocks dims) : y i j * x * joint p f ρ (x,y) =
        x * weight p x * (y i j * scaled (width p.L f) ρ (x,y)) := by
      simp only [joint, sep]; ring
    simp_rw [hh, integral_const_mul, H.centered_slice R i j ρ rfl, mul_zero]
  simp only [lookup, ht, integral_zero]

theorem cov_cross (i l : Fin m) (hil : i ≠ l) (j : Fin (dims i)) (k : Fin (dims l)) :
    C p f ρ e (some ⟨i,j⟩) (some ⟨l,k⟩) = 0 := by
  obtain ⟨hi, he⟩ := H.entry R e (some ⟨i,j⟩) (some ⟨l,k⟩)
  refine he.trans ((integral_prod _ hi).trans ?_)
  let s := width p.L f
  let g := mark ρ l (fun y => y k)
  have hg : g i = ρ i := Function.update_of_ne hil _ _
  have ht (x : ℝ) : (∫ y : Blocks dims, y i j * y l k * joint p f ρ (x,y)) = 0 := by
    have hh (y : Blocks dims) : y i j * y l k * joint p f ρ (x,y) =
        weight p x * s x l * (y i j * scaled s g (x,y)) := by
      have he' : scaled s g (x,y) = zblock s (x,y) l k * scaled s ρ (x,y) :=
        mark_prod _ _ _ (zblock s (x,y))
      rw [he']
      have heq : s x l * zblock s (x,y) l k = y l k := zblock_coord s H.width_pos (x,y) l k
      change y i j * y l k * (weight p x * scaled s ρ (x,y)) = _
      linear_combination -y i j * weight p x * scaled s ρ (x,y) * heq
    simp_rw [hh, integral_const_mul]
    exact (congrArg (weight p x * s x l * ·) (H.centered_slice R i j g hg x)).trans (mul_zero _)
  simp only [lookup, ht, integral_zero]

end Input

end Fibers.BlocksLaw
