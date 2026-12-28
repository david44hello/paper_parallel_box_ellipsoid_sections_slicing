-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawEntropy
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

theorem zblock_coord (s : ℝ → Vec m) (hs : ∀ i x, 0 < s x i)
    (z : Space dims) (i : Fin m) (j : Fin (dims i)) :
    s z.1 i * zblock s z i j = z.2 i j := by
  rw [zblock, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hs i _).ne']

theorem factor_cov (R : Factors ρ) (i : Fin m) (j k : Fin (dims i)) :
    (∫ y, y j * y k * ρ i y) = Affine.cov (ρ i) j k := by
  simp [Affine.cov, (R i).2]

namespace Input

variable (H : Input p f dims) (R : Factors ρ)
include H R

theorem second_axis :
    Integrable (fun z => z.1 ^ 2 * joint p f ρ z) ∧
    (∫ z, z.1 ^ 2 * joint p f ρ z) = p.avg 0 (fun t => t^2) :=
  H.axial R (by fun_prop) H.second (fun x _ => (sq_abs x).symm)

/-- Same-block raw second moments acquire the mean squared width. -/
theorem second_block (i : Fin m) (j k : Fin (dims i)) :
    Integrable (fun z => z.2 i j * z.2 i k * joint p f ρ z) ∧
    (∫ z, z.2 i j * z.2 i k * joint p f ρ z) =
      p.avg 0 (fun t => f t i ^ 2) * Affine.cov (ρ i) j k := by
  let s := width p.L f
  let q := fun y : Vec (dims i) => y j * y k
  let a := fun x => s x i ^ 2
  let w := fun x => weight p x * a x
  have hi := Affine.integrable_coord_mul (R i).1.1 (R i).1.2.1 j k
  obtain ⟨hw,he⟩ := H.base_test (u := a) (H.widthInt i) (fun x hx => by
    simp only [a, s, width, ite_eq_left hx])
  have hint := integrable_sep (w := w) H.width_meas H.width_pos
    (H.weight_meas.mul ((H.width_meas i).pow_const 2)) hw
    (g := mark ρ i q) (mark_integrable (fun l => (R l).1.1.integrable) i hi)
  have hmass := integral_sep H.width_pos hint
  have hz : sep s w (mark ρ i q) = fun z => z.2 i j * z.2 i k * joint p f ρ z := by
    funext z
    rw [sep_mark, show sep s w ρ z = _ from sep_mul s a (weight p) ρ z]
    change (zblock s z i j * zblock s z i k) * (s z.1 i ^ 2 * joint p f ρ z) = _
    calc
      _ = (s z.1 i * zblock s z i j) * (s z.1 i * zblock s z i k) * joint p f ρ z := by ring
      _ = _ := by rw [zblock_coord s H.width_pos, zblock_coord s H.width_pos]
  have hh : (∫ x, w x * jac dims s x) = _ := he
  change Integrable (sep s w (mark ρ i q)) at hint
  change (∫ z, sep s w (mark ρ i q) z) = (∫ x, w x * jac dims s x) * _ at hmass
  rw [hz] at hint hmass
  rw [hh, mark_mass (fun l => (R l).1.1.mass)] at hmass
  exact ⟨hint, hmass.trans (congrArg (_ * ·) (factor_cov R i j k))⟩

theorem second_moments (e : Slots dims ≃ Fin N) :
    Affine.FiniteSecondMoments (productDensity p.L p.V f dims ρ e) := by
  intro k
  obtain ⟨a, rfl⟩ := e.surjective k
  rw [H.assemble_integrable R e (fun z => z (e a)^2)]
  cases a with
  | none => simp only [assembled, lookup]; exact (H.second_axis R).1
  | some ij =>
    simp only [assembled, lookup, sq]
    exact (H.second_block R ij.1 ij.2 ij.2).1

/-- A coordinate from a centered block integrates to zero even after marking
another block. This covers both mixed blocks and mixed axial moments. -/
theorem centered_slice (i : Fin m) (j : Fin (dims i))
    (g : ∀ k, Vec (dims k) → ℝ) (hg : g i = ρ i) (x : ℝ) :
    (∫ y : Blocks dims, y i j * scaled (width p.L f) g (x,y)) = 0 := by
  let s := width p.L f
  let a := mark g i (fun y => y j)
  have he (y : Blocks dims) : y i j * scaled s g (x,y) = s x i * scaled s a (x,y) := by
    have ht : scaled s a (x,y) = zblock s (x,y) i j * scaled s g (x,y) :=
      mark_prod _ _ _ (zblock s (x,y))
    rw [ht, ← mul_assoc]
    exact congrArg (· * _) (zblock_coord s H.width_pos (x,y) i j).symm
  change (∫ y : Blocks dims, y i j * scaled s g (x,y)) = 0
  simp_rw [he, integral_const_mul]
  rw [scaled_slice (s := s) H.width_pos a]
  have hz : (∫ y, a i y) = 0 := by
    unfold a mark
    rw [Function.update_self, hg]
    exact congrFun (R i).2 j
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, mul_zero]

theorem centered_axis :
    (∫ z, z.1 * joint p f ρ z) = 0 := by
  have hi : Integrable (fun z => z.1 * joint p f ρ z) := by
    have h := H.joint_entropy R
    refine ((H.second_axis R).1.add h.1.integrable).mono'
      (measurable_fst.aestronglyMeasurable.mul h.1.integrable.aestronglyMeasurable) ?_
    refine ae_of_all _ fun z => ?_
    have hn := H.joint_nonneg R z
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    have he : |z.1| ≤ z.1^2 + 1 := by
      nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1, abs_nonneg z.1]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right he hn
  refine (integral_prod _ hi).trans ?_
  have ht (x : ℝ) : (∫ y, x * joint p f ρ (x,y)) = x * BaseDensity p x := by
    simp_rw [H.disintegration ρ, integral_const_mul, (H.conditional_entropy R x).1.mass, mul_one]
  simp_rw [ht]
  let q (x : ℝ) := x * BaseDensity p x
  have he (x) : q (-x) = -q x := by simp only [q, BaseDensity, abs_neg, neg_mul]
  have hn : (∫ x, q (-x)) = ∫ x, q x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding q
  simp_rw [he, integral_neg] at hn
  exact eq_zero_of_neg_eq hn

theorem mean_zero (e : Slots dims ≃ Fin N) :
    Affine.mean (productDensity p.L p.V f dims ρ e) = 0 := by
  let Z := productDensity p.L p.V f dims ρ e
  funext k
  obtain ⟨a, rfl⟩ := e.surjective k
  have hg := Affine.integrable_coord (H.product_entropy R e).1 (H.second_moments R e) (e a)
  have hi := (H.assemble_integrable R e (fun y => y (e a))).mp hg
  change (∫ y, y (e a) * Z y) = 0
  refine (H.assemble_int R e (fun y => y (e a))).trans ?_
  simp only [assembled] at hi ⊢
  cases a with
  | none => exact H.centered_axis R
  | some ij =>
    refine (integral_prod _ hi).trans ?_
    have ht (x : ℝ) : (∫ y : Blocks dims, y ij.1 ij.2 * joint p f ρ (x,y)) = 0 := by
      simp only [joint, sep, mul_left_comm _ (weight p x)]
      rw [integral_const_mul, H.centered_slice R ij.1 ij.2 ρ rfl, mul_zero]
    simp only [lookup, ht, integral_zero]

end Input

end Fibers.BlocksLaw
