-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawAxis
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

def zblock (s : ℝ → Vec m) (z : Space dims) (i : Fin m) := (s z.1 i)⁻¹ • z.2 i

/-- Insert an observable into just one factor. -/
def mark (g : ∀ i, Vec (dims i) → ℝ) (i : Fin m) (q : Vec (dims i) → ℝ) :
    ∀ j, Vec (dims j) → ℝ :=
  Function.update g i (fun u => q u * g i u)

theorem mark_prod (g : ∀ i, Vec (dims i) → ℝ) (i : Fin m) (q : Vec (dims i) → ℝ)
    (y : Blocks dims) :
    ∏ j, mark g i q j (y j) = q (y i) * ∏ j, g j (y j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => g j (y j)) (Finset.mem_univ i)]
  rw [mark, Function.update_self, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem mark_integrable {g : ∀ i, Vec (dims i) → ℝ} (hg : ∀ i, Integrable (g i))
    (i : Fin m) {q : Vec (dims i) → ℝ} (hq : Integrable (fun u => q u * g i u)) :
    ∀ j, Integrable (mark g i q j) := by
  intro j
  by_cases he : j = i
  · subst j; rw [mark, Function.update_self]; exact hq
  rw [mark, Function.update_of_ne he]
  exact hg j

theorem mark_mass {g : ∀ i, Vec (dims i) → ℝ} (hg : ∀ i, (∫ y, g i y) = 1)
    (i : Fin m) (q : Vec (dims i) → ℝ) :
    ∏ j, ∫ y, mark g i q j y = ∫ y, q y * g i y := by
  rw [Finset.prod_eq_single i]
  · rw [mark, Function.update_self]
  · intro j _ hj
    rw [mark, Function.update_of_ne hj, hg]
  · simp

def joint (p : Profile d) (f : ℝ → Vec m) (ρ : ∀ i, Vec (dims i) → ℝ) :=
  sep (width p.L f) (weight p) ρ

theorem sep_mark (s : ℝ → Vec m) (w : ℝ → ℝ) (g : ∀ i, Vec (dims i) → ℝ)
    (i : Fin m) (q : Vec (dims i) → ℝ) (z : Space dims) :
    sep s w (mark g i q) z = q (zblock s z i) * sep s w g z := by
  unfold sep scaled
  exact (congrArg (w z.1 * ·) (mark_prod g i q (zblock s z))).trans (mul_left_comm _ _ _)

theorem sep_mul (s : ℝ → Vec m) (a w : ℝ → ℝ) (g : ∀ i, Vec (dims i) → ℝ) (z : Space dims) :
    sep s (fun x => w x * a x) g z = a z.1 * sep s w g z := by
  unfold sep
  ring

abbrev Factors (ρ : ∀ i, Vec (dims i) → ℝ) : Prop :=
  ∀ i, FiniteLaw (ρ i) ∧ Affine.mean (ρ i) = 0

namespace Input

variable (H : Input p f dims) (R : Factors ρ)
include H R

theorem joint_integrable : Integrable (joint p f ρ) :=
  integrable_sep H.width_meas H.width_pos H.weight_meas H.normal.1
    (fun i => (R i).1.1.integrable)

theorem joint_mass : (∫ z, joint p f ρ z) = 1 := by
  rw [show (∫ z, joint p f ρ z) = _ from integral_sep H.width_pos (H.joint_integrable R),
    H.normal.2, Finset.prod_eq_one (fun i _ => (R i).1.1.mass), one_mul]

theorem joint_nonneg (z : Space dims) : 0 ≤ joint p f ρ z := by
  have hp := H.mass
  apply mul_nonneg _ (Finset.prod_nonneg fun i _ => (R i).1.1.nonneg _)
  unfold weight
  split <;> positivity

/-- The new joint density agrees pointwise with the actual normalized definition,
including zeros on and beyond the excluded endpoint. -/
theorem product_apply (e : Slots dims ≃ Fin N) (z : Space dims) :
    productDensity p.L p.V f dims ρ e (assemble e z) = joint p f ρ z := by
  let w (y : Vec N) := if |y (e none)| ∈ p.L.axis then
    exp (-p.V |y (e none)|) * ∏ i, ρ i (fun k => y (e (some ⟨i,k⟩)) / f |y (e none)| i)
    else 0
  have he (u : Space dims) : w (assemble e u) = (2 * p.mass 0) * joint p f ρ u := by
    simp only [w, assembled, lookup, joint, sep, scaled, weight, width]
    split
    · have heq (i : Fin m) :
          (fun j => u.2 i j / f |u.1| i) = (f |u.1| i)⁻¹ • u.2 i := by
        funext j; simp [div_eq_mul_inv, mul_comm]
      simp_rw [heq]
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero H.mass.ne')]
    · simp
  have hi : (∫ y, w y) = 2 * p.mass 0 := by
    rw [← (assemble_preserving e).integral_comp' w]
    simp_rw [he, integral_const_mul, H.joint_mass R, mul_one]
  change w (assemble e z) / (∫ y, w y) = _
  rw [he, hi, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero H.mass.ne')]

theorem assemble_int (e : Slots dims ≃ Fin N) (q : Vec N → ℝ) :
    (∫ y, q y * productDensity p.L p.V f dims ρ e y) =
      ∫ z, q (assemble e z) * joint p f ρ z := by
  rw [← (assemble_preserving e).integral_comp' (fun y => q y * productDensity p.L p.V f dims ρ e y)]
  simp_rw [H.product_apply R e]

theorem assemble_integrable (e : Slots dims ≃ Fin N) (q : Vec N → ℝ) :
    Integrable (fun y => q y * productDensity p.L p.V f dims ρ e y) ↔
      Integrable (fun z => q (assemble e z) * joint p f ρ z) := by
  rw [← (assemble_preserving e).integrable_comp_emb (assemble e).measurableEmbedding]
  simp only [Function.comp_def, H.product_apply R e]

/-- General scalar test depending on height alone. -/
theorem axial {u q : ℝ → ℝ} (hu : Measurable u)
    (hq : IntegrableOn (fun t => p.h t * q t) p.L.axis)
    (he : ∀ x : ℝ, |x| ∈ p.L.axis → u x = q |x|) :
    Integrable (fun z => u z.1 * joint p f ρ z) ∧
      (∫ z, u z.1 * joint p f ρ z) = p.avg 0 q := by
  obtain ⟨hi, hi'⟩ := H.base_test hq he
  have h := integrable_sep H.width_meas H.width_pos (H.weight_meas.mul hu) hi
    (g := ρ) (fun i => (R i).1.1.integrable)
  have heq := integral_sep H.width_pos h
  simp only [Pi.mul_apply] at heq
  rw [hi', Finset.prod_eq_one (fun i _ => (R i).1.1.mass), mul_one] at heq
  have hf : sep (width p.L f) (weight p * u) ρ =
      fun z => u z.1 * joint p f ρ z := funext (sep_mul _ u (weight p) ρ)
  rw [hf] at h heq
  exact ⟨h, heq⟩

end Input

end Fibers.BlocksLaw
