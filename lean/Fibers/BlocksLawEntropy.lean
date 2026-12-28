-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawJoint
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

/-- The log-product formula after multiplication by the density remains valid
where a factor vanishes. -/
theorem mul_log_prod (a : ℝ) (g : Fin m → ℝ) :
    (a * ∏ i, g i) * log (a * ∏ i, g i) =
      log a * (a * ∏ i, g i) + ∑ i, log (g i) * (a * ∏ i, g i) := by
  by_cases h : a * ∏ i, g i = 0
  · simp [h]
  obtain ⟨ha,hg⟩ := mul_ne_zero_iff.mp h
  rw [log_mul ha hg, log_prod (Finset.prod_ne_zero_iff.mp hg), ← Finset.sum_mul]
  ring

theorem entropy_parts {X : Type*} [MeasureSpace X] {a F : X → ℝ} {g : Fin m → X → ℝ}
    (he : ∀ z, F z = a z * ∏ i, g i z)
    (ha : Integrable (fun z => log (a z) * F z))
    (hg : ∀ i, Integrable (fun z => log (g i z) * F z)) :
    Integrable (fun z => F z * log (F z)) ∧
    entropy volume F = -(∫ z, log (a z) * F z) - ∑ i, ∫ z, log (g i z) * F z := by
  have h : (fun z => F z * log (F z)) =
      fun z => log (a z) * F z + ∑ i, log (g i z) * F z := by
    funext z
    rw [he]
    exact mul_log_prod _ (fun i => g i z)
  have hi := integrable_finsetSum Finset.univ (f := fun i z => log (g i z) * F z) (fun i _ => hg i)
  rw [entropy, h]
  refine ⟨ha.add hi, ?_⟩
  rw [integral_add ha hi, integral_finsetSum _ (fun i _ => hg i)]
  ring

theorem rho_log (R : Factors ρ) (i : Fin m) :
    Integrable (fun z => log (ρ i z) * ρ i z) := by
  simpa only [mul_comm] using (R i).1.1.logInt

theorem log_mark (R : Factors ρ) (i : Fin m) :
    ∏ j, ∫ z, mark ρ i (fun y => log (ρ i y)) j z = -entropy volume (ρ i) := by
  rw [mark_mass (fun j => (R j).1.1.mass), entropy, neg_neg]
  simp only [mul_comm]

def factor (f : ℝ → Vec m) (L : Length) (ρ : ∀ i, Vec (dims i) → ℝ)
    (i : Fin m) (z : Space dims) := ρ i (zblock (width L f) z i)

namespace Input
variable (H : Input p f dims) (R : Factors ρ)
include H R

theorem joint_factor (i : Fin m) :
    Integrable (fun z => log (factor f p.L ρ i z) * joint p f ρ z) ∧
    (∫ z, log (factor f p.L ρ i z) * joint p f ρ z) = -entropy volume (ρ i) := by
  let g := mark ρ i (fun y => log (ρ i y))
  have hi := integrable_sep H.width_meas H.width_pos H.weight_meas H.normal.1 (g := g)
    (mark_integrable (fun j => (R j).1.1.integrable) i (rho_log R i))
  have he := integral_sep H.width_pos hi
  have h : sep (width p.L f) (weight p) g =
      fun z => log (factor f p.L ρ i z) * joint p f ρ z := funext (sep_mark _ _ ρ i _)
  rw [h] at hi he
  rw [H.normal.2, one_mul] at he
  exact ⟨hi, he.trans (log_mark R i)⟩

theorem joint_weight :
    Integrable (fun z => log (weight p z.1) * joint p f ρ z) ∧
    (∫ z, log (weight p z.1) * joint p f ρ z) = -p.avg 0 p.V - log (2 * p.mass 0) := by
  obtain ⟨hi, he⟩ := H.axial R H.pot_meas H.potInt
    (fun _ hx => by rw [potential, ite_eq_left hx])
  have hj := (H.joint_integrable R).const_mul (log (2 * p.mass 0))
  have h : (fun z => log (weight p z.1) * joint p f ρ z) =
      fun z => -(potential p z.1 * joint p f ρ z) - log (2 * p.mass 0) * joint p f ρ z := by
    funext z
    by_cases hz : |z.1| ∈ p.L.axis
    · rw [weight, ite_eq_left hz, log_div (exp_pos _).ne' (mul_ne_zero two_ne_zero H.mass.ne'),
        log_exp, potential, ite_eq_left hz]
      ring
    simp [joint, sep, weight, hz]
  rw [h]
  refine ⟨hi.neg.sub hj, ?_⟩
  have hn : Integrable (fun z => -(potential p z.1 * joint p f ρ z)) := hi.neg
  rw [integral_sub hn hj, integral_neg, he, integral_const_mul, H.joint_mass R, mul_one]

theorem joint_entropy :
    Law volume (joint p f ρ) ∧ entropy volume (joint p f ρ) =
      log (2 * p.mass 0) + p.avg 0 p.V + ∑ i, entropy volume (ρ i) := by
  have ha := H.joint_weight R
  obtain ⟨hi, he⟩ := entropy_parts (F := joint p f ρ) (g := factor f p.L ρ)
    (a := fun z => weight p z.1) (fun _ => rfl) ha.1 (fun i => (H.joint_factor R i).1)
  refine ⟨⟨H.joint_nonneg R, H.joint_integrable R, H.joint_mass R, hi⟩, ?_⟩
  simp_rw [he, ha.2, fun i => (H.joint_factor R i).2, Finset.sum_neg_distrib]
  ring

theorem product_entropy (e : Slots dims ≃ Fin N) :
    let Z := productDensity p.L p.V f dims ρ e
    Law volume Z ∧ entropy volume Z =
      log (2 * p.mass 0) + p.avg 0 p.V + ∑ i, entropy volume (ρ i) := by
  let Z := productDensity p.L p.V f dims ρ e
  change Law volume Z ∧ entropy volume Z = _
  obtain ⟨hj, he⟩ := H.joint_entropy R
  have hz : Z ∘ assemble e = joint p f ρ := funext (H.product_apply R e)
  have hl : (fun y => Z y * log (Z y)) ∘ assemble e =
      fun z => joint p f ρ z * log (joint p f ρ z) := by
    funext z
    exact congrArg (fun x : ℝ => x * log x) (congrFun hz z)
  have hm := assemble_preserving e
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := (assemble e).surjective y
    rw [show Z (assemble e z) = _ from congrFun hz z]
    exact hj.nonneg z
  · rw [← hm.integrable_comp_emb (assemble e).measurableEmbedding, hz]
    exact hj.integrable
  · rw [← hm.integral_comp' Z]
    exact (integral_congr_ae (Eventually.of_forall (congrFun hz))).trans hj.mass
  · rw [← hm.integrable_comp_emb (assemble e).measurableEmbedding, hl]
    exact hj.logInt
  · rw [entropy, ← hm.integral_comp' (fun y => Z y * log (Z y))]
    exact (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall (congrFun hl)))).trans he

end Input

/-- Density of the independent scaled factors at height x. Outside the axis,
the extension uses width one and the marginal density is zero. -/
def conditional (L : Length) (f : ℝ → Vec m) (ρ : ∀ i, Vec (dims i) → ℝ)
    (x : ℝ) (y : Blocks dims) :=
  (jac dims (width L f) x)⁻¹ * scaled (width L f) ρ (x,y)

namespace Input
variable (H : Input p f dims) (R : Factors ρ)
include H

theorem jac_pos (x : ℝ) : 0 < jac dims (width p.L f) x :=
  Finset.prod_pos fun i _ => pow_pos (H.width_pos i x) _

theorem disintegration (ρ : ∀ i, Vec (dims i) → ℝ) (x : ℝ) (y : Blocks dims) :
    joint p f ρ (x,y) = BaseDensity p x * conditional p.L f ρ x y := by
  rw [← H.jac_eq, conditional, ← mul_assoc, mul_inv_cancel_right₀ (H.jac_pos x).ne']
  rfl

include R

theorem conditional_factor (x : ℝ) (i : Fin m) :
    Integrable (fun y => log (factor f p.L ρ i (x,y)) * conditional p.L f ρ x y) ∧
    (∫ y, log (factor f p.L ρ i (x,y)) * conditional p.L f ρ x y) = -entropy volume (ρ i) := by
  let g := mark ρ i (fun y => log (ρ i y))
  let J := jac dims (width p.L f) x
  have hi := integrable_scaled_slice H.width_pos (g := g)
    (mark_integrable (fun j => (R j).1.1.integrable) i (rho_log R i)) x
  have he : (fun y => log (factor f p.L ρ i (x,y)) * conditional p.L f ρ x y) =
      fun y => J⁻¹ * scaled (width p.L f) g (x,y) := by
    funext y
    rw [conditional, mul_left_comm]
    exact congrArg (J⁻¹ * ·) (mark_prod ρ i (fun u => log (ρ i u))
      (zblock (width p.L f) (x,y))).symm
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, scaled_slice H.width_pos]
  exact (inv_mul_cancel_left₀ (H.jac_pos x).ne' _).trans (log_mark R i)

theorem conditional_entropy (x : ℝ) :
    Law volume (conditional p.L f ρ x) ∧
    entropy volume (conditional p.L f ρ x) =
      (∑ i, entropy volume (ρ i)) + ∑ i, (dims i : ℝ) * log (width p.L f x i) := by
  let J := jac dims (width p.L f) x
  have hJ := H.jac_pos x
  have hi : Integrable (conditional p.L f ρ x) :=
    (integrable_scaled_slice H.width_pos (fun i => (R i).1.1.integrable) x).const_mul J⁻¹
  have hm : (∫ y, conditional p.L f ρ x y) = 1 := by
    unfold conditional
    rw [integral_const_mul, scaled_slice H.width_pos,
      Finset.prod_eq_one (fun i _ => (R i).1.1.mass), mul_one, inv_mul_cancel₀ hJ.ne']
  obtain ⟨hl,he⟩ := entropy_parts (F := conditional p.L f ρ x) (a := fun _ => J⁻¹)
    (g := fun i y => factor f p.L ρ i (x,y)) (fun _ => rfl)
    (hi.const_mul _) (fun i => (H.conditional_factor R x i).1)
  have hn (y) : 0 ≤ conditional p.L f ρ x y := mul_nonneg (inv_nonneg.mpr hJ.le)
    (Finset.prod_nonneg fun i _ => (R i).1.1.nonneg _)
  refine ⟨⟨hn, hi, hm, hl⟩, ?_⟩
  have hj : log J = ∑ i, (dims i : ℝ) * log (width p.L f x i) := by
    unfold J jac
    rw [log_prod (fun i _ => pow_ne_zero _ (H.width_pos i x).ne')]
    simp only [log_pow]
  simp_rw [he, integral_const_mul, hm, mul_one, log_inv, hj,
    fun i => (H.conditional_factor R x i).2, Finset.sum_neg_distrib]
  ring

end Input

end Fibers.BlocksLaw
