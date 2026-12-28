-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawProduct
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

/-- One-dimensional input to the probability calculation. No information about
the profile matrix or rigidity is needed here. -/
structure Input (p : Profile d) (f : ℝ → Vec m) (dims : Fin m → ℕ) : Prop where
  scales : Scales p.L p.V f dims
  density : ∀ t ∈ p.L.axis, p.h t = exp (-p.V t) * ∏ i, f t i ^ dims i
  mass : 0 < p.mass 0
  second : IntegrableOn (fun t => p.h t * t^2) p.L.axis
  potInt : IntegrableOn (fun t => p.h t * p.V t) p.L.axis

def width (L : Length) (f : ℝ → Vec m) (x : ℝ) : Vec m :=
  if |x| ∈ L.axis then f |x| else 1

def potential (p : Profile d) (x : ℝ) := if |x| ∈ p.L.axis then p.V |x| else 0

def weight (p : Profile d) (x : ℝ) :=
  if |x| ∈ p.L.axis then exp (-p.V |x|) / (2 * p.mass 0) else 0

theorem axis_meas (L : Length) : MeasurableSet L.axis := by
  cases L
  · exact measurableSet_Ico
  · exact measurableSet_Ici

theorem axis_nonneg {L : Length} {t : ℝ} (ht : t ∈ L.axis) : 0 ≤ t := by
  cases L
  · exact ht.1
  · exact ht

theorem reflect {L : Length} {g : ℝ → ℝ} (h : IntegrableOn g L.axis) :
    Integrable (fun x : ℝ => L.axis.indicator g |x|) ∧
      (∫ x : ℝ, L.axis.indicator g |x|) = 2 * ∫ t in L.axis, g t := by
  let q := L.axis.indicator g
  have hi : Integrable q := h.integrable_indicator (axis_meas L)
  have hn : Integrable (fun x => q (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hi
  have he : (fun x : ℝ => L.axis.indicator g |x|) =ᵐ[volume] (fun x => q x + q (-x)) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h : x ∉ L.axis := fun h => hx.not_ge (axis_nonneg h)
      simp only [abs_of_neg hx, q, indicator_of_notMem h, zero_add]
    · have h : -x ∉ L.axis := fun h => (neg_lt_zero.mpr hx).not_ge (axis_nonneg h)
      simp only [abs_of_pos hx, q, indicator_of_notMem h, add_zero]
  refine ⟨(hi.add hn).congr he.symm, ?_⟩
  have heq : (∫ x, q (-x)) = ∫ x, q x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding q
  rw [integral_congr_ae he, integral_add hi hn, heq, ← two_mul, integral_indicator (axis_meas L)]

namespace Input

variable (H : Input p f dims)
include H

theorem hInt : IntegrableOn p.h p.L.axis :=
  H.scales.mass.congr_fun (fun x hx => (H.density x hx).symm) (axis_meas _)

theorem hPos (x : ℝ) (hx : x ∈ p.L.axis) : 0 < p.h x := by
  rw [H.density x hx]
  exact mul_pos (exp_pos _) (Finset.prod_pos fun i _ =>
    pow_pos ((H.scales.widths i).2.1 _ hx) _)

theorem width_pos (i : Fin m) (x : ℝ) : 0 < width p.L f x i := by
  unfold width
  split
  · next hx => exact (H.scales.widths i).2.1 _ hx
  · exact zero_lt_one

theorem width_meas (i : Fin m) : Measurable (fun x => width p.L f x i) := by
  have ha : Antitone (fun t : p.L.axis => f t i) :=
    fun t u htu => (H.scales.widths i).2.2.2 t.property u.property htu
  have hm := (ha.measurable.dite (g := fun _ => (1:ℝ)) measurable_const (axis_meas p.L )).comp (measurable_id (α := ℝ)).abs
  convert hm using 1
  funext t
  simp only [width, Function.comp_apply, id_eq]
  split <;> rfl

theorem pot_meas : Measurable (potential p) := by
  have ha : Monotone (fun t : p.L.axis => p.V t) :=
    fun t u htu => H.scales.weight.2 t.property u.property htu
  exact (ha.measurable.dite (g := fun _ => (0:ℝ)) measurable_const
    (axis_meas p.L)).comp (measurable_id (α := ℝ)).abs

theorem weight_meas : Measurable (weight p) := by
  have he : weight p = fun x => if |x| ∈ p.L.axis then
      exp (-potential p x) / (2 * p.mass 0) else 0 := by
    funext x
    by_cases h : |x| ∈ p.L.axis <;> simp [weight, potential, h]
  rw [he]
  exact Measurable.ite ((axis_meas _).preimage (measurable_id.abs))
    (H.pot_meas.neg.exp.div_const _) measurable_const

theorem jac_eq (x : ℝ) : weight p x * jac dims (width p.L f) x = BaseDensity p x := by
  unfold weight BaseDensity jac width
  split
  · next h => rw [H.density _ h]; ring
  · exact zero_mul _

theorem base_test {u : ℝ → ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn (fun t => p.h t * q t) p.L.axis)
    (hu : ∀ x : ℝ, |x| ∈ p.L.axis → u x = q |x|) :
    Integrable (fun x => (weight p x * u x) * jac dims (width p.L f) x) ∧
    (∫ x, (weight p x * u x) * jac dims (width p.L f) x) = p.avg 0 q := by
  have he : (fun x => (weight p x * u x) * jac dims (width p.L f) x) =
      fun x => p.L.axis.indicator (fun t => p.h t * q t) |x| / (2 * p.mass 0) := by
    funext x
    rw [mul_right_comm, H.jac_eq, BaseDensity]
    split
    · next h => rw [indicator_of_mem h, hu _ h]; ring
    · next h => rw [indicator_of_notMem h, zero_mul, zero_div]
  rw [he]
  obtain ⟨hi,he'⟩ := reflect (L := p.L) hq
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, he', mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem normal : Integrable (fun x => weight p x * jac dims (width p.L f) x) ∧
    (∫ x, weight p x * jac dims (width p.L f) x) = 1 := by
  have ha : p.avg 0 (fun _ => 1) = 1 := by
    simp only [Profile.avg, mul_one]
    exact div_self H.mass.ne'
  simpa only [mul_one, ha] using H.base_test (q := fun _ => 1) (u := fun _ => 1)
    (by simpa using H.hInt) (fun _ _ => rfl)

theorem widthInt (i : Fin m) : IntegrableOn (fun t => p.h t * (f t i)^2) p.L.axis := by
  have hm := aemeasurable_restrict_of_antitoneOn (μ := volume) (axis_meas _)
    (H.scales.widths i).2.2.2
  apply H.hInt.mono' (H.hInt.aestronglyMeasurable.mul (hm.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (axis_meas p.L)] with t ht
  have hle := (H.scales.widths i).2.2.2 H.scales.length ht (axis_nonneg ht)
  change f t i ≤ f 0 i at hle
  rw [(H.scales.widths i).1] at hle
  change ‖p.h t * (f t i)^2‖ ≤ p.h t
  have hpos := (H.scales.widths i).2.1 _ ht
  have hpt := H.hPos t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p.h t * (f t i)^2)]
  exact mul_le_of_le_one_right hpt.le (pow_le_one₀ hpos.le hle)

theorem avg_pos {q : ℝ → ℝ} (hq : IntegrableOn (fun t => p.h t * q t) p.L.axis)
    (hp : ∀ t ∈ p.L.axis, t ≠ 0 → 0 < q t) : 0 < p.avg 0 q := by
  have hae : ∀ᵐ t ∂volume.restrict p.L.axis, 0 < p.h t * q t := by
    filter_upwards [ae_restrict_mem (axis_meas p.L), ae_restrict_of_ae (volume.ae_ne 0)]
      with t ht hn
    exact mul_pos (H.hPos t ht) (hp t ht hn)
  apply div_pos _ H.mass
  have hn : 0 ≤ᵐ[volume.restrict p.L.axis] (fun t => p.h t * q t) :=
    hae.mono fun _ h => h.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hq).mp he.symm
  have hzero : p.h =ᵐ[volume.restrict p.L.axis] 0 :=
    (hae.and hz).mono fun _ h => (h.1.ne' h.2).elim
  have heq : p.mass 0 = 0 := (integral_congr_ae hzero).trans (integral_zero _ _)
  exact H.mass.ne' heq

end Input

end Fibers.BlocksLaw
