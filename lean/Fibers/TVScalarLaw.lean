-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarCut

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- The probability law of the positive base coordinate on the planar slice. -/
def B (b : ℝ) (g : ℝ → ℝ) := law b (fun x => g x / s b g)

theorem int_width (P : HalfProfile L V f) (j : Fin d) :
    IntervalIntegrable (f j) volume 0 L := by
  have hi := int_f P j
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.len.le] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact HalfProfile.completed_eq j (Ioo_subset_Ico_self hx)

theorem f_le_one (P : HalfProfile L V f) (j : Fin d) {x : ℝ} (hx : x ∈ Ico 0 L) :
    f j x ≤ 1 := by
  simpa [P.init] using P.anti j ⟨le_rfl,P.len⟩ hx hx.1

theorem half_le_f (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L)
    {x : ℝ} (hx : x ∈ Ioo 0 (b / 2)) : 1 / 2 ≤ f j x := by
  have hi := hx.2.trans (half_lt_self hb.1)
  have ha := chord P j hb ⟨hx.1,hi⟩
  rw [HalfProfile.completed_eq j ⟨hx.1.le,hi.trans_le hb.2⟩] at ha
  apply le_of_mul_le_mul_left _ hb.1
  linarith only [ha,hx.2]

theorem s_bounds (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    s b (f j) ∈ Icc (b / 4) b := by
  have hu := Flow.integral (int_width P j)
  have ha := ((Flow.ident L).scale (1/2)).le hu le_rfl (half_pos hb.1).le
    ((half_lt_self hb.1).le.trans hb.2) (fun _ hx => by
      simpa using half_le_f P j hb hx)
  have hc := hu.mono (half_pos hb.1).le (half_lt_self hb.1).le hb.2
    fun x hx => (P.pos j x ⟨(half_pos hb.1).le.trans hx.1.le,hx.2.trans_le hb.2⟩).le
  have hd := hu.le (Flow.ident L) le_rfl hb.1.le hb.2
    fun _ hx => f_le_one P j ⟨hx.1.le,hx.2.trans_le hb.2⟩
  simp only [prim_zero] at ha hd
  unfold s
  constructor <;> linarith only [ha,hc,hd]

theorem s_pos (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    0 < s b (f j) :=
  (div_pos hb.1 (by norm_num : (0:ℝ) < 4)).trans_le (s_bounds P j hb).1

theorem B_expectation (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L)
    (g : ℝ → ℝ) :
    (∫ x, g x ∂B b (f j)) = prim (fun x => g x * f j x) b / s b (f j) := by
  have hc : ContinuousOn (f j) (Ioo 0 b) := by
    have hi := (P.conc j).continuousOn_interior
    rw [interior_Ico] at hi
    exact hi.mono (Ioo_subset_Ioo le_rfl hb.2)
  have hm := (hc.div_const (s b (f j))).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  unfold B law prim
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal (by simp),
    intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg
    (P.pos j x ⟨hx.1.le,hx.2.trans_le hb.2⟩).le (s_pos P j hb).le)]
  ring

theorem B_prob (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    IsProbabilityMeasure (B b (f j)) := by
  have hi := B_expectation P j hb (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, Measure.real] at hi
  change (B b (f j) univ).toReal = s b (f j) / s b (f j) at hi
  rw [div_self (s_pos P j hb).ne'] at hi
  have ht := (ENNReal.toReal_pos_iff.mp (show 0 < (B b (f j) univ).toReal by
    rw [hi]; norm_num)).2
  rw [isProbabilityMeasure_iff, ← ENNReal.ofReal_toReal ht.ne, hi, ENNReal.ofReal_one]

theorem B_supp (b : ℝ) (g : ℝ → ℝ) : ∀ᵐ x ∂B b g, x ∈ Ioo 0 b :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

variable {g : ℝ → ℝ} {M : ℝ}

theorem B_bounds (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L)
    (hc : ContinuousOn g (Ioo 0 L)) (hg : ∀ x ∈ Ioo 0 L, g x ∈ Icc 0 M) :
    (∫ x, g x ∂B b (f j)) ∈ Icc 0 M := by
  have hf := weighted_flow P.len (int_width P j) hc hg
  have hs := s_pos P j hb
  rw [B_expectation P j hb]
  constructor
  · apply div_nonneg _ hs.le
    simpa only [prim_zero] using hf.mono le_rfl hb.1.le hb.2 fun x hx =>
      mul_nonneg (hg x ⟨hx.1,hx.2.trans_le hb.2⟩).1
        (P.pos j x ⟨hx.1.le,hx.2.trans_le hb.2⟩).le
  rw [div_le_iff₀ hs]
  simpa only [s,prim_zero,mul_zero,sub_zero] using
    hf.le ((Flow.integral (int_width P j)).scale M) le_rfl hb.1.le hb.2 fun x hx =>
      mul_le_mul_of_nonneg_right (hg x ⟨hx.1,hx.2.trans_le hb.2⟩).2
        (P.pos j x ⟨hx.1.le,hx.2.trans_le hb.2⟩).le

private theorem normalize_bound {u v s₀ p₀ D : ℝ}
    (hu : u ∈ Icc 0 M) (hp : p₀ ≤ 2 * D) (hs : s₀ - (1 - p₀) ≤ 2 * D)
    (ha : v - s₀ * u ≤ M * p₀) (hb : s₀ * u - v ≤ M * (s₀ - (1 - p₀))) :
    |u - v| ≤ 2 * M * D := by
  rw [abs_le]
  have hm := sub_nonneg.mpr hu.2
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left hp hm,mul_le_mul_of_nonneg_left hs hu.1]
  linarith only [hb,mul_le_mul_of_nonneg_left hp hu.1,mul_le_mul_of_nonneg_left hs hm]

theorem density_le_f (P : HalfProfile L V f) (j : Fin d) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    density V f x ≤ f j x := by
  have W := width P j
  rw [W.factor x hx, HalfProfile.completed_eq j (Ioo_subset_Ico_self hx)]
  exact mul_le_of_le_one_right (P.pos j x (Ioo_subset_Ico_self hx)).le
    (sub_nonneg.mp (W.other_bound x hx).1)

/-- For a nonnegative observable bounded by M, normalization costs at most
the larger of the two masses lost and gained, multiplied by M. -/
theorem expectation_error (P : HalfProfile L V f) {j : Fin d} (C : Cut L V f j b)
    (hc : ContinuousOn g (Ioo 0 L)) (hg : ∀ x ∈ Ioo 0 L, g x ∈ Icc 0 M) :
    |(∫ x, g x ∂B b (f j)) - (∫ x, g x ∂Stability.base L V f)| ≤ 2 * M * Δ L V f j := by
  have W := width P j
  have hb := Ioc_subset_Icc_self C.mem
  obtain ⟨h1,h2⟩ := mass_bounds P C
  apply normalize_bound (B_bounds P j C.mem hc hg) h1.2 h2.2
  all_goals
    unfold Stability.base
    rw [B_expectation P j C.mem, mul_div_cancel₀ _ (s_pos P j C.mem).ne',
      W.expectation, p_eq P j hb]
    have hu := Flow.integral (int_width P j)
    have hv := Flow.integral W.int
    have hf := weighted_flow P.len (int_width P j) hc hg
    have hh := weighted_flow P.len W.int hc hg
  · have hi := hh.le hf le_rfl hb.1 hb.2 fun x hx => by
      have ht : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans_le hb.2⟩
      exact mul_le_mul_of_nonneg_left (density_le_f P j ht) (hg x ht).1
    have ht := hh.le (hv.scale M) hb.1 hb.2 le_rfl fun x hx => by
      have ht : x ∈ Ioo 0 L := ⟨hb.1.trans_lt hx.1,hx.2⟩
      exact mul_le_mul_of_nonneg_right (hg x ht).2 (W.density_pos x ht).le
    rw [P.mass] at ht
    simp only [prim_zero] at hi
    linarith only [hi,ht]
  have hi := (hf.sub hh).le ((hu.sub hv).scale M) le_rfl hb.1 hb.2 fun x hx => by
    have ht : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans_le hb.2⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hg x ht).2 (sub_nonneg.mpr (density_le_f P j ht))
  have ht := hh.mono hb.1 hb.2 le_rfl fun x hx => by
    have ht : x ∈ Ioo 0 L := ⟨hb.1.trans_lt hx.1,hx.2⟩
    exact mul_nonneg (hg x ht).1 (W.density_pos x ht).le
  simp only [prim_zero] at hi
  unfold s
  linarith only [hi,ht]

end Fibers.TVScalar
