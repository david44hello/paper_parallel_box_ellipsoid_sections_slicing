-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackFinite

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open scoped Topology

namespace Ray

variable {V : ℝ → ℝ} {b : ℝ}

/-- The ray has no nonconstant positive decreasing concave widths.
On a finite interval with one constant width, (stabinitial) specializes as follows. -/
theorem finite (hb : 0 < b) (hc : ConvexOn ℝ (Ico 0 b) V)
    (hm : MonotoneOn V (Ico 0 b)) (h0 : V 0 = 0)
    (hn : (∫ x in (0:ℝ)..b, exp (-V x)) = 1) :
    let e := ∫ x in (0:ℝ)..b, V x * exp (-V x)
    let q := ∫ x in (0:ℝ)..b, x ^ 2 * exp (-V x)
    2 * e ≤ constant * log (exp (2 * e) / (3 * q)) := by
  let f : Fin 1 → ℝ → ℝ := fun _ _ => 1
  have P : Stability.HalfProfile b V f :=
    ⟨hb, hc, hm, h0, fun _ => concaveOn_const _ (convex_Ico _ _), fun _ _ _ _ _ _ => le_rfl,
      fun _ => rfl, fun _ _ _ => zero_lt_one, by simpa [Stability.prim, Stability.density, f] using hn⟩
  let μ := Stability.base b V f
  have he (g : ℝ → ℝ) : (∫ x, g x ∂μ) = ∫ x in (0:ℝ)..b, g x * exp (-V x) := by
    unfold μ
    rw [← Box.avg_zero P 0, Profile.avg, Box.mass P, div_one,
      intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    change (∫ x in Ico (0:ℝ) b, Stability.density V f x * g x) = _
    rw [integral_Ico_eq_integral_Ioo]
    simp [Stability.density, f, mul_comm]
  have hd (i : Fin 1) : Stability.delta μ (f i) = 0 := by
    unfold Stability.delta Stability.square
    rw [he]
    simp [f, hn]
  have h := stabinitial P 0 (by intro i; exact le_rfl)
  change Stability.initial (Stability.xi μ V f) (Stability.delta μ (f 0)) ≤
    constant * Stability.centeredGap μ V f at h
  simp only [Stability.xi, Stability.initial, hd, Stability.centeredGap, Stability.v,
    Finset.sum_const_zero, add_zero, Finset.prod_const_one, mul_one] at h
  rw [ite_eq_left (by norm_num : (0:ℝ) < 3/4), Stability.square, he, he] at h
  exact h

def mass (V : ℝ → ℝ) (b : ℝ) := ∫ x in (0:ℝ)..b, exp (-V x)

theorem truncation (hc : ConvexOn ℝ (Ici 0) V) (hm : MonotoneOn V (Ici 0))
    (h0 : V 0 = 0) (hb : 0 < b) (hp : 0 < mass V b) :
    let e := (∫ x in (0:ℝ)..b, V x * exp (-V x)) / mass V b
    let q := (∫ x in (0:ℝ)..b, x ^ 2 * exp (-V x)) / (mass V b) ^ 3
    2 * e ≤ constant * log (exp (2 * e) / (3 * q)) := by
  let a := mass V b
  let W := fun x => V (a*x)
  have hc' : ConvexOn ℝ (Ico 0 (b/a)) W := by
    refine ⟨convex_Ico _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := hc.2 (show a*x ∈ Ici 0 from mul_nonneg hp.le hx.1)
      (show a*y ∈ Ici 0 from mul_nonneg hp.le hy.1) hu hv huv
    simp only [W, smul_eq_mul] at h ⊢
    rwa [show a * (u*x + v*y) = u * (a*x) + v * (a*y) by ring]
  have hm' : MonotoneOn W (Ico 0 (b/a)) :=
    fun _ hx _ hy h => hm (mul_nonneg hp.le hx.1) (mul_nonneg hp.le hy.1)
      (mul_le_mul_of_nonneg_left h hp.le)
  have hscale (g : ℝ → ℝ) :
      (∫ x in (0:ℝ)..b/a, g (a*x)) = (∫ x in (0:ℝ)..b, g x) / a := by
    rw [intervalIntegral.integral_comp_mul_left g hp.ne', mul_zero, mul_div_cancel₀ _ hp.ne',
      smul_eq_mul, div_eq_inv_mul]
  have hn : (∫ x in (0:ℝ)..b/a, exp (-W x)) = 1 :=
    (hscale (fun x => exp (-V x))).trans (div_self hp.ne')
  have he := hscale (fun x => V x * exp (-V x))
  have hq := hscale (fun x => x^2 * exp (-V x))
  simp only [mul_pow, mul_assoc, intervalIntegral.integral_const_mul] at hq
  have hq' : (∫ x in (0:ℝ)..b/a, x^2 * exp (-W x)) =
      (∫ x in (0:ℝ)..b, x^2 * exp (-V x)) / a^3 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 (show a ≠ 0 from hp.ne')))
    refine hq.trans ?_
    have ha : 0 < a := hp
    field_simp
  have h := finite (div_pos hb hp) hc' hm' (by simp [W, h0]) hn
  dsimp only at h ⊢
  rw [hq'] at h
  change (∫ x in (0:ℝ)..b/a, W x * exp (-W x)) = _ at he
  rw [he] at h
  exact h

variable (hc : ConvexOn ℝ (Ici 0) V) (hm : MonotoneOn V (Ici 0))
  (h0 : V 0 = 0) (hn : (∫ x in Ioi (0:ℝ), exp (-V x)) = 1)

include hm h0 hn in
theorem somewhere : ∃ b : ℝ, 0 < b ∧ 0 < V b := by
  by_contra! h
  have he : (∫ x in Ioi (0:ℝ), exp (-V x)) = ∫ _ in Ioi (0:ℝ), (1:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hle := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (le_of_lt hx) (le_of_lt hx)
    have hz : V x = 0 := by linarith [h x hx]
    simp [hz]
  rw [he, setIntegral_const] at hn
  simp [Measure.real] at hn

include hc hm h0 hn in
theorem growth : ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, ∀ t ∈ Ioi (0:ℝ), a * t - c ≤ V t := by
  obtain ⟨b,hb,hv⟩ := somewhere hm h0 hn
  refine ⟨V b / b, div_pos hv hb, V b, ?_⟩
  intro t ht
  have hp : 0 < t := ht
  have ht0 : t ∈ Ici (0:ℝ) := hp.le
  have hz : (0:ℝ) ∈ Ici 0 := le_rfl
  have hb0 : b ∈ Ici (0:ℝ) := hb.le
  rcases le_total t b with he | he
  · have h1 := mul_le_mul_of_nonneg_left he (div_pos hv hb).le
    rw [div_mul_cancel₀ _ hb.ne'] at h1
    linarith only [h1, hm hz ht0 hp.le, h0]
  have h := hc.slope_mono hz ⟨hb0, hb.ne'⟩ ⟨ht0, hp.ne'⟩ he
  simp only [slope_def_field, h0, sub_zero] at h
  rw [le_div_iff₀ hp] at h
  linarith

include hc hm h0 hn in
theorem moments :
    IntegrableOn (fun t => t ^ 2 * exp (-V t)) (Ioi 0) ∧
    IntegrableOn (fun t => V t * exp (-V t)) (Ioi 0) := by
  obtain ⟨a,ha,c,hc'⟩ := growth hc hm h0 hn
  have hv := hc.continuousOn_interior
  rw [interior_Ici] at hv
  have hi : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-a * t)) (Ioi 0) := by
    simpa only [rpow_one, Real.rpow_two] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (by norm_num) (p := 1) (by norm_num) ha
  constructor
  · apply (hi.const_mul (exp c)).mono'
      (((continuousOn_id.pow 2).mul hv.neg.rexp).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖t ^ 2 * exp (-V t)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hc' t ht])) (sq_nonneg _)
  have hi' := integrableOn_exp_mul_Ioi (show (-a / 2) < 0 by linarith) 0
  apply (hi'.const_mul (2 * exp (c / 2))).mono'
    ((hv.mul hv.neg.rexp).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hn' := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (le_of_lt ht) (le_of_lt ht)
  rw [h0] at hn'
  change ‖V t * exp (-V t)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * exp (V t / 2) * exp (-V t) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [Real.add_one_le_exp (V t / 2)]
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hc' t ht])) (by norm_num)

include hc hm h0 hn in
theorem second_pos : 0 < ∫ t in Ioi (0:ℝ), t ^ 2 * exp (-V t) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (moments hc hm h0 hn).1]
  · apply lt_of_lt_of_le (show 0 < volume (Ioi (0:ℝ)) by simp)
    exact measure_mono fun x hx => ⟨(mul_pos (pow_pos (show 0 < x from hx) 2) (exp_pos _)).ne', hx⟩
  exact Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (exp_pos _).le

include hc hm h0 hn in
theorem initial :
    let e := ∫ x in Ioi (0:ℝ), V x * exp (-V x)
    let q := ∫ x in Ioi (0:ℝ), x ^ 2 * exp (-V x)
    2 * e ≤ constant * log (exp (2 * e) / (3 * q)) := by
  have hi : IntegrableOn (fun x => exp (-V x)) (Ioi 0) := by
    by_contra h
    have hh := integral_undef (show ¬Integrable (fun x => exp (-V x)) (volume.restrict (Ioi 0)) from h)
    linarith
  have hM : Tendsto (mass V) atTop (𝓝 1) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
    rw [hn] at h
    exact h
  obtain ⟨hq, he⟩ := moments hc hm h0 hn
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 he tendsto_id).div hM one_ne_zero
  have hu := (intervalIntegral_tendsto_integral_Ioi 0 hq tendsto_id).div (hM.pow 3)
    (by norm_num)
  simp only [one_pow, div_one, id_eq] at ht hu
  have hl := ht.const_mul 2
  have hd := hu.const_mul 3
  have hpos := second_pos hc hm h0 hn
  have hr := ((hl.rexp.div hd (by positivity)).log (by positivity)).const_mul constant
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop (0:ℝ), hM.eventually (lt_mem_nhds zero_lt_one)]
    with b hb hp
  exact truncation hc hm h0 hb hp

include hc hm h0 hn in
theorem positive : 0 < ∫ t in Ioi (0:ℝ), V t * exp (-V t) := by
  obtain ⟨b,hb,hv⟩ := somewhere hm h0 hn
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (moments hc hm h0 hn).2]
  · apply lt_of_lt_of_le (show 0 < volume (Ioi b) by simp)
    apply measure_mono
    intro x hx
    have hxb : b < x := hx
    have hx0 := hb.trans hxb
    have hp := hv.trans_le (hm hb.le hx0.le hxb.le)
    exact ⟨(mul_pos hp (exp_pos _)).ne', hx0⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (le_of_lt ht) (le_of_lt ht)
  rw [h0] at h
  exact mul_nonneg h (exp_pos _).le

def law (V : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (exp (-V x)))

include hc in
theorem expectation (g : ℝ → ℝ) :
    (∫ x, g x ∂law V) = ∫ x in Ioi (0:ℝ), g x * exp (-V x) := by
  have hv := hc.continuousOn_interior
  rw [interior_Ici] at hv
  have hh : ContinuousOn (fun x => exp (-V x)) (Ioi 0) := hv.neg.rexp
  rw [law, integral_withDensity_eq_integral_toReal_smul₀
    (hh.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal (by simp)]
  simp [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

variable {d : ℕ} {f : Fin d → ℝ → ℝ}

include hc hm h0 in
/-- With all widths equal to one, this is the same initial estimate on
the entire half-line. Strict positivity also rules out a new equality case. -/
theorem stabinitial (j : Fin d)
    (hf : ∀ i, ConcaveOn ℝ (Ici 0) (f i))
    (ha : ∀ i, AntitoneOn (f i) (Ici 0)) (hp : ∀ i, ∀ x ∈ Ici (0:ℝ), 0 < f i x)
    (h1 : ∀ i, f i 0 = 1)
    (hmass : (∫ x in Ioi (0:ℝ), Stability.density V f x) = 1) :
    0 < Stability.centeredGap (law V) V f ∧
    Stability.initial (Stability.xi (law V) V f) (Stability.delta (law V) (f j)) ≤
      constant * Stability.centeredGap (law V) V f := by
  have hu (i : Fin d) {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) : f i x = 1 :=
    Stability.flat_ray (hf i) (ha i) (hp i) (h1 i) x (le_of_lt hx)
  have hn' : (∫ x in Ioi (0:ℝ), exp (-V x)) = 1 := by
    refine Eq.trans ?_ hmass
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [Stability.density, fun i => hu i hx]
  have hd (i : Fin d) : Stability.delta (law V) (f i) = 0 := by
    have hh : Stability.square (law V) (f i) = 1 := by
      rw [Stability.square, expectation hc]
      refine Eq.trans ?_ hn'
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp [hu i hx]
    rw [Stability.delta, hh]
    norm_num
  have he := initial hc hm h0 hn'
  have hs := positive hc hm h0 hn'
  simp only [Stability.xi, Stability.initial, Stability.centeredGap, Stability.v,
    hd, Finset.sum_const_zero, add_zero, Finset.prod_const_one, mul_one,
    ite_eq_left (by norm_num : (0:ℝ) < 3/4), Stability.square, expectation hc, id_eq]
  exact ⟨pos_of_mul_pos_right ((mul_pos (by norm_num) hs).trans_le he) constant_pos.le, he⟩

end Ray

end Fibers.Slack
