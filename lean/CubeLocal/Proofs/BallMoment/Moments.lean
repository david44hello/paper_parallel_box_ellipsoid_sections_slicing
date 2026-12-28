-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

/-- The degree-two instance of Ball's polar identity, allowing a signed q.
Applying it to q and -q will give the two parts of the Bochner integral. -/
theorem lintegral_homogeneous (hn : 0 < n) (hf : EvenLaw f)
    {q : Space n → ℝ} (hm : Measurable q)
    (hq : ∀ (t : ℝ), 0 < t → ∀ x, q (t • x) = t ^ 2 * q x) :
    (∫⁻ x in L f, ENNReal.ofReal (q x)) =
      ∫⁻ x, ENNReal.ofReal (q x * w f x) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Convex.lintegral_ballBody_of_homogeneous
    (μ := (volume : Measure (Space n))) (p := 2) (by norm_num)
    (w_measurable hf) (by rw [w_zero hf]; norm_num) hm.ennreal_ofReal
    (fun t ht x => by
      rw [hq t ht, Real.rpow_two, ENNReal.ofReal_mul (sq_nonneg _)])
  simpa only [Space, L, Module.finrank_pi, Fintype.card_fin, w_zero hf,
    ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_mul' (w_nonneg hf _)] using h

/-- Integrability on the body follows from the same identity for |q|. -/
theorem integrableOn_homogeneous (hn : 0 < n) (hf : EvenLaw f)
    {q : Space n → ℝ} (hm : Measurable q)
    (hq : ∀ (t : ℝ), 0 < t → ∀ x, q (t • x) = t ^ 2 * q x)
    (hi : Integrable (fun x => q x * w f x)) : IntegrableOn q (L f) := by
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm q).mpr ?_⟩
  rw [lintegral_homogeneous hn hf hm.norm (fun t ht x => by
    rw [hq t ht, norm_mul, Real.norm_of_nonneg (sq_nonneg _)])]
  simpa only [norm_mul, Real.norm_of_nonneg (w_nonneg hf _)] using
    (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral

theorem integral_homogeneous (hn : 0 < n) (hf : EvenLaw f)
    {q : Space n → ℝ} (hm : Measurable q)
    (hq : ∀ (t : ℝ), 0 < t → ∀ x, q (t • x) = t ^ 2 * q x)
    (hi : Integrable (fun x => q x * w f x)) :
    (∫ x in L f, q x) = ∫ x, q x * w f x := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrableOn_homogeneous hn hf hm hq hi),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    lintegral_homogeneous hn hf hm hq]
  have hneg := lintegral_homogeneous hn hf hm.neg (fun t ht x => by
    simp only [Pi.neg_apply, hq t ht, mul_neg])
  simpa only [Pi.neg_apply, neg_mul] using congrArg
    (fun u => (∫⁻ x, ENNReal.ofReal (q x * w f x)).toReal - ENNReal.toReal u) hneg

/-- Every mixed second moment, in the original real coordinates. -/
theorem second_moment (hf : EvenLaw f) (i j : Fin n) :
    (∫ x in L f, x i * x j) = ∫ x, x i * x j * w f x :=
  integral_homogeneous (Nat.zero_lt_of_lt i.isLt) hf
    ((measurable_pi_apply i).mul (measurable_pi_apply j))
    (fun t _ x => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (mixed_integrable hf i j)

theorem norm_sq_homogeneous (t : ℝ) (_ : 0 < t) (x : Space n) :
    ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem volume_pos (hn : 0 < n) (hf : EvenLaw f) : 0 < volume (L f) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra! h
  have hzero : volume (L f) = 0 := nonpos_iff_eq_zero.mp h
  have heq := integral_homogeneous hn hf (measurable_id.norm.pow_const (2 : ℕ))
    norm_sq_homogeneous (norm_sq_integrable hf)
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure] at heq
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (sq_nonneg _) (w_nonneg hf x)) (norm_sq_integrable hf)).mp heq.symm
  have hw : w f =ᵐ[volume] 0 := by
    filter_upwards [hae, volume.ae_ne (0 : Space n)] with x hx hx'
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hx'))
  have hmass := w_mass hf
  rw [integral_congr_ae hw] at hmass
  simp only [Pi.zero_apply, integral_zero] at hmass
  exact (Z_pos hf).ne hmass

theorem volume_finite (hn : 0 < n) (hf : EvenLaw f) : volume (L f) < ⊤ := by
  have hi : IntegrableOn (fun x : Space n => ‖x‖ ^ 2) (L f) :=
    integrableOn_homogeneous hn hf (measurable_id.norm.pow_const (2 : ℕ))
      norm_sq_homogeneous (norm_sq_integrable hf)
  let μ := (volume : Measure (Space n)).restrict (L f)
  have hball : μ (Metric.ball 0 1) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt Metric.isBounded_ball.measure_lt_top
  have hrest : μ {x | 1 ≤ ‖x‖ ^ 2} < ⊤ :=
    Integrable.measure_ge_lt_top hi zero_lt_one
  rw [← Measure.restrict_apply_univ]
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr ⟨hball, hrest⟩)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x _
  rcases lt_or_ge ‖x‖ 1 with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (one_le_pow₀ h)

theorem zero_interior (hn : 0 < n) (hf : EvenLaw f) : 0 ∈ interior (L f) := by
  obtain ⟨x, hx⟩ := interior_of_volume (convex hf) (volume_pos hn hf)
  have h := (convex hf).combo_interior_closure_mem_interior hx
    (subset_closure (symm hf x (interior_subset hx)))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using h

/-- Convexity puts the whole open radial segment to a closure point in L.
The weak inequality in the ray criterion includes its endpoint by continuity
of the scalar power. This needs no continuity assumption on the density. -/
theorem closed (hn : 0 < n) (hf : EvenLaw f) : IsClosed (L f) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  let p := (n : ℝ) + 2
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ p * w f 0)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (w f 0))) := by
    have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal (t ^ p * w f 0)) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp (f := fun t : ℝ => t ^ p * w f 0)
        ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul continuousAt_const)
    simpa using hc.continuousWithinAt (s := Iio 1) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with t ht1 ht0
  have hz := (convex hf).combo_interior_closure_mem_interior (zero_interior hn hf) hx
    (sub_pos.mpr (mem_Iio.mp ht1)) (mem_Ioi.mp ht0).le (sub_add_cancel 1 t)
  rw [smul_zero, zero_add] at hz
  exact (Convex.smul_mem_ballBody_iff (mem_Ioi.mp ht0)).mp (interior_subset hz)

theorem body (hn : 0 < n) (hf : EvenLaw f) : Body (L f) where
  compact := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨closed hn hf, bounded_of_volume (convex hf) (measurableSet hf)
      (volume_pos hn hf) (volume_finite hn hf)⟩
  convex := convex hf
  interiorNonempty := ⟨0, zero_interior hn hf⟩
  symm := symm hf

end BallMoment
end CubeLocal
