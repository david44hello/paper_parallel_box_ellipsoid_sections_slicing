-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
@[expose] public section

/-! # Backward comparison and rigidity for the two differences
Section 2, real analysis in elapsed time.

Use `global_bounds_of_pointwise` with the Cauchy and scalar ratio lemmas,
then `system_of_moments` with the forcing equations. The resulting `System`
provides `global_comparison`, `rigidity`, `rigidity_cases` and `rigidity_potential`.
One can also construct `System` directly from the two differences.

On a ray, an initial deficit would force at least linear decline by the
fundamental theorem of calculus. On a finite interval, the weight exp(-3t)
propagates zero forward once nonnegativity is known. Both arguments use
absolute continuity only on compact intervals.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Fibers.Global

variable {f : ℝ → ℝ} {s t C : ℝ}

/-- Local absolute continuity on the closed ray starting at `s`. -/
def RayAC (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ t, s ≤ t → AbsolutelyContinuousOnInterval f s t

theorem RayAC.tail (hf : RayAC f s) (hst : s ≤ t) : RayAC f t := by
  intro y hty
  apply (hf y (hst.trans hty)).mono
  rw [uIcc_of_le hty, uIcc_of_le (hst.trans hty)]
  exact Icc_subset_Icc hst le_rfl

theorem RayAC.continuousOn (hf : RayAC f s) : ContinuousOn f (Ici s) := by
  intro x hx
  obtain ⟨y, hxy⟩ := exists_gt x
  have hsy := (show s ≤ x from hx).trans hxy.le
  have hc := (hf y hsy).continuousOn
  rw [uIcc_of_le hsy] at hc
  apply (hc x ⟨hx, hxy.le⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxy))

/-- Find an actual first hit, with the entire intervening interval below the level. -/
theorem first_hit (hst : s ≤ t) (hf : ContinuousOn f (Icc s t))
    (hs : f s < C) (ht : C ≤ f t) :
    ∃ y ∈ Icc s t, f y = C ∧ ∀ x ∈ Ico s y, f x < C := by
  let S := {x ∈ Icc s t | f x = C}
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf continuousOn_const) fun _ hx => hx.1
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hst hf (show C ∈ Icc (f s) (f t) from ⟨hs.le, ht⟩)
  obtain ⟨y, hy⟩ := hcompact.exists_isLeast ⟨z, hz, heq⟩
  refine ⟨y, hy.1.1, hy.1.2, ?_⟩
  intro x hx
  by_contra! hcx
  have hxt := hx.2.le.trans hy.1.1.2
  obtain ⟨u, hu, heu⟩ := intermediate_value_Icc hx.1 (hf.mono (Icc_subset_Icc le_rfl hxt))
    (show C ∈ Icc (f s) (f x) from ⟨hs.le, hcx⟩)
  exact hx.2.not_ge ((hy.2 (show u ∈ S from ⟨⟨hu.1, hu.2.trans hxt⟩, heu⟩)).trans hu.2)

private theorem increment_le (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, x ∈ Icc s t → deriv f x ≤ C) :
    f t - f s ≤ (t - s) * C := by
  have hi := intervalIntegral.integral_mono_ae_restrict hst hf.intervalIntegrable_deriv
    (intervalIntegrable_const (c := C)) ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  rwa [hf.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hi

/-- A deficit cannot recover. While below the level the derivative is nonpositive,
so a first hit would contradict the fundamental theorem of calculus. -/
private theorem no_recovery (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, x ∈ Icc s t → f x ≤ C → deriv f x ≤ 0) (hs : f s < C) :
    f t < C := by
  by_contra! ht
  have hc := hf.continuousOn
  rw [uIcc_of_le hst] at hc
  obtain ⟨y, hy, heq, hlt⟩ := first_hit hst hc hs ht
  have hsub : Icc s y ⊆ Icc s t := Icc_subset_Icc le_rfl hy.2
  have hac : AbsolutelyContinuousOnInterval f s y := hf.mono (by
    rwa [uIcc_of_le hy.1, uIcc_of_le hst])
  have hi : f y - f s ≤ (y - s) * 0 := by
    apply increment_le hy.1 hac
    filter_upwards [hd] with x hdx hx
    apply hdx (hsub hx)
    rcases hx.2.eq_or_lt with rfl | hxy
    · exact heq.le
    · exact (hlt x ⟨hx.1, hxy⟩).le
  linarith

/-- Linear escape below a level is incompatible with even a one-sided bound. -/
theorem bounded_below_comparison (hf : RayAC f s)
    (hb : ∃ B, ∀ x, s ≤ x → B ≤ f x)
    (hd : ∀ᵐ x, s ≤ x → f x ≤ C → deriv f x ≤ f x - C) :
    C ≤ f s := by
  by_contra! hs
  obtain ⟨B, hB⟩ := hb
  have drop (y : ℝ) (hy : s ≤ y) : f y ≤ f s := by
    have hlt (x : ℝ) (hx : s ≤ x) : f x < C := by
      refine no_recovery hx (hf x hx) ?_ hs
      filter_upwards [hd] with z hz hzx hzc
      exact (hz hzx.1 hzc).trans (sub_nonpos.mpr hzc)
    have hi : f y - f s ≤ (y - s) * 0 := by
      apply increment_le hy (hf y hy)
      filter_upwards [hd] with x hdx hx
      have hxC := (hlt x hx.1).le
      exact (hdx hx.1 hxC).trans (sub_nonpos.mpr hxC)
    linarith
  let y := s + (f s - B + 1) / (C - f s)
  have hy : s ≤ y := le_add_of_nonneg_right
    (div_nonneg (by linarith [hB s le_rfl]) (sub_nonneg.mpr hs.le))
  have hi : f y - f s ≤ (y - s) * (f s - C) := by
    apply increment_le hy (hf y hy)
    filter_upwards [hd] with x hdx hx
    have hx' := drop x hx.1
    exact (hdx hx.1 (hx'.trans hs.le)).trans (sub_le_sub hx' le_rfl)
  have heq : (y - s) * (f s - C) = -(f s - B + 1) := by
    dsimp [y]
    rw [add_sub_cancel_left, ← neg_sub C, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')]
  linarith [hB y hy]

/-- Bounded ratio comparison, with no separate integrability assumptions on the rates. -/
theorem bounded_ratio {c b : ℝ → ℝ} (hf : RayAC f s)
    (hb : ∃ B, ∀ x, s ≤ x → f x ≤ B)
    (he : ∀ᵐ x, s ≤ x → deriv f x = c x * f x - b x ∧ 1 ≤ c x ∧ b x ≤ C * c x) :
    f s ≤ C := by
  obtain ⟨B, hB⟩ := hb
  apply neg_le_neg_iff.mp
  change -C ≤ (-f) s
  refine bounded_below_comparison (fun y hy => (hf y hy).neg)
    ⟨-B, fun x hx => neg_le_neg (hB x hx)⟩ ?_
  filter_upwards [he] with x hex hx hfx
  obtain ⟨hd, hc, hbc⟩ := hex hx
  rw [deriv.neg, Pi.neg_apply, hd]
  simp only [Pi.neg_apply, neg_le_neg_iff] at hfx
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hfx)]

/-- The arithmetic-geometric mean bound on the square root makes
the excess above one half grow at least as fast as the excess itself. -/
theorem Xi_le_half {Xi σ : ℝ → ℝ} (hf : RayAC Xi s)
    (hb : ∃ B, ∀ x, s ≤ x → Xi x ≤ B)
    (he : ∀ᵐ x, s ≤ x → Xi x ≤ σ x / 2 ∧ σ x - Real.sqrt (σ x) ≤ deriv Xi x) :
    Xi s ≤ 1 / 2 := by
  obtain ⟨B, hB⟩ := hb
  apply neg_le_neg_iff.mp
  change -(1 / 2) ≤ (-Xi) s
  refine bounded_below_comparison (fun y hy => (hf y hy).neg)
    ⟨-B, fun x hx => neg_le_neg (hB x hx)⟩ ?_
  filter_upwards [he] with x hex hx hfx
  obtain ⟨hle, hd⟩ := hex hx
  rw [deriv.neg, Pi.neg_apply]
  rw [Pi.neg_apply] at hfx
  have hσ : 0 ≤ σ x := by linarith
  nlinarith [Real.sq_sqrt hσ, sq_nonneg (Real.sqrt (σ x) - 1)]

/-- The two estimates used for a solution of F' = c F - b with 1 ≤ c ≤ 3
and nonnegative forcing b. The upper rate matters at equality. -/
def Growth (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (f x ≤ 0 → deriv f x ≤ f x) ∧ (0 ≤ f x → deriv f x ≤ 3 * f x)

theorem growth_of_rate {x c : ℝ} (hl : 1 ≤ c) (hu : c ≤ 3)
    (hd : deriv f x ≤ c * f x) : Growth f x := by
  constructor
  · intro h
    exact hd.trans ((mul_le_mul_of_nonpos_right hl h).trans_eq (one_mul _))
  · intro h
    exact hd.trans (mul_le_mul_of_nonneg_right hu h)

/-- Zero initial value propagates through any nonnegative segment. -/
theorem zero_of_growth (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, x ∈ Icc s t → Growth f x)
    (hn : ∀ x ∈ Icc s t, 0 ≤ f x) (hs : f s = 0) : f t = 0 := by
  let w := fun x : ℝ => Real.exp (-3 * x)
  have hw : AbsolutelyContinuousOnInterval w s t :=
    (show ContDiffOn ℝ 1 w (uIcc s t) by unfold w; fun_prop).absolutelyContinuousOnInterval
  have hdw (x : ℝ) : HasDerivAt w (w x * (-3)) x :=
    (hasDerivAt_const_mul (x := x) (-3 : ℝ)).exp
  have hi : (w * f) t - (w * f) s ≤ (t - s) * 0 := by
    apply increment_le hst (hw.mul hf)
    filter_upwards [hd, hf.ae_differentiableAt] with x hdx hfx hx
    have hdiff := hfx (by rwa [uIcc_of_le hst])
    rw [((hdw x).mul hdiff.hasDerivAt).deriv]
    have h := mul_le_mul_of_nonneg_left ((hdx hx).2 (hn x hx))
      (show 0 ≤ w x from (Real.exp_pos _).le)
    linarith
  simp only [Pi.mul_apply, hs, mul_zero, sub_zero] at hi
  exact le_antisymm (nonpos_of_mul_nonpos_right hi (Real.exp_pos _)) (hn t (right_mem_Icc.mpr hst))

/-- Backward comparison with a strictly positive finite terminal value. -/
theorem backward_pos (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, x ∈ Icc s t → Growth f x) (ht : 0 < f t) :
    ∀ x ∈ Icc s t, 0 < f x := by
  have hac (x : ℝ) (hx : x ∈ Icc s t) : AbsolutelyContinuousOnInterval f x t := by
    apply hf.mono
    rw [uIcc_of_le hx.2, uIcc_of_le hst]
    exact Icc_subset_Icc hx.1 le_rfl
  have hn (x : ℝ) (hx : x ∈ Icc s t) : 0 ≤ f x := by
    by_contra! hneg
    apply ht.asymm
    refine no_recovery hx.2 (hac x hx) ?_ hneg
    filter_upwards [hd] with y hdy hy hfy
    exact ((hdy ⟨hx.1.trans hy.1, hy.2⟩).1 hfy).trans hfy
  intro x hx
  refine (hn x hx).lt_of_ne fun heq => ht.ne' ?_
  have hsub : Icc x t ⊆ Icc s t := Icc_subset_Icc hx.1 le_rfl
  refine zero_of_growth hx.2 (hac x hx) ?_ (fun y hy => hn y (hsub hy)) heq.symm
  filter_upwards [hd] with y hdy hy
  exact hdy (hsub hy)

/-- Backward comparison on the infinite ray. Only a lower bound is needed. -/
theorem backward_nonneg (hf : RayAC f s) (hb : ∃ B, ∀ x, s ≤ x → B ≤ f x)
    (hd : ∀ᵐ x, s ≤ x → Growth f x) : ∀ x, s ≤ x → 0 ≤ f x := by
  obtain ⟨B, hB⟩ := hb
  intro x hx
  refine bounded_below_comparison (hf.tail hx) ⟨B, fun y hy => hB y (hx.trans hy)⟩ ?_
  filter_upwards [hd] with y hdy hy hfy
  rw [sub_zero]
  exact (hdy (hx.trans hy)).1 hfy

variable {U W ξ P D K a : ℝ → ℝ}

/-- Pointwise data on the good set of times below the cutoff. The derivative
equations are in the subtracted form of the paper's forcing display. -/
structure ForcingAt (U W ξ P D K a : ℝ → ℝ) (x : ℝ) : Prop where
  a_nonneg : 0 ≤ a x
  a_le : a x ≤ 1
  P_pos : 0 < P x
  D_nonneg : 0 ≤ D x
  K_nonneg : 0 ≤ K x
  U_eq : deriv U x - (3 - 2 * a x) * U x = -W x - D x * P x
  W_eq : deriv W x - (2 - a x) * W x = -P x * (K x + (2 - ξ x) * D x)

theorem ForcingAt.growth_W {x : ℝ} (h : ForcingAt U W ξ P D K a x) (hξ : ξ x ≤ 2) :
    Growth W x := by
  refine growth_of_rate (c := 2 - a x) (by linarith [h.a_le]) (by linarith [h.a_nonneg]) ?_
  rw [← sub_nonpos, h.W_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.P_pos.le)
    (add_nonneg h.K_nonneg (mul_nonneg (sub_nonneg.mpr hξ) h.D_nonneg))

theorem ForcingAt.growth_U {x : ℝ} (h : ForcingAt U W ξ P D K a x) (hw : 0 ≤ W x) :
    Growth U x := by
  refine growth_of_rate (c := 3 - 2 * a x) (by linarith [h.a_le]) (by linarith [h.a_nonneg]) ?_
  rw [← sub_nonpos, h.U_eq]
  exact sub_nonpos.mpr ((neg_nonpos.mpr hw).trans (mul_nonneg h.D_nonneg h.P_pos.le))

/-- A positive endpoint forces strict positivity on the whole segment. -/
theorem finite_terminal (hst : s ≤ t) (hu : AbsolutelyContinuousOnInterval U s t)
    (hw : AbsolutelyContinuousOnInterval W s t)
    (hξ : ∀ x ∈ Icc s t, ξ x ≤ 2)
    (he : ∀ᵐ x, x ∈ Icc s t → ForcingAt U W ξ P D K a x)
    (ht : 0 < U t ∧ 0 < W t) :
    ∀ x ∈ Icc s t, 0 < U x ∧ 0 < W x := by
  have hw' : ∀ x ∈ Icc s t, 0 < W x := by
    refine backward_pos hst hw ?_ ht.2
    filter_upwards [he] with x hex hx
    exact (hex hx).growth_W (hξ x hx)
  have hu' : ∀ x ∈ Icc s t, 0 < U x := by
    refine backward_pos hst hu ?_ ht.1
    filter_upwards [he] with x hex hx
    exact (hex hx).growth_U (hw' x hx).le
  exact fun x hx => ⟨hu' x hx, hw' x hx⟩

/-- Without a crossing the two lower bounds replace terminal values. -/
theorem no_crossing (hu : RayAC U s) (hw : RayAC W s)
    (hb : ∃ B, ∀ x, s ≤ x → B ≤ U x ∧ B ≤ W x)
    (hξ : ∀ x, s ≤ x → ξ x ≤ 2)
    (he : ∀ᵐ x, s ≤ x → ForcingAt U W ξ P D K a x) :
    ∀ x, s ≤ x → 0 ≤ U x ∧ 0 ≤ W x := by
  obtain ⟨B, hB⟩ := hb
  have hw' : ∀ x, s ≤ x → 0 ≤ W x := by
    refine backward_nonneg hw ⟨B, fun x hx => (hB x hx).2⟩ ?_
    filter_upwards [he] with x hex hx
    exact (hex hx).growth_W (hξ x hx)
  have hu' : ∀ x, s ≤ x → 0 ≤ U x := by
    refine backward_nonneg hu ⟨B, fun x hx => (hB x hx).1⟩ ?_
    filter_upwards [he] with x hex hx
    exact (hex hx).growth_U (hw' x hx)
  exact fun x hx => ⟨hu' x hx, hw' x hx⟩

/-- Data used for the comparison at and after a given start. The equations
and forcing signs are required only below the cutoff, almost everywhere.
The common lower bound is used only if the whole ray stays below two. -/
structure System (U W ξ P D K a : ℝ → ℝ) (s : ℝ) : Prop where
  U_ac : RayAC U s
  W_ac : RayAC W s
  ξ_cont : ContinuousOn ξ (Ici s)
  forcing : ∀ᵐ x, s ≤ x → ξ x ≤ 2 → ForcingAt U W ξ P D K a x
  lower : ∃ B, ∀ x, s ≤ x → ξ x < 2 → B ≤ U x ∧ B ≤ W x
  U_high : ∀ x, s ≤ x → 2 ≤ ξ x → 0 < U x
  W_boundary : ∀ x, s ≤ x → ξ x = 2 → 0 < W x

namespace System

variable (h : System U W ξ P D K a s)

include h

theorem tail (hst : s ≤ t) : System U W ξ P D K a t := by
  obtain ⟨B, hB⟩ := h.lower
  refine ⟨h.U_ac.tail hst, h.W_ac.tail hst, h.ξ_cont.mono (Ici_subset_Ici.mpr hst), ?_,
    ⟨B, fun x hx => hB x (hst.trans hx)⟩, fun x hx => h.U_high x (hst.trans hx),
    fun x hx => h.W_boundary x (hst.trans hx)⟩
  filter_upwards [h.forcing] with x hex hx
  exact hex (hst.trans hx)

/-- A crossing at any later time gives strict positivity at the starting time. -/
theorem crossing (hs : ξ s < 2) (ht : ∃ y, s ≤ y ∧ 2 ≤ ξ y) :
    0 < U s ∧ 0 < W s := by
  obtain ⟨y, hy, hy'⟩ := ht
  obtain ⟨z, hz, heq, hlt⟩ := first_hit hy (h.ξ_cont.mono Icc_subset_Ici_self) hs hy'
  have hle (x : ℝ) (hx : x ∈ Icc s z) : ξ x ≤ 2 := by
    rcases hx.2.eq_or_lt with rfl | hxz
    · exact heq.le
    · exact (hlt x ⟨hx.1, hxz⟩).le
  have he : ∀ᵐ x, x ∈ Icc s z → ForcingAt U W ξ P D K a x := by
    filter_upwards [h.forcing] with x hex hx
    exact hex hx.1 (hle x hx)
  exact finite_terminal hz.1 (h.U_ac z hz.1) (h.W_ac z hz.1) hle he
    ⟨h.U_high z hz.1 heq.ge, h.W_boundary z hz.1 heq⟩ s (left_mem_Icc.mpr hz.1)

theorem below (hξ : ∀ x, s ≤ x → ξ x < 2) :
    ∀ x, s ≤ x → 0 ≤ U x ∧ 0 ≤ W x := by
  obtain ⟨B, hB⟩ := h.lower
  refine no_crossing (P := P) (D := D) (K := K) (a := a)
    h.U_ac h.W_ac ⟨B, fun x hx => hB x hx (hξ x hx)⟩
    (fun x hx => (hξ x hx).le) ?_
  filter_upwards [h.forcing] with x hex hx
  exact hex hx (hξ x hx).le

theorem comparison : 0 ≤ U s ∧ (ξ s ≤ 2 → 0 ≤ W s) := by
  rcases lt_or_ge (ξ s) 2 with hs | hs
  · by_cases ht : ∃ y, s ≤ y ∧ 2 ≤ ξ y
    · obtain ⟨hu, hw⟩ := h.crossing hs ht
      exact ⟨hu.le, fun _ => hw.le⟩
    push Not at ht
    obtain ⟨hu, hw⟩ := h.below ht s le_rfl
    exact ⟨hu, fun _ => hw⟩
  · exact ⟨(h.U_high s le_rfl hs).le, fun hle =>
      (h.W_boundary s le_rfl (le_antisymm hle hs)).le⟩

theorem global_comparison : ∀ x, s ≤ x → 0 ≤ U x ∧ (ξ x ≤ 2 → 0 ≤ W x) :=
  fun _ hx => (h.tail hx).comparison

theorem no_hit_of_eq (hs : U s = 0) : ∀ x, s ≤ x → ξ x < 2 := by
  have hs' : ξ s < 2 := lt_of_not_ge fun hge => (h.U_high s le_rfl hge).ne' hs
  intro x hx
  exact lt_of_not_ge fun hge => (h.crossing hs' ⟨x, hx, hge⟩).1.ne' hs

end System

/-- Continuity upgrades an a.e. identity, including at the starting point. -/
theorem eqOn_ray_of_ae {g : ℝ → ℝ} (hf : ContinuousOn f (Ici s)) (hg : ContinuousOn g (Ici s))
    (he : ∀ᵐ x, s ≤ x → f x = g x) : EqOn f g (Ici s) := by
  refine Measure.eqOn_of_ae_eq (μ := volume)
    ((ae_restrict_iff' measurableSet_Ici).mpr he) hf hg ?_
  rw [interior_Ici, closure_Ioi]

private theorem deriv_zero_on_ray (hz : ∀ x, s ≤ x → f x = 0) :
    ∀ᵐ x, s ≤ x → deriv f x = 0 := by
  filter_upwards [volume.ae_ne s] with x hne hx
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ici_mem_nhds (hx.lt_of_ne hne.symm)] with y hy
    exact hz y hy
  rw [he.deriv_eq, deriv_const]

/-- Equality in the first difference kills both forcings. No continuity
of the forcing K or of the rate a is assumed. -/
theorem System.rigidity (h : System U W ξ P D K a s) (hs : U s = 0) :
    (∀ x, s ≤ x → ξ x < 2 ∧ U x = 0 ∧ W x = 0) ∧
    (∀ᵐ x, s ≤ x → D x = 0 ∧ K x = 0) := by
  have hξ := h.no_hit_of_eq hs
  have hn := h.below hξ
  have he : ∀ᵐ x, s ≤ x → ForcingAt U W ξ P D K a x := by
    filter_upwards [h.forcing] with x hex hx
    exact hex hx (hξ x hx).le
  have hu (t : ℝ) (ht : s ≤ t) : U t = 0 := by
    refine zero_of_growth ht (h.U_ac t ht) ?_ (fun x hx => (hn x hx.1).1) hs
    filter_upwards [he] with x hex hx
    exact (hex hx.1).growth_U (hn x hx.1).2
  have hwd : ∀ᵐ x, s ≤ x → W x = 0 ∧ D x = 0 := by
    filter_upwards [he, deriv_zero_on_ray hu] with x hex hdx hx
    have H := hex hx
    have eq := H.U_eq
    rw [hdx hx, hu x hx, mul_zero, sub_zero] at eq
    have hw := (hn x hx).2
    have hdp := mul_nonneg H.D_nonneg H.P_pos.le
    have hp : D x * P x = 0 := by linarith
    exact ⟨by linarith, (mul_eq_zero.mp hp).resolve_right H.P_pos.ne'⟩
  have hw : ∀ x, s ≤ x → W x = 0 := by
    have heq : EqOn W (fun _ => 0) (Ici s) := by
      refine eqOn_ray_of_ae h.W_ac.continuousOn continuousOn_const ?_
      filter_upwards [hwd] with x hwx hx
      exact (hwx hx).1
    exact fun _ hx => heq hx
  refine ⟨fun x hx => ⟨hξ x hx, hu x hx, hw x hx⟩, ?_⟩
  filter_upwards [he, hwd, deriv_zero_on_ray hw] with x hex hwdx hdx hx
  have H := hex hx
  obtain ⟨hwx, hdx'⟩ := hwdx hx
  have eq := H.W_eq
  rw [hdx hx, hwx, hdx', mul_zero, mul_zero, sub_zero, add_zero] at eq
  exact ⟨hdx', (mul_eq_zero.mp eq.symm).resolve_left (neg_ne_zero.mpr H.P_pos.ne')⟩

/-- The two equality cases cannot alternate. Continuity first upgrades
the a.e. algebraic alternatives, then connectedness fixes a single one. -/
theorem System.rigidity_cases {σ : ℝ → ℝ} (h : System U W ξ P D K a s) (hs : U s = 0)
    (hD : ContinuousOn D (Ici s)) (hσ : ContinuousOn σ (Ici s))
    (hstrict : ∀ᵐ x, s ≤ x → ξ x < 2 → K x = 0 →
      (ξ x = 0 ∧ σ x = 0) ∨ (ξ x = 1 ∧ σ x = 1)) :
    (∀ x, s ≤ x → D x = 0) ∧
      ((∀ x, s ≤ x → ξ x = 0 ∧ σ x = 0) ∨ (∀ x, s ≤ x → ξ x = 1 ∧ σ x = 1)) := by
  obtain ⟨hz, hdk⟩ := h.rigidity hs
  have hd : EqOn D (fun _ => 0) (Ici s) := by
    refine eqOn_ray_of_ae hD continuousOn_const ?_
    filter_upwards [hdk] with x hx hxs
    exact (hx hxs).1
  have hp : ∀ᵐ x, s ≤ x → σ x = ξ x ∧ ξ x * (ξ x - 1) = 0 := by
    filter_upwards [hdk, hstrict] with x hx hst hxs
    rcases hst hxs (hz x hxs).1 (hx hxs).2 with ⟨hxi, hsig⟩ | ⟨hxi, hsig⟩ <;>
      simp [hxi, hsig]
  have heq : EqOn σ ξ (Ici s) := by
    refine eqOn_ray_of_ae hσ h.ξ_cont ?_
    filter_upwards [hp] with x hx hxs
    exact (hx hxs).1
  have hpoly : EqOn (fun x => ξ x * (ξ x - 1)) (fun _ => 0) (Ici s) := by
    refine eqOn_ray_of_ae (h.ξ_cont.mul (h.ξ_cont.sub continuousOn_const)) continuousOn_const ?_
    filter_upwards [hp] with x hx hxs
    exact (hx hxs).2
  have hmap : MapsTo ξ (Ici s) ({0, 1} : Set ℝ) := by
    intro x hx
    simpa only [mem_insert_iff, mem_singleton_iff, mul_eq_zero, sub_eq_zero] using hpoly hx
  have hconst (x : ℝ) (hx : s ≤ x) : ξ x = ξ s :=
    isPreconnected_Ici.constant_of_mapsTo ((finite_singleton (1 : ℝ)).insert 0).isDiscrete
      h.ξ_cont hmap hx (mem_Ici.mpr le_rfl)
  refine ⟨fun _ hx => hd hx, ?_⟩
  rcases (show ξ s = 0 ∨ ξ s = 1 from hmap (mem_Ici.mpr le_rfl)) with h0 | h1
  · exact Or.inl fun x hx =>
      ⟨(hconst x hx).trans h0, (heq hx).trans ((hconst x hx).trans h0)⟩
  · exact Or.inr fun x hx =>
      ⟨(hconst x hx).trans h1, (heq hx).trans ((hconst x hx).trans h1)⟩

/-- Scalar conclusion. Here EV is the conditional mean of V.
The comparison σ ≤ ξ - Dstar is just σ ≤ η in the paper's notation. -/
theorem System.rigidity_potential {σ Dstar V EV : ℝ → ℝ}
    (h : System U W ξ P D K a s) (hs : U s = 0)
    (hD : ContinuousOn D (Ici s)) (hσ : ContinuousOn σ (Ici s))
    (hstrict : ∀ᵐ x, s ≤ x → ξ x < 2 → K x = 0 →
      (ξ x = 0 ∧ σ x = 0) ∨ (ξ x = 1 ∧ σ x = 1))
    (hgap : ∀ x, s ≤ x → 0 ≤ Dstar x ∧ σ x ≤ ξ x - Dstar x ∧
      Dstar x = D x + 2 * (EV x - V x))
    (hac : RayAC EV s) (hmotion : ∀ᵐ x, s ≤ x → deriv EV x = EV x - V x) :
    ∀ x, s ≤ x → Dstar x = 0 ∧ EV x = V x ∧ V x = V s := by
  obtain ⟨hd, hcases⟩ := h.rigidity_cases hs hD hσ hstrict
  have heq (x : ℝ) (hx : s ≤ x) : Dstar x = 0 ∧ EV x = V x := by
    have hξσ : ξ x = σ x := by
      rcases hcases with h0 | h1
      · exact (h0 x hx).1.trans (h0 x hx).2.symm
      · exact (h1 x hx).1.trans (h1 x hx).2.symm
    obtain ⟨h0, h1, h2⟩ := hgap x hx
    constructor <;> linarith [hd x hx]
  intro x hx
  refine ⟨(heq x hx).1, (heq x hx).2, ?_⟩
  have hzero : ∀ᵐ y, y ∈ uIcc s x → HasDerivAt EV 0 y := by
    filter_upwards [hmotion, (hac x hx).ae_differentiableAt] with y hy hdiff hyx
    have hsy := (show y ∈ Icc s x by rwa [uIcc_of_le hx] at hyx).1
    exact (hdiff hyx).hasDerivAt.congr_deriv ((hy hsy).trans (sub_eq_zero.mpr (heq y hsy).2))
  obtain ⟨c, hc⟩ := (hac x hx).const_of_ae_hasDerivAt_zero hzero
  rw [← (heq x hx).2, ← (heq s le_rfl).2, hc x (by simp), hc s (by simp)]

/-! ## Applying the bounded comparison to the moments -/

theorem RayAC.exp (hf : RayAC f s) : RayAC (fun x => Real.exp (f x)) s := by
  intro t ht
  obtain ⟨B, hB⟩ := (hf t ht).exists_bound
  have hc : ContDiffOn ℝ 1 Real.exp (Icc (-B) B) := by fun_prop
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  refine hL.comp_absolutelyContinuousOnInterval ?_ (hf t ht)
  intro x hx
  exact abs_le.mp (by rw [← Real.norm_eq_abs]; exact hB x hx)

theorem RayAC.ae_diff (hf : RayAC f s) :
    ∀ᵐ x, s ≤ x → DifferentiableAt ℝ f x := by
  have hn (n : ℕ) : ∀ᵐ x, x ∈ Icc s (s + n) → DifferentiableAt ℝ f x := by
    have hsn : s ≤ s + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    simpa only [uIcc_of_le hsn] using (hf _ hsn).ae_differentiableAt
  filter_upwards [ae_all_iff.mpr hn] with x hx hsx
  obtain ⟨n, hnx⟩ := exists_nat_gt (x - s)
  exact hx n ⟨hsx, by linarith⟩

variable {Xi r q : ℝ → ℝ}

/-- Compare the weighted moment N f exp(Xi) by differentiating only a.e.
The unweighted equation is f' = c f - b. -/
theorem weighted_moment_le {N : ℝ} {c b : ℝ → ℝ}
    (hf : RayAC f s) (hXi : RayAC Xi s)
    (hb : ∀ x, s ≤ x → N * f x ≤ 6 ∧ Xi x ≤ 1 / 2)
    (he : ∀ᵐ x, s ≤ x → deriv f x = c x * f x - b x ∧
      1 ≤ c x + deriv Xi x ∧ N * b x * Real.exp (Xi x) ≤ C * (c x + deriv Xi x)) :
    N * f s * Real.exp (Xi s) ≤ C := by
  let F := fun x => N * f x * Real.exp (Xi x)
  have hF : RayAC F s := fun t ht => ((hf t ht).const_mul N).mul (hXi.exp t ht)
  have hB (x : ℝ) (hx : s ≤ x) : F x ≤ 6 * Real.exp (1 / 2) := by
    obtain ⟨h1, h2⟩ := hb x hx
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num))
  refine bounded_ratio (f := F) (s := s) (c := fun x => c x + deriv Xi x)
    (b := fun x => N * b x * Real.exp (Xi x)) hF ⟨_, hB⟩ ?_
  filter_upwards [he, hf.ae_diff, hXi.ae_diff] with x hex hfx hXix hx
  obtain ⟨hdf, h1, h2⟩ := hex hx
  refine ⟨?_, h1, h2⟩
  have hd := ((hfx hx).hasDerivAt.const_mul N).mul (hXix hx).hasDerivAt.exp
  change deriv F x = _
  rw [show deriv F x = _ from hd.deriv, hdf]
  dsimp [F]
  ring

/-- The two successive estimates in the global display. The hypotheses on
the two rates and the first ratio are the pointwise bounds of the profile argument. -/
theorem global_bounds (hr : RayAC r s) (hq : RayAC q s) (hXi : RayAC Xi s)
    (hb : ∀ x, s ≤ x → r x ≤ 1 ∧ q x ≤ 2 ∧ Xi x ≤ 1 / 2)
    (he : ∀ᵐ x, s ≤ x →
      deriv r x = (2 - a x) * r x - 1 ∧ deriv q x = (3 - 2 * a x) * q x - 2 * r x ∧
      1 ≤ 2 - a x + deriv Xi x ∧ 1 ≤ 3 - 2 * a x + deriv Xi x ∧
      6 * Real.exp (Xi x) ≤ (29 / 4) * (2 - a x + deriv Xi x)) :
    ∀ x, s ≤ x → 6 * r x * Real.exp (Xi x) ≤ 29 / 4 ∧
      3 * q x * Real.exp (Xi x) ≤ 29 / 4 := by
  have first (x : ℝ) (hx : s ≤ x) : 6 * r x * Real.exp (Xi x) ≤ 29 / 4 := by
    refine weighted_moment_le (c := fun y => 2 - a y) (b := fun _ => 1)
      (hr.tail hx) (hXi.tail hx) ?_ ?_
    · intro y hy
      obtain ⟨hry, _, hXiy⟩ := hb y (hx.trans hy)
      exact ⟨by linarith, hXiy⟩
    · filter_upwards [he] with y hey hy
      obtain ⟨hry, _, h1, _, hratio⟩ := hey (hx.trans hy)
      exact ⟨hry, h1, by simpa only [mul_one] using hratio⟩
  intro x hx
  refine ⟨first x hx, weighted_moment_le (c := fun y => 3 - 2 * a y)
    (b := fun y => 2 * r y) (hq.tail hx) (hXi.tail hx) ?_ ?_⟩
  · intro y hy
    obtain ⟨_, hqy, hXiy⟩ := hb y (hx.trans hy)
    exact ⟨by linarith, hXiy⟩
  · filter_upwards [he] with y hey hy
    obtain ⟨_, hqy, _, h2, _⟩ := hey (hx.trans hy)
    exact ⟨hqy, h2, by linarith [first y (hx.trans hy)]⟩

/-- Combine the integrated profile bounds with the pointwise Cauchy and ratio estimates.
In particular the first rate is at least one even at Xi = 0. -/
theorem global_bounds_of_pointwise {σ : ℝ → ℝ}
    (hr : RayAC r s) (hq : RayAC q s) (hXi : RayAC Xi s)
    (hb : ∃ B, ∀ x, s ≤ x → Xi x ≤ B)
    (hu : ∀ x, s ≤ x → r x ≤ 1 ∧ q x ≤ 2 ∧ 0 ≤ Xi x)
    (hd : ∀ᵐ x, s ≤ x → Xi x ≤ σ x / 2 ∧ σ x - Real.sqrt (σ x) ≤ deriv Xi x)
    (he : ∀ᵐ x, s ≤ x →
      deriv r x = (2 - a x) * r x - 1 ∧ deriv q x = (3 - 2 * a x) * q x - 2 * r x ∧
      3 / 2 + 2 * Xi x - 1 / 2 * Real.sqrt (1 + 8 * Xi x) ≤ 2 - a x + deriv Xi x ∧
      1 ≤ 3 - 2 * a x + deriv Xi x)
    (hratio : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 →
      24 / 29 ≤ Real.exp (-w) * (3 / 2 + 2 * w - 1 / 2 * Real.sqrt (1 + 8 * w))) :
    ∀ x, s ≤ x → 6 * r x * Real.exp (Xi x) ≤ 29 / 4 ∧
      3 * q x * Real.exp (Xi x) ≤ 29 / 4 := by
  obtain ⟨B, hB⟩ := hb
  have half (x : ℝ) (hx : s ≤ x) : Xi x ≤ 1 / 2 := by
    refine Xi_le_half (σ := σ) (hXi.tail hx) ⟨B, fun y hy => hB y (hx.trans hy)⟩ ?_
    filter_upwards [hd] with y hdy hy
    exact hdy (hx.trans hy)
  refine global_bounds (a := a) hr hq hXi ?_ ?_
  · intro x hx
    obtain ⟨hrx, hqx, _⟩ := hu x hx
    exact ⟨hrx, hqx, half x hx⟩
  · filter_upwards [he] with x hex hx
    obtain ⟨hrx, hqx, hc, hc'⟩ := hex hx
    have hnn := (hu x hx).2.2
    refine ⟨hrx, hqx, ?_, hc', ?_⟩
    · have hrad : 0 ≤ 1 + 8 * Xi x := by linarith
      nlinarith [Real.sq_sqrt hrad, sq_nonneg (Real.sqrt (1 + 8 * Xi x) - 1)]
    · have h := mul_le_mul_of_nonneg_left (hratio (Xi x) hnn (half x hx))
        (Real.exp_pos (Xi x)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
      linarith

theorem ratio_constant_lt_exp_two : (29 : ℝ) / 4 < Real.exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

/-- The weighted estimates give exactly the strict boundary data. -/
theorem boundary_of_global_bounds {p xi X u w r₀ q₀ : ℝ}
    (hp : p = Real.exp (xi - X)) (hu : u = p - 3 * q₀) (hw : w = (3 - xi) * p - 6 * r₀)
    (hr : 6 * r₀ * Real.exp X ≤ 29 / 4) (hq : 3 * q₀ * Real.exp X ≤ 29 / 4) :
    (2 ≤ xi → 0 < u) ∧ (xi = 2 → 0 < w) := by
  have hid : p * Real.exp X = Real.exp xi := by
    rw [hp, ← Real.exp_add, sub_add_cancel]
  have hlt (hxi : 2 ≤ xi) : 29 / 4 < p * Real.exp X := by
    rw [hid]
    exact ratio_constant_lt_exp_two.trans_le (Real.exp_le_exp.mpr hxi)
  constructor
  · intro hxi
    rw [hu, sub_pos]
    exact (mul_lt_mul_iff_left₀ (Real.exp_pos X)).mp (hq.trans_lt (hlt hxi))
  · intro hxi
    rw [hw, hxi, show (3 : ℝ) - 2 = 1 by norm_num, one_mul, sub_pos]
    exact (mul_lt_mul_iff_left₀ (Real.exp_pos X)).mp (hr.trans_lt (hlt hxi.ge))

/-- Assemble the comparison data from the actual moment formulas. The
definitions only have to hold on the ray. No boundedness or continuity
of U and W has to be supplied separately. -/
theorem system_of_moments (hr : RayAC r s) (hq : RayAC q s)
    (hξ : RayAC ξ s) (hXi : RayAC Xi s)
    (hdef : ∀ x, s ≤ x → P x = Real.exp (ξ x - Xi x) ∧
      U x = P x - 3 * q x ∧ W x = (3 - ξ x) * P x - 6 * r x)
    (hb : ∀ x, s ≤ x → r x ≤ 1 ∧ q x ≤ 2)
    (hg : ∀ x, s ≤ x → 6 * r x * Real.exp (Xi x) ≤ 29 / 4 ∧
      3 * q x * Real.exp (Xi x) ≤ 29 / 4)
    (he : ∀ᵐ x, s ≤ x → ξ x ≤ 2 →
      0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ D x ∧ 0 ≤ K x ∧
      deriv U x - (3 - 2 * a x) * U x = -W x - D x * P x ∧
      deriv W x - (2 - a x) * W x = -P x * (K x + (2 - ξ x) * D x)) :
    System U W ξ P D K a s := by
  have hP : RayAC P s := by
    have hdiff : RayAC (fun x => ξ x - Xi x) s := fun t ht => (hξ t ht).sub (hXi t ht)
    intro t ht
    apply (hdiff.exp t ht).congr
    rw [uIcc_of_le ht]
    exact fun x hx => (hdef x hx.1).1.symm
  have hp (x : ℝ) (hx : s ≤ x) : 0 < P x := by
    rw [(hdef x hx).1]
    exact Real.exp_pos _
  have hbd (x : ℝ) (hx : s ≤ x) : (2 ≤ ξ x → 0 < U x) ∧ (ξ x = 2 → 0 < W x) := by
    obtain ⟨hpx, hux, hwx⟩ := hdef x hx
    exact boundary_of_global_bounds hpx hux hwx (hg x hx).1 (hg x hx).2
  refine ⟨?_, ?_, hξ.continuousOn, ?_, ⟨-6, ?_⟩, fun x hx => (hbd x hx).1,
    fun x hx => (hbd x hx).2⟩
  · intro t ht
    apply ((hP t ht).sub ((hq t ht).const_mul 3)).congr
    rw [uIcc_of_le ht]
    exact fun x hx => (hdef x hx.1).2.1.symm
  · intro t ht
    have hc : AbsolutelyContinuousOnInterval (fun _ => (3 : ℝ)) s t :=
      (show ContDiffOn ℝ 1 (fun _ => (3 : ℝ)) (uIcc s t) by fun_prop).absolutelyContinuousOnInterval
    apply (((hc.sub (hξ t ht)).mul (hP t ht)).sub ((hr t ht).const_mul 6)).congr
    rw [uIcc_of_le ht]
    exact fun x hx => (hdef x hx.1).2.2.symm
  · filter_upwards [he] with x hex hx hxi
    obtain ⟨ha, ha', hd, hk, hu, hw⟩ := hex hx hxi
    exact ⟨ha, ha', hp x hx, hd, hk, hu, hw⟩
  · intro x hx hxi
    obtain ⟨_, hu, hw⟩ := hdef x hx
    obtain ⟨hrx, hqx⟩ := hb x hx
    have hprod := mul_pos (show 0 < 3 - ξ x by linarith) (hp x hx)
    constructor <;> linarith [hp x hx]

end Fibers.Global
