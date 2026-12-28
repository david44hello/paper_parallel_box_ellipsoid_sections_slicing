-- Adapted from https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/IsotropicConvex/BallBody.lean
-- Apache-2.0, see licenses/LICENSE.paperlib. Selected declarations and revised imports.
-- Taken from https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module PaperLib.Geometry.IsotropicConvex.BallBody. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import CubeLocal.Radial.TauCeti.Analysis.Convex.LogConcave
import CubeLocal.Radial.TauCeti.MeasureTheory.Constructions.HaarToSphere
import CubeLocal.Radial.TauCeti.MeasureTheory.Integral.Dilation

/-!
# Keith Ball's Convex Bodies $K_p(g)$

Coordinate-free theory of Keith Ball's bodies $K_p(g)$ for $g \colon E \to \mathbb{R}$ and $p > 0$,
defined via `lintegral` (`ℝ≥0∞`) to eliminate Bochner totalization junk values on divergent rays
($g \equiv 1$, $\mathbf{1}_{\{0\} \times \mathbb{R}}$, $g \equiv 0$):
$$
  K_p(g) := \Bigl\{ x \in E \;\Big|\; \mathrm{ofReal}(g(0)) \le
    \int_{(0,\infty)}^- \mathrm{ofReal}\bigl(p t^{p-1} g(t x)\bigr)\,dt \Bigr\}.
$$

## Main declarations

- **Core API**: `Convex.ballBodyIntegral`, `Convex.ballBody`, `Convex.mem_ballBody_iff`,
  `Convex.ballBodyIntegral_smul`, `Convex.smul_mem_ballBody_iff`, `Convex.starConvex_ballBody`,
  `Convex.ballBody_comp_linearMap`, `Convex.image_ballBody_comp_linearEquiv`,
  `Convex.neg_mem_ballBody_iff`, Bochner bridges (`Convex.ballBodyIntegral_eq_ofReal_integral`,
  `Convex.toReal_ballBodyIntegral_eq_integral`).
- **Radial formulas**: `Convex.radialFun_ballBody_eq_toReal`,
  `Convex.radialFun_ballBody_rpow_eq_toReal`, `Convex.radialFun_ballBody_eq_integral`,
  `Convex.radialFun_ballBody_rpow`, `Convex.smul_mem_ballBody_iff_le_radialFun`,
  `Convex.mem_ballBody_iff_one_le_radialFun`, `Convex.radialFun_ballBody_neg`.
- **Convexity**: `Convex.min_ballBodyIntegral_le_of_logConcave`, `Convex.convex_ballBody`.
- **Topology & body classes**: `Convex.zero_mem_interior_ballBody`,
  `Convex.isBounded_ballBody_of_isBounded_support`,
  `Convex.isClosed_ballBody_of_continuous_isBounded_support`,
  `Convex.isCompact_ballBody_of_continuous_isBounded_support`,
  `Convex.isStarBody_ballBody_of_continuous_isBounded_support`,
  `Convex.isCenteredSymmetricConvexBody_ballBody_of_continuous_isBounded_support`, and compact
  support corollaries `*_of_hasCompactSupport`.
- **Polar moments**: `Convex.measurable_ballBodyIntegral`, `Convex.measurableSet_ballBody`,
  `Convex.lintegral_ballBody_of_homogeneous`, `Convex.measure_ballBody_finrank`,
  `Convex.measureReal_ballBody_finrank`, `Convex.volume_ballBody_finrank`,
  `Convex.volume_real_ballBody_finrank`, `Convex.lintegral_ballBody_abs_inner_rpow`,
  `Convex.integrableOn_ballBody_abs_inner_rpow_iff`, `Convex.integral_ballBody_abs_inner_rpow`,
  `Convex.integral_ballBody_sq_inner`.
- **Witnesses**: `Convex.ballBody_indicator_Icc_neg_one_one`, `Convex.ballBody_one_const_one`,
  `Convex.not_isBounded_ballBody_one_const_one`, `Convex.not_isCompact_ballBody_one_const_one`,
  `Convex.ballBody_one_const_zero`, `Convex.volume_ballBody_one_const_zero`.
-/

@[expose] public section

open _root_.MeasureTheory Set Filter Metric
open scoped ENNReal Topology InnerProductSpace

namespace Convex

/-! ### Private radial-power & arithmetic helpers -/

private lemma ofReal_mul_le_iff {c : ℝ} (hc : 0 < c) {a b : ℝ≥0∞} :
    ENNReal.ofReal c * a ≤ ENNReal.ofReal c * b ↔ a ≤ b :=
  ⟨fun h ↦ by
    have hi := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
    simpa only [← mul_assoc, hi, one_mul] using mul_le_mul_right h (ENNReal.ofReal c)⁻¹,
    fun h ↦ mul_le_mul_right h _⟩

private lemma lintegral_Ioc_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (R ^ p / p) := by
  have hint := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (r := p - 1)
    (by linarith)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hint)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hp.ne', sub_zero]

private lemma lintegral_Ioi_rpow_sub_one {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  have hRp : 0 < (c.toReal + 1) * p :=
    mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one) hp
  set R : ℝ := ((c.toReal + 1) * p) ^ p⁻¹
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
    _ ≤ ENNReal.ofReal (c.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (p - 1)) := by
        rw [lintegral_Ioc_rpow_sub_one hp (Real.rpow_nonneg hRp.le _),
          Real.rpow_inv_rpow hRp.le hp.ne', mul_div_cancel_right₀ _ hp.ne']
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_mono_set Ioc_subset_Ioi_self

/-! ### Core definitions and basic API -/

section Core

variable {E : Type*}

/-- The ray moment integral $\int_0^\infty p t^{p-1} g(t x)_+\,dt \in [0, \infty]$ defining
Keith Ball's body $K_p(g)$. Using `lintegral` (`ℝ≥0∞`) avoids Bochner junk values on divergent
rays. -/
noncomputable def ballBodyIntegral [SMul ℝ E] (p : ℝ) (g : E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * g (t • x))

/-- Definitional unfolding of `Convex.ballBodyIntegral`. -/
theorem ballBodyIntegral_def [SMul ℝ E] (p : ℝ) (g : E → ℝ) (x : E) :
    ballBodyIntegral p g x =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * g (t • x)) := rfl

/-- Keith Ball's body $K_p(g) = \{x \in E \mid \mathrm{ofReal}(g(0)) \le I_p(g, x)\}$. -/
def ballBody [Zero E] [SMul ℝ E] (p : ℝ) (g : E → ℝ) : Set E :=
  {x : E | ENNReal.ofReal (g 0) ≤ ballBodyIntegral p g x}

/-- Membership characterization of `Convex.ballBody`. -/
@[simp, grind =]
theorem mem_ballBody_iff [Zero E] [SMul ℝ E] {p : ℝ} {g : E → ℝ} {x : E} :
    x ∈ ballBody p g ↔ ENNReal.ofReal (g 0) ≤ ballBodyIntegral p g x := Iff.rfl

/-- Replacing $g$ by $y \mapsto \max (g\,y)\, 0$ preserves `ballBodyIntegral` for $p \ge 0$. -/
theorem ballBodyIntegral_max_zero [SMul ℝ E] {p : ℝ} (hp : 0 ≤ p) (g : E → ℝ) (x : E) :
    ballBodyIntegral p (fun y ↦ max (g y) 0) x = ballBodyIntegral p g x := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hw : 0 ≤ p * t ^ (p - 1) := mul_nonneg hp (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  dsimp only; rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_mul hw]
  congr 1; rcases le_or_gt (g (t • x)) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
  · rw [max_eq_left h.le]

end Core

section ModuleAPI

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- When $p > 0$ and $g(0) > 0$, the ray integral at the origin diverges to $\infty$. -/
theorem ballBodyIntegral_zero_of_pos {p : ℝ} (hp : 0 < p) {g : E → ℝ} (hg0 : 0 < g 0) :
    ballBodyIntegral p g (0 : E) = ⊤ := by
  rw [ballBodyIntegral_def, setLIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
      rw [smul_zero, show p * t ^ (p - 1) * g 0 = (p * g 0) * t ^ (p - 1) by ring,
        ENNReal.ofReal_mul (mul_pos hp hg0).le]),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow_sub_one hp,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hp hg0)).ne']

/-- For every $p > 0$ and arbitrary $g \colon E \to \mathbb{R}$, the origin belongs to $K_p(g)$. -/
theorem zero_mem_ballBody {p : ℝ} (hp : 0 < p) (g : E → ℝ) : (0 : E) ∈ ballBody p g := by
  rcases le_or_gt (g 0) 0 with h0 | h0
  · simp [ENNReal.ofReal_eq_zero.mpr h0]
  · rw [mem_ballBody_iff, ballBodyIntegral_zero_of_pos hp h0]; exact le_top

/-- Scaling homogeneity of `ballBodyIntegral`: for $c > 0$, $I_p(g, c x) = c^{-p} I_p(g, x)$ with
no measurability hypothesis on $g$. -/
theorem ballBodyIntegral_smul {p : ℝ} {c : ℝ} (hc : 0 < c) (g : E → ℝ) (x : E) :
    ballBodyIntegral p g (c • x) = ENNReal.ofReal (c ^ (-p)) * ballBodyIntegral p g x := by
  let Ff : ℝ → ℝ≥0∞ :=
    (Ioi (0 : ℝ)).indicator fun s ↦ ENNReal.ofReal (p * s ^ (p - 1) * g (s • x))
  let Gf : ℝ → ℝ≥0∞ :=
    (Ioi (0 : ℝ)).indicator fun t ↦ ENNReal.ofReal (p * t ^ (p - 1) * g (t • (c • x)))
  have hF : ∀ t : ℝ, Ff (c * t) = ENNReal.ofReal (c ^ (p - 1)) * Gf t := fun t ↦ by
    by_cases ht : 0 < t
    · simp only [Ff, Gf, indicator_of_mem (mem_Ioi.mpr (mul_pos hc ht)),
        indicator_of_mem (mem_Ioi.mpr ht)]
      rw [Real.mul_rpow hc.le ht.le, smul_smul,
        show p * (c ^ (p - 1) * t ^ (p - 1)) * g ((c * t) • x) =
          c ^ (p - 1) * (p * t ^ (p - 1) * g ((t * c) • x)) by ring_nf,
        ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    · simp only [Ff, Gf, indicator_of_notMem (show c * t ∉ Ioi (0 : ℝ) from
        fun h ↦ ht (pos_of_mul_pos_right h hc.le)),
        indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), mul_zero]
  have hcomp := Measure.lintegral_comp_smul (volume : Measure ℝ) Ff hc.ne'
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc)] at hcomp
  have hcp : 0 < c ^ (p - 1) := Real.rpow_pos_of_pos hc _
  have hEq : ENNReal.ofReal (c ^ (p - 1)) * ∫⁻ t, Gf t = ENNReal.ofReal c⁻¹ * ∫⁻ s, Ff s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simpa only [← hF] using hcomp
  have hinv := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcp).ne' ENNReal.ofReal_ne_top
  have hmul : (ENNReal.ofReal (c ^ (p - 1)))⁻¹ * ENNReal.ofReal c⁻¹ =
      ENNReal.ofReal (c ^ (-p)) := by
    rw [← ENNReal.ofReal_inv_of_pos hcp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcp.le)]
    congr 1; rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]; congr 1; ring
  have hres := congrArg ((ENNReal.ofReal (c ^ (p - 1)))⁻¹ * ·) hEq
  simp only [← mul_assoc, hinv, one_mul, hmul] at hres
  simpa only [ballBodyIntegral_def, Ff, Gf, lintegral_indicator measurableSet_Ioi] using hres

/-- Membership criterion for positive dilates in `ballBody p g`. -/
theorem smul_mem_ballBody_iff {p : ℝ} {c : ℝ} (hc : 0 < c) {g : E → ℝ} {x : E} :
    c • x ∈ ballBody p g ↔ ENNReal.ofReal (c ^ p * g 0) ≤ ballBodyIntegral p g x := by
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hcancel : ENNReal.ofReal (c ^ p) * ENNReal.ofReal (c ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul hcp.le, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  rw [mem_ballBody_iff, ballBodyIntegral_smul hc g x, ← ofReal_mul_le_iff hcp,
    ← mul_assoc, hcancel, one_mul, ENNReal.ofReal_mul hcp.le]

end ModuleAPI

section Symmetry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evenness of $g$ implies evenness of `ballBodyIntegral p g`. -/
theorem ballBodyIntegral_neg {p : ℝ} {g : E → ℝ} (heven : ∀ y, g (-y) = g y) (x : E) :
    ballBodyIntegral p g (-x) = ballBodyIntegral p g x := by
  simp only [ballBodyIntegral_def, smul_neg, heven]

/-- If $g$ is even ($\forall y,\, g(-y) = g(y)$), then $K_p(g)$ is centrally symmetric. -/
theorem neg_mem_ballBody_iff {p : ℝ} {g : E → ℝ} (heven : ∀ y, g (-y) = g y) {x : E} :
    -x ∈ ballBody p g ↔ x ∈ ballBody p g := by
  simp only [mem_ballBody_iff, ballBodyIntegral_neg heven]

end Symmetry

/-! ### Radial function formulas -/

section RadialFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma radialSet_ballBody_eq_Icc {p : ℝ} (hp : 0 < p) {g : E → ℝ} (hg0 : 0 < g 0)
    {u : E} (hfin : ballBodyIntegral p g u < ⊤) :
    {c : ℝ | 0 ≤ c ∧ c • u ∈ ballBody p g} =
      Icc 0 (((ballBodyIntegral p g u).toReal / g 0) ^ (1 / p)) := by
  set I : ℝ := (ballBodyIntegral p g u).toReal
  have hdiv : 0 ≤ I / g 0 := div_nonneg ENNReal.toReal_nonneg hg0.le
  ext c; simp only [mem_ofPred_eq]; rw [Set.mem_Icc]
  refine and_congr_right fun hc ↦ ?_
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mem_ballBody hp g, true_iff]; exact Real.rpow_nonneg hdiv _
  · rw [smul_mem_ballBody_iff hc_pos, ← ENNReal.ofReal_toReal hfin.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← le_div_iff₀ hg0, one_div,
      Real.le_rpow_inv_iff_of_pos hc_pos.le hdiv hp]

end RadialFormula

/-! ### Keith Ball's convexity theorem -/

section BallConvexity

private lemma countable_sdiff_interior_of_convex_real {S : Set ℝ} (hS : Convex ℝ S) :
    (S \ interior S).Countable := by
  refine ((show Set.Subsingleton {t ∈ S | ∀ x ∈ S, t ≤ x} from
    fun _ ha _ hb ↦ le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)).countable.union
    (show Set.Subsingleton {t ∈ S | ∀ x ∈ S, x ≤ t} from
    fun _ ha _ hb ↦ le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)).countable).mono fun t ht ↦ ?_
  by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_and] at h; push Not at h
  obtain ⟨x, hxS, hxt⟩ := h.1 ht.1; obtain ⟨z, hzS, htz⟩ := h.2 ht.1
  exact ht.2 (mem_interior.mpr ⟨Ioo x z,
    fun _ hy ↦ hS.ordConnected.out hxS hzS ⟨hy.1.le, hy.2.le⟩, isOpen_Ioo, ⟨hxt, htz⟩⟩)

private lemma convex_support_inter_Ioi {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) :
    Convex ℝ (Function.support f ∩ Ioi (0 : ℝ)) := by
  have hsupp : Function.support f = Function.support (fun t ↦ ENNReal.ofReal (f t)) := by
    ext t; simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨fun h ↦ lt_of_le_of_ne (hf_nn t) (Ne.symm h), fun h ↦ h.ne'⟩
  exact (hsupp ▸ hf.convex_support).inter (convex_Ioi 0)

private lemma continuousOn_interior_pos_of_logConcave_real {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) :
    ContinuousOn f (interior (Function.support f ∩ Ioi (0 : ℝ))) := by
  have hconc : ConcaveOn ℝ (interior (Function.support f ∩ Ioi (0 : ℝ))) (Real.log ∘ f) := by
    refine ⟨(convex_support_inter_Ioi hf_nn hf).interior, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hfx : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm (interior_subset hx).1)
    have hfy : 0 < f y := lt_of_le_of_ne (hf_nn y) (Ne.symm (interior_subset hy).1)
    have hle := hf.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
    rw [ENNReal.ofReal_rpow_of_nonneg hfx.le ha, ENNReal.ofReal_rpow_of_nonneg hfy.le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le a),
      ENNReal.ofReal_le_ofReal_iff (hf_nn _)] at hle
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hfx a) (Real.rpow_pos_of_pos hfy b)) hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hfx a).ne' (Real.rpow_pos_of_pos hfy b).ne',
      Real.log_rpow hfx, Real.log_rpow hfy] at hlog
    simpa only [Function.comp_apply, smul_eq_mul] using hlog
  exact (Real.continuous_exp.comp_continuousOn (hconc.continuousOn isOpen_interior)).congr
    fun t ht ↦ (Real.exp_log (lt_of_le_of_ne (hf_nn t) (Ne.symm (interior_subset ht).1))).symm

private lemma lintegral_Ioi_eq_iSup_rat_Icc {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) :
    let U := interior (Function.support f ∩ Ioi (0 : ℝ))
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * f t)) =
      ⨆ pq : {pq : ℚ × ℚ // pq.1 < pq.2 ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U},
        ENNReal.ofReal (∫ t in (pq.val.1 : ℝ)..(pq.val.2 : ℝ), p * t ^ (p - 1) * f t) := by
  intro U
  have hS_conv : Convex ℝ (Function.support f ∩ Ioi (0 : ℝ)) := convex_support_inter_Ioi hf_nn hf
  have hU_sub : U ⊆ Ioi (0 : ℝ) := interior_subset.trans inter_subset_right
  set h : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) * f t
  have hcont_h : ContinuousOn h U := (continuousOn_const.mul (continuousOn_id.rpow_const
    fun _ ht ↦ Or.inl (hU_sub ht).ne')).mul (continuousOn_interior_pos_of_logConcave_real hf_nn hf)
  have hIoi_eq_U : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) =
      ∫⁻ t in U, ENNReal.ofReal (h t) := by
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator isOpen_interior.measurableSet]
    refine lintegral_congr_ae (ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_)
      ((countable_sdiff_interior_of_convex_real hS_conv).measure_zero volume)))
    simp only [mem_ofPred_eq] at ht; by_contra hnot
    by_cases htU : t ∈ U
    · exact ht (by rw [indicator_of_mem (hU_sub htU), indicator_of_mem htU])
    · by_cases htI : t ∈ Ioi (0 : ℝ)
      · have hft : f t = 0 := Function.notMem_support.mp fun hs ↦ hnot ⟨⟨hs, htI⟩, htU⟩
        exact ht (by rw [indicator_of_mem htI, indicator_of_notMem htU]; simp [h, hft])
      · exact ht (by rw [indicator_of_notMem htI, indicator_of_notMem htU])
  let J := {pq : ℚ × ℚ // pq.1 < pq.2 ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
  have hunion : (⋃ pq : J, Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) = U := by
    ext t; refine ⟨fun h ↦ by obtain ⟨_, ⟨pq, rfl⟩, ht⟩ := h; exact pq.property.2 ht, fun ht ↦ ?_⟩
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
    obtain ⟨q₁, h1, h1'⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨q₂, h2, h2'⟩ := exists_rat_btwn (show t < t + δ by linarith)
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), Rat.cast_lt.mp (h1'.trans h2), fun s hs ↦ hB (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩,
      ⟨h1'.le, h2.le⟩⟩
  have hdir : Directed (· ⊆ ·) (fun pq : J ↦ Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) := fun x y ↦ by
    have haU : ((min x.val.1 y.val.1 : ℚ) : ℝ) ∈ U := by
      rcases min_choice x.val.1 y.val.1 with ha | ha <;> rw [ha]
      · exact x.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
      · exact y.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
    have hbU : ((max x.val.2 y.val.2 : ℚ) : ℝ) ∈ U := by
      rcases max_choice x.val.2 y.val.2 with hb | hb <;> rw [hb]
      · exact x.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
      · exact y.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
    refine ⟨⟨(min x.val.1 y.val.1, max x.val.2 y.val.2),
      (min_le_left _ _).trans_lt (x.property.1.trans_le (le_max_left _ _)),
      fun _ hs ↦ hS_conv.interior.ordConnected.out haU hbU hs⟩,
      Icc_subset_Icc (Rat.cast_le.mpr (min_le_left _ _)) (Rat.cast_le.mpr (le_max_left _ _)),
      Icc_subset_Icc (Rat.cast_le.mpr (min_le_right _ _)) (Rat.cast_le.mpr (le_max_right _ _))⟩
  conv_lhs =>
    rw [hIoi_eq_U, ← hunion, setLIntegral_iUnion_of_directed (fun t ↦ ENNReal.ofReal (h t)) hdir]
  refine iSup_congr (α := ℝ≥0∞) fun pq ↦ ?_
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((hcont_h.mono pq.property.2).integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ mul_nonneg (mul_nonneg hp.le
        (Real.rpow_nonneg (hU_sub (pq.property.2 ht)).le _)) (hf_nn t)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (Rat.cast_le.mpr pq.property.1.le)]

private lemma exists_quantile_inverse {h : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hh_cont : ContinuousOn h (Icc c d)) (hh_pos : ∀ x ∈ Icc c d, 0 < h x) :
    let A := ∫ t in c..d, h t
    0 < A ∧ ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = c ∧ r 1 = d ∧
      (∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt r (A / h (r u)) u) := by
  intro A
  set F : ℝ → ℝ := fun x ↦ ∫ t in c..x, h t
  have hint_cd : IntervalIntegrable h volume c d := hh_cont.intervalIntegrable_of_Icc hcd.le
  have hA_pos : 0 < A := intervalIntegral.integral_pos hcd hh_cont
    (fun x hx ↦ (hh_pos x ⟨hx.1.le, hx.2⟩).le) ⟨c, left_mem_Icc.mpr hcd.le, hh_pos c
      (left_mem_Icc.mpr hcd.le)⟩
  have hF_deriv : ∀ x ∈ Ioo c d, HasDerivAt F (h x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hint_cd.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hcd.le ▸ Ioo_subset_Icc_self hx)))
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hh_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hF_mono : StrictMonoOn F (Icc c d) := fun x hx y hy hxy ↦ by
    have hpos := intervalIntegral.integral_pos hxy (hh_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ (hh_pos t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩).le)
      ⟨x, left_mem_Icc.mpr hxy.le, hh_pos x hx⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_cd.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hcd.le]; exact Icc_subset_Icc_right hx.2))
      (hint_cd.mono_set (by
        rw [uIcc_of_le hxy.le, uIcc_of_le hcd.le]; exact Icc_subset_Icc hx.1 hy.2))]
  have hF_cont : ContinuousOn F (Icc c d) :=
    uIcc_of_le hcd.le ▸ intervalIntegral.continuousOn_primitive_interval' hint_cd left_mem_uIcc
  have hFc : F c = 0 := intervalIntegral.integral_same
  have hbij : BijOn F (Icc c d) (Icc 0 A) :=
    ⟨fun x hx ↦ ⟨hFc ▸ hF_mono.monotoneOn (left_mem_Icc.mpr hcd.le) hx hx.1,
      hF_mono.monotoneOn hx (right_mem_Icc.mpr hcd.le) hx.2⟩,
      hF_mono.injOn, by
        have hsurj : Icc (F c) (F d) ⊆ F '' Icc c d := intermediate_value_Icc hcd.le hF_cont
        rw [hFc] at hsurj; exact hsurj⟩
  let e : Icc c d ≃ Icc 0 A := hbij.equiv F
  have he_cont : Continuous e :=
    (hF_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  have : CompactSpace (Icc c d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let he : Icc c d ≃ₜ Icc 0 A := he_cont.homeoOfEquivCompactToT2
  let clamp : ℝ → Icc (0 : ℝ) A := fun y ↦
    ⟨max 0 (min A y), le_max_left _ _, max_le hA_pos.le (min_le_left _ _)⟩
  let r : ℝ → ℝ := fun u ↦ (he.symm (clamp (A * u))).val
  have hr_cont : Continuous r := continuous_subtypeVal.comp (he.symm.continuous.comp
    ((continuous_const.max (continuous_const.min
      (continuous_const.mul continuous_id))).subtype_mk _))
  have hFr : ∀ u ∈ Icc (0 : ℝ) 1, F (r u) = A * u := fun u hu ↦ by
    have hau : A * u ∈ Icc 0 A := ⟨mul_nonneg hA_pos.le hu.1, mul_le_of_le_one_right hA_pos.le hu.2⟩
    have hcl : clamp (A * u) = ⟨A * u, hau⟩ := by
      ext; dsimp [clamp]; rw [min_eq_right hau.2, max_eq_right hau.1]
    exact (congrArg Subtype.val (he.apply_symm_apply (clamp (A * u)))).trans (by rw [hcl])
  have hr_mem : ∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d := fun _ _ ↦ (he.symm _).property
  refine ⟨hA_pos, r, hr_cont,
    hF_mono.injOn (hr_mem 0 ⟨le_rfl, zero_le_one⟩) (left_mem_Icc.mpr hcd.le)
      (by rw [hFr 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hFc]),
    hF_mono.injOn (hr_mem 1 ⟨zero_le_one, le_rfl⟩) (right_mem_Icc.mpr hcd.le)
      (by rw [hFr 1 ⟨zero_le_one, le_rfl⟩, mul_one]), hr_mem, fun u hu ↦ ?_⟩
  have hru_Ioo : r u ∈ Ioo c d := by
    have hm := hr_mem u (Ioo_subset_Icc_self hu); have h0 := hFr u (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne hm.1 fun heq ↦ ?_, lt_of_le_of_ne hm.2 fun heq ↦ ?_⟩
    · rw [← heq, hFc] at h0; nlinarith [hu.1]
    · rw [heq] at h0; nlinarith [hu.2]
  have hinv_ev : ∀ᶠ v in 𝓝 u, F (r v) / A = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    rw [hFr v (Ioo_subset_Icc_self hv), mul_div_cancel_left₀ _ hA_pos.ne']
  simpa only [inv_div] using ((hF_deriv (r u) hru_Ioo).div_const A).of_local_left_inverse
    hr_cont.continuousAt
    (div_ne_zero (hh_pos (r u) (hr_mem u (Ioo_subset_Icc_self hu))).ne' hA_pos.ne') hinv_ev

private lemma log_weighted_le {θ x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) (hy : 0 < y) :
    θ * Real.log x + (1 - θ) * Real.log y ≤ Real.log (θ * x + (1 - θ) * y) := by
  have hm : 0 < θ * x + (1 - θ) * y := add_pos (mul_pos hθ0 hx) (mul_pos (sub_pos.mpr hθ1) hy)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hm)
  rw [Real.log_div hx.ne' hm.ne'] at h1; rw [Real.log_div hy.ne' hm.ne'] at h2
  have hsum : θ * (x / (θ * x + (1 - θ) * y) - 1) +
      (1 - θ) * (y / (θ * x + (1 - θ) * y) - 1) = 0 := by field_simp [hm.ne']; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hθ0.le, mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hθ1).le]

private lemma log_weighted_ballBody_step {p a b r s r' s' f₁ f₂ f₃ A B : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hr : 0 < r) (hs : 0 < s)
    (hr' : 0 < r') (hs' : 0 < s') (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hA : A = p * r ^ (p - 1) * f₁ * r') (hB : B = p * s ^ (p - 1) * f₂ * s')
    (hlog : f₁ ^ (a * (a / r + b / s)⁻¹ / r) * f₂ ^ (1 - a * (a / r + b / s)⁻¹ / r) ≤ f₃) :
    let τ := (a / r + b / s)⁻¹
    let τ' := τ ^ 2 * (a * r' / r ^ 2 + b * s' / s ^ 2)
    min A B ≤ p * τ ^ (p - 1) * f₃ * τ' := by
  intro τ τ'
  have hden : 0 < a / r + b / s := by positivity
  have hτ : 0 < τ := inv_pos.mpr hden; have hτ' : 0 < τ' := by positivity
  set θ : ℝ := a * τ / r; have hθ0 : 0 < θ := by positivity
  have h1θ : 1 - θ = b * τ / s := by
    have : a * τ / r + b * τ / s = 1 := by
      rw [show a * τ / r + b * τ / s = (a / r + b / s) * τ by ring, mul_inv_cancel₀ hden.ne']
    linarith
  have hθ1 : θ < 1 := sub_pos.mp (by rw [h1θ]; positivity)
  have hA_pos : 0 < A := by rw [hA]; positivity
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hf₃ : 0 < f₃ := lt_of_lt_of_le (by positivity) hlog
  have hR_pos : 0 < p * τ ^ (p - 1) * f₃ * τ' := by positivity
  have hlog_fac : ∀ (x y f : ℝ), 0 < x → 0 < y → 0 < f → Real.log (p * x ^ (p - 1) * f * y) =
      Real.log p + p * Real.log x + Real.log f + Real.log (y / x) := fun x y f hx hy hf ↦ by
    rw [show p * x ^ (p - 1) * f * y = p * x ^ p * f * (y / x) by
        rw [Real.rpow_sub_one hx.ne' p]; field_simp [hx.ne'],
      Real.log_mul (by positivity) (div_pos hy hx).ne', Real.log_mul (by positivity) hf.ne',
      Real.log_mul hp.ne' (Real.rpow_pos_of_pos hx p).ne', Real.log_rpow hx]
  have hgibbs : θ * Real.log r + (1 - θ) * Real.log s ≤ Real.log τ := by
    have hw := log_weighted_le hθ0 hθ1 (div_pos hr hτ) (div_pos hs hτ)
    rw [show θ * (r / τ) + (1 - θ) * (s / τ) = 1 by
        rw [h1θ]; dsimp [θ]; field_simp [hτ.ne', hr.ne', hs.ne']; linarith,
      Real.log_one, Real.log_div hr.ne' hτ.ne', Real.log_div hs.ne' hτ.ne'] at hw; linarith
  have hderiv_log : θ * Real.log (r' / r) + (1 - θ) * Real.log (s' / s) ≤ Real.log (τ' / τ) := by
    have hw := log_weighted_le hθ0 hθ1 (div_pos hr' hr) (div_pos hs' hs)
    rwa [show θ * (r' / r) + (1 - θ) * (s' / s) = τ' / τ by
      rw [h1θ]; dsimp [θ, τ']; field_simp [hτ.ne', hr.ne', hs.ne']] at hw
  have hf_log : θ * Real.log f₁ + (1 - θ) * Real.log f₂ ≤ Real.log f₃ := by
    have h := Real.log_le_log (by positivity) hlog
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hf₁, Real.log_rpow hf₂] at h
  have hmin_log : Real.log (min A B) ≤ θ * Real.log A + (1 - θ) * Real.log B := by
    nlinarith [Real.log_le_log (lt_min hA_pos hB_pos) (min_le_left A B),
      Real.log_le_log (lt_min hA_pos hB_pos) (min_le_right A B)]
  have hall : Real.log (min A B) ≤ Real.log (p * τ ^ (p - 1) * f₃ * τ') := by
    rw [(congrArg Real.log hA).trans (hlog_fac r r' f₁ hr hr' hf₁),
      (congrArg Real.log hB).trans (hlog_fac s s' f₂ hs hs' hf₂)] at hmin_log
    rw [hlog_fac τ τ' f₃ hτ hτ' hf₃]; nlinarith [mul_le_mul_of_nonneg_left hgibbs hp.le]
  simpa only [Real.exp_log (lt_min hA_pos hB_pos), Real.exp_log hR_pos] using
    Real.exp_le_exp.mpr hall

private lemma ballBody_compact_min_le {p a b c₁ d₁ c₂ d₂ : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hc₁ : 0 < c₁) (hcd₁ : c₁ < d₁) (hc₂ : 0 < c₂) (hcd₂ : c₂ < d₂)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁_cont : ContinuousOn f₁ (Icc c₁ d₁))
    (hf₁_pos : ∀ x ∈ Icc c₁ d₁, 0 < f₁ x) (hf₂_cont : ContinuousOn f₂ (Icc c₂ d₂))
    (hf₂_pos : ∀ x ∈ Icc c₂ d₂, 0 < f₂ x)
    (hf₃_cont : ContinuousOn f₃ (Icc (a / c₁ + b / c₂)⁻¹ (a / d₁ + b / d₂)⁻¹))
    (hlog : ∀ r ∈ Icc c₁ d₁, ∀ s ∈ Icc c₂ d₂,
      f₁ r ^ (a * (a / r + b / s)⁻¹ / r) * f₂ s ^ (1 - a * (a / r + b / s)⁻¹ / r) ≤
        f₃ (a / r + b / s)⁻¹) :
    min (∫ t in c₁..d₁, p * t ^ (p - 1) * f₁ t) (∫ t in c₂..d₂, p * t ^ (p - 1) * f₂ t) ≤
      ∫ t in (a / c₁ + b / c₂)⁻¹..(a / d₁ + b / d₂)⁻¹, p * t ^ (p - 1) * f₃ t := by
  have hwt_cont : ∀ {u v : ℝ} (hu : 0 < u) {f : ℝ → ℝ}, ContinuousOn f (Icc u v) →
      ContinuousOn (fun t ↦ p * t ^ (p - 1) * f t) (Icc u v) := fun {_ _} hu {_} hf ↦
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (hu.trans_le (Set.mem_Icc.mp hx).1).ne')).mul hf
  set h₁ : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) * f₁ t
  set h₂ : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) * f₂ t
  set h₃ : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) * f₃ t
  have hh₁_pos : ∀ x ∈ Icc c₁ d₁, 0 < h₁ x := fun x hx ↦
    mul_pos (mul_pos hp (Real.rpow_pos_of_pos (hc₁.trans_le hx.1) _)) (hf₁_pos x hx)
  have hh₂_pos : ∀ x ∈ Icc c₂ d₂, 0 < h₂ x := fun x hx ↦
    mul_pos (mul_pos hp (Real.rpow_pos_of_pos (hc₂.trans_le hx.1) _)) (hf₂_pos x hx)
  obtain ⟨hA_pos, r, hr_cont, hr0, hr1, hr_mem, hr_deriv⟩ :=
    exists_quantile_inverse hcd₁ (hwt_cont hc₁ hf₁_cont) hh₁_pos
  obtain ⟨hB_pos, s, hs_cont, hs0, hs1, hs_mem, hs_deriv⟩ :=
    exists_quantile_inverse hcd₂ (hwt_cont hc₂ hf₂_cont) hh₂_pos
  set A : ℝ := ∫ t in c₁..d₁, h₁ t; set B : ℝ := ∫ t in c₂..d₂, h₂ t
  set τ : ℝ → ℝ := fun u ↦ (a / r u + b / s u)⁻¹
  set r' : ℝ → ℝ := fun u ↦ A / h₁ (r u); set s' : ℝ → ℝ := fun u ↦ B / h₂ (s u)
  set τ' : ℝ → ℝ := fun u ↦ τ u ^ 2 * (a * r' u / r u ^ 2 + b * s' u / s u ^ 2)
  have hr_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < r u := fun u hu ↦ hc₁.trans_le (hr_mem u hu).1
  have hs_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < s u := fun u hu ↦ hc₂.trans_le (hs_mem u hu).1
  have hden_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < a / r u + b / s u := fun u hu ↦
    add_pos (div_pos ha (hr_pos u hu)) (div_pos hb (hs_pos u hu))
  have hτ_cont : ContinuousOn τ (Icc 0 1) :=
    ((continuousOn_const.div hr_cont.continuousOn fun u hu ↦ (hr_pos u hu).ne').add
      (continuousOn_const.div hs_cont.continuousOn fun u hu ↦ (hs_pos u hu).ne')).inv₀
      fun u hu ↦ (hden_pos u hu).ne'
  have hτ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt τ (τ' u) u := fun u hu ↦ by
    have hu' := Ioo_subset_Icc_self hu
    have hdiv : ∀ {k : ℝ} {q : ℝ → ℝ} {q' : ℝ}, q u ≠ 0 → HasDerivAt q q' u →
        HasDerivAt (fun v ↦ k / q v) (-(k * q') / q u ^ 2) u := fun {k q q'} hq hd ↦ by
      convert (hd.inv hq).const_mul k using 1
      · funext v; exact div_eq_mul_inv k (q v)
      · ring
    convert ((hdiv (hr_pos u hu').ne' (hr_deriv u hu)).add
      (hdiv (hs_pos u hu').ne' (hs_deriv u hu))).inv (hden_pos u hu').ne' using 1
    dsimp [τ, τ', r', s', h₁, h₂]
    field_simp [(hden_pos u hu').ne', (hr_pos u hu').ne', (hs_pos u hu').ne']; ring
  have hτ'_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < τ' u := fun u hu ↦ by
    have := hden_pos u hu; have := hr_pos u hu; have := hs_pos u hu
    have := hh₁_pos (r u) (hr_mem u hu); have := hh₂_pos (s u) (hs_mem u hu)
    dsimp [τ', τ, r', s']; positivity
  have hτ_sub : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (a / c₁ + b / c₂)⁻¹ (a / d₁ + b / d₂)⁻¹ :=
    fun u hu ↦ ⟨inv_anti₀ (hden_pos u hu) (add_le_add
        (div_le_div_of_nonneg_left ha.le hc₁ (hr_mem u hu).1)
        (div_le_div_of_nonneg_left hb.le hc₂ (hs_mem u hu).1)),
      inv_anti₀ (add_pos (div_pos ha (hc₁.trans hcd₁)) (div_pos hb (hc₂.trans hcd₂)))
        (add_le_add (div_le_div_of_nonneg_left ha.le (hr_pos u hu) (hr_mem u hu).2)
          (div_le_div_of_nonneg_left hb.le (hs_pos u hu) (hs_mem u hu).2))⟩
  have hpw : ∀ u ∈ Icc (0 : ℝ) 1, min A B ≤ h₃ (τ u) * τ' u := fun u hu ↦
    log_weighted_ballBody_step hp ha hb hab (hr_pos u hu) (hs_pos u hu)
      (div_pos hA_pos (hh₁_pos (r u) (hr_mem u hu)))
      (div_pos hB_pos (hh₂_pos (s u) (hs_mem u hu)))
      (hf₁_pos (r u) (hr_mem u hu)) (hf₂_pos (s u) (hs_mem u hu))
      (mul_div_cancel₀ _ (hh₁_pos (r u) (hr_mem u hu)).ne').symm
      (mul_div_cancel₀ _ (hh₂_pos (s u) (hs_mem u hu)).ne').symm
      (hlog (r u) (hr_mem u hu) (s u) (hs_mem u hu))
  have hτ'_cont : ContinuousOn τ' (Icc 0 1) := (hτ_cont.pow 2).mul
    (((continuousOn_const.mul (continuousOn_const.div ((hwt_cont hc₁ hf₁_cont).comp
        hr_cont.continuousOn hr_mem) fun u hu ↦ (hh₁_pos (r u) (hr_mem u hu)).ne')).div
        (hr_cont.continuousOn.pow 2) fun u hu ↦ (sq_pos_of_pos (hr_pos u hu)).ne').add
      ((continuousOn_const.mul (continuousOn_const.div ((hwt_cont hc₂ hf₂_cont).comp
        hs_cont.continuousOn hs_mem) fun u hu ↦ (hh₂_pos (s u) (hs_mem u hu)).ne')).div
        (hs_cont.continuousOn.pow 2) fun u hu ↦ (sq_pos_of_pos (hs_pos u hu)).ne'))
  have hmono_int : min A B ≤ ∫ u in (0 : ℝ)..1, h₃ (τ u) * τ' u := by
    rw [show min A B = ∫ _ in (0 : ℝ)..1, min A B by simp]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((((hwt_cont (by positivity) hf₃_cont).comp hτ_cont hτ_sub).mul
        hτ'_cont).intervalIntegrable_of_Icc zero_le_one) hpw
  have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (g := h₃) (by simpa [uIcc_of_le zero_le_one] using hτ_cont)
    (fun u hu ↦ hτ_deriv u (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu))
    (fun u hu ↦ (hτ'_pos u (Ioo_subset_Icc_self
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu))).le)
  rw [show τ 0 = (a / c₁ + b / c₂)⁻¹ by dsimp [τ]; rw [hr0, hs0],
    show τ 1 = (a / d₁ + b / d₂)⁻¹ by dsimp [τ]; rw [hr1, hs1]] at hchg
  exact hmono_int.trans_eq hchg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Quasiconcavity of Keith Ball's ray integral**: for $p > 0$ and $g \colon E \to \mathbb{R}$
with log-concave $x \mapsto \mathrm{ofReal}(g(x))$, $\min(I_p(g, x), I_p(g, y)) \le
I_p(g, a x + b y)$ for $a, b \ge 0$, $a + b = 1$. No measurability or topology required. -/
theorem min_ballBodyIntegral_le_of_logConcave {p : ℝ} (hp : 0 < p) {g : E → ℝ}
    (hg : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (g x)) {x y : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min (ballBodyIntegral p g x) (ballBodyIntegral p g y) ≤
      ballBodyIntegral p g (a • x + b • y) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  let gpos : E → ℝ := fun v ↦ max (g v) 0
  have hgpos_nn : ∀ v, 0 ≤ gpos v := fun _ ↦ le_max_right _ _
  have hgpos_lc : TauCeti.LogConcave fun v ↦ ENNReal.ofReal (gpos v) := by
    convert hg using 1; ext v; rcases le_or_gt (g v) 0 with h | h
    · simp [gpos, max_eq_right h, ENNReal.ofReal_eq_zero.mpr h]
    · simp [gpos, max_eq_left h.le]
  rw [← ballBodyIntegral_max_zero hp.le g x, ← ballBodyIntegral_max_zero hp.le g y,
    ← ballBodyIntegral_max_zero hp.le g (a • x + b • y)]
  set z : E := a • x + b • y
  set f₁ : ℝ → ℝ := fun t ↦ gpos (t • x); set f₂ : ℝ → ℝ := fun t ↦ gpos (t • y)
  set f₃ : ℝ → ℝ := fun t ↦ gpos (t • z)
  have hray_lc : ∀ w : E, TauCeti.LogConcave fun t : ℝ ↦ ENNReal.ofReal (gpos (t • w)) :=
    fun w ↦ TauCeti.logConcave_def.mpr fun s t c d hc hd hcd ↦ by
      simpa only [smul_eq_mul, add_smul, smul_smul] using
        hgpos_lc.rpow_mul_rpow_le (x := s • w) (y := t • w) hc hd hcd
  have hf₁_lc : TauCeti.LogConcave fun t : ℝ ↦ ENNReal.ofReal (f₁ t) := hray_lc x
  have hf₂_lc : TauCeti.LogConcave fun t : ℝ ↦ ENNReal.ofReal (f₂ t) := hray_lc y
  have hf₃_lc : TauCeti.LogConcave fun t : ℝ ↦ ENNReal.ofReal (f₃ t) := hray_lc z
  have hray_log : ∀ {r s : ℝ}, 0 < r → 0 < s →
      f₁ r ^ (a * (a / r + b / s)⁻¹ / r) * f₂ s ^ (1 - a * (a / r + b / s)⁻¹ / r) ≤
        f₃ (a / r + b / s)⁻¹ := fun {r s} hr hs ↦ by
    have hden : 0 < a / r + b / s := by positivity
    set t := (a / r + b / s)⁻¹; set θ := a * t / r; have ht : 0 < t := inv_pos.mpr hden
    have h1θ : 1 - θ = b * t / s := by
      have : a * t / r + b * t / s = 1 := by
        rw [show a * t / r + b * t / s = (a / r + b / s) * t by ring, mul_inv_cancel₀ hden.ne']
      linarith
    have hθ0 : 0 ≤ θ := by positivity
    have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ]; positivity
    have hcomb : θ • (r • x) + (1 - θ) • (s • y) = t • z := by
      rw [smul_smul, smul_smul, show θ * r = t * a by dsimp [θ]; field_simp [hr.ne'],
        show (1 - θ) * s = t * b by rw [h1θ]; field_simp [hs.ne'],
        ← smul_smul, ← smul_smul, ← smul_add]
    have hle := hgpos_lc.rpow_mul_rpow_le (x := r • x) (y := s • y) hθ0 h1θ0 (add_sub_cancel _ _)
    rwa [hcomb, ENNReal.ofReal_rpow_of_nonneg (hgpos_nn _) hθ0,
      ENNReal.ofReal_rpow_of_nonneg (hgpos_nn _) h1θ0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hgpos_nn _) _),
      ENNReal.ofReal_le_ofReal_iff (hgpos_nn _)] at hle
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc₁ : c < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * f₁ t) :=
    hc.trans_le (min_le_left _ _)
  have hc₂ : c < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * f₂ t) :=
    hc.trans_le (min_le_right _ _)
  rw [lintegral_Ioi_eq_iSup_rat_Icc hp (fun _ ↦ hgpos_nn _) hf₁_lc] at hc₁
  rw [lintegral_Ioi_eq_iSup_rat_Icc hp (fun _ ↦ hgpos_nn _) hf₂_lc] at hc₂
  obtain ⟨pq₁, hn₁⟩ := lt_iSup_iff.mp hc₁; obtain ⟨pq₂, hn₂⟩ := lt_iSup_iff.mp hc₂
  set c₁ : ℝ := (pq₁.val.1 : ℝ); set d₁ : ℝ := (pq₁.val.2 : ℝ)
  set c₂ : ℝ := (pq₂.val.1 : ℝ); set d₂ : ℝ := (pq₂.val.2 : ℝ)
  have hlt₁ : c₁ < d₁ := Rat.cast_lt.mpr pq₁.property.1; have hlt₂ : c₂ < d₂ :=
      Rat.cast_lt.mpr pq₂.property.1
  have hU₁ : ∀ t ∈ Icc c₁ d₁, 0 < t ∧ 0 < f₁ t := fun t ht ↦
    ⟨(interior_subset (pq₁.property.2 ht)).2,
      lt_of_le_of_ne (hgpos_nn _) (Ne.symm (interior_subset (pq₁.property.2 ht)).1)⟩
  have hU₂ : ∀ t ∈ Icc c₂ d₂, 0 < t ∧ 0 < f₂ t := fun t ht ↦
    ⟨(interior_subset (pq₂.property.2 ht)).2,
      lt_of_le_of_ne (hgpos_nn _) (Ne.symm (interior_subset (pq₂.property.2 ht)).1)⟩
  have hc₁_pos : 0 < c₁ := (hU₁ c₁ (left_mem_Icc.mpr hlt₁.le)).1
  have hc₂_pos : 0 < c₂ := (hU₂ c₂ (left_mem_Icc.mpr hlt₂.le)).1
  have hinv_lt : ∀ {u₁ v₁ u₂ v₂ : ℝ}, 0 < u₁ → 0 < u₂ → u₁ < v₁ → u₂ < v₂ →
      (a / u₁ + b / u₂)⁻¹ < (a / v₁ + b / v₂)⁻¹ := fun hu₁ hu₂ h1 h2 ↦
    inv_strictAnti₀ (by have := hu₁.trans h1; have := hu₂.trans h2; positivity)
      (add_lt_add (div_lt_div_of_pos_left ha_pos hu₁ h1) (div_lt_div_of_pos_left hb_pos hu₂ h2))
  have hexp : ∀ {U : Set ℝ} {w : ℝ}, IsOpen U → w ∈ U →
      (∃ w' ∈ U, w' < w) ∧ (∃ w' ∈ U, w < w') := fun {U w} hUo hw ↦ by
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hUo w hw
    exact ⟨⟨w - δ / 2, hB (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        by linarith⟩,
      ⟨w + δ / 2, hB (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        by linarith⟩⟩
  obtain ⟨c₁', hc₁'_m, hc₁'_lt⟩ :=
      (hexp isOpen_interior (pq₁.property.2 (left_mem_Icc.mpr hlt₁.le))).1
  obtain ⟨d₁', hd₁'_m, hd₁'_gt⟩ :=
      (hexp isOpen_interior (pq₁.property.2 (right_mem_Icc.mpr hlt₁.le))).2
  obtain ⟨c₂', hc₂'_m, hc₂'_lt⟩ :=
      (hexp isOpen_interior (pq₂.property.2 (left_mem_Icc.mpr hlt₂.le))).1
  obtain ⟨d₂', hd₂'_m, hd₂'_gt⟩ :=
      (hexp isOpen_interior (pq₂.property.2 (right_mem_Icc.mpr hlt₂.le))).2
  have hmem₃ : ∀ {r s : ℝ}, r ∈ interior (Function.support f₁ ∩ Ioi (0 : ℝ)) →
      s ∈ interior (Function.support f₂ ∩ Ioi (0 : ℝ)) →
      (a / r + b / s)⁻¹ ∈ Function.support f₃ ∩ Ioi (0 : ℝ) := fun hr hs ↦ by
    have hf1 : 0 < f₁ _ := lt_of_le_of_ne (hgpos_nn _) (Ne.symm (interior_subset hr).1)
    have hf2 : 0 < f₂ _ := lt_of_le_of_ne (hgpos_nn _) (Ne.symm (interior_subset hs).1)
    exact ⟨(lt_of_lt_of_le (by positivity) (hray_log (interior_subset hr).2
      (interior_subset hs).2)).ne',
      inv_pos.mpr (add_pos (div_pos ha_pos (interior_subset hr).2)
        (div_pos hb_pos (interior_subset hs).2))⟩
  have hsub₃ : Icc (a / c₁ + b / c₂)⁻¹ (a / d₁ + b / d₂)⁻¹ ⊆
      interior (Function.support f₃ ∩ Ioi (0 : ℝ)) := fun _ ht ↦ mem_interior.mpr
    ⟨Ioo (a / c₁' + b / c₂')⁻¹ (a / d₁' + b / d₂')⁻¹,
      fun _ hs ↦ (convex_support_inter_Ioi (fun _ ↦ hgpos_nn _) hf₃_lc).ordConnected.out
        (hmem₃ hc₁'_m hc₂'_m) (hmem₃ hd₁'_m hd₂'_m) ⟨hs.1.le, hs.2.le⟩, isOpen_Ioo,
      ⟨(hinv_lt (interior_subset hc₁'_m).2 (interior_subset hc₂'_m).2 hc₁'_lt hc₂'_lt).trans_le
         ht.1,
       ht.2.trans_lt (hinv_lt (hc₁_pos.trans hlt₁) (hc₂_pos.trans hlt₂) hd₁'_gt hd₂'_gt)⟩⟩
  have hcont₃ := continuousOn_interior_pos_of_logConcave_real (fun _ ↦ hgpos_nn _) hf₃_lc
  have hmin := ballBody_compact_min_le hp ha_pos hb_pos hab hc₁_pos hlt₁ hc₂_pos hlt₂
    ((continuousOn_interior_pos_of_logConcave_real (fun _ ↦ hgpos_nn _) hf₁_lc).mono pq₁.property.2)
    (fun t ht ↦ (hU₁ t ht).2)
    ((continuousOn_interior_pos_of_logConcave_real (fun _ ↦ hgpos_nn _) hf₂_lc).mono pq₂.property.2)
    (fun t ht ↦ (hU₂ t ht).2) (hcont₃.mono hsub₃)
    (fun r hr s hs ↦ hray_log (hU₁ r hr).1 (hU₂ s hs).1)
  have ht_le : (a / c₁ + b / c₂)⁻¹ ≤ (a / d₁ + b / d₂)⁻¹ :=
    (hinv_lt hc₁_pos hc₂_pos hlt₁ hlt₂).le
  have ht0_pos : 0 < (a / c₁ + b / c₂)⁻¹ := by positivity
  have hint₃ : IntervalIntegrable (fun t ↦ p * t ^ (p - 1) * f₃ t) volume
      (a / c₁ + b / c₂)⁻¹ (a / d₁ + b / d₂)⁻¹ :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
      Or.inl (ht0_pos.trans_le (Set.mem_Icc.mp ht).1).ne')).mul
      (hcont₃.mono hsub₃)).intervalIntegrable_of_Icc ht_le
  calc c ≤ min (ENNReal.ofReal (∫ t in c₁..d₁, p * t ^ (p - 1) * f₁ t))
        (ENNReal.ofReal (∫ t in c₂..d₂, p * t ^ (p - 1) * f₂ t)) := le_min hn₁.le hn₂.le
    _ ≤ ENNReal.ofReal (∫ t in (a / c₁ + b / c₂)⁻¹..(a / d₁ + b / d₂)⁻¹,
          p * t ^ (p - 1) * f₃ t) := by
        rw [← ENNReal.ofReal_min]; exact ENNReal.ofReal_le_ofReal hmin
    _ = ∫⁻ t in Ioc (a / c₁ + b / c₂)⁻¹ (a / d₁ + b / d₂)⁻¹,
          ENNReal.ofReal (p * t ^ (p - 1) * f₃ t) := by
        rw [intervalIntegral.integral_of_le ht_le, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le).mp hint₃)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ mul_nonneg
            (mul_nonneg hp.le (Real.rpow_nonneg (ht0_pos.trans ht.1).le _)) (hgpos_nn _))]
    _ ≤ ballBodyIntegral p gpos z := lintegral_mono_set fun _ ht ↦ ht0_pos.trans ht.1

/-- **Keith Ball's convexity theorem**: for $p > 0$ and $g \colon E \to \mathbb{R}$ with
log-concave $x \mapsto \mathrm{ofReal}(g(x))$, $K_p(g)$ is convex. No measurability, continuity, or
finite-dimensionality assumption is required. -/
theorem convex_ballBody {p : ℝ} (hp : 0 < p) {g : E → ℝ}
    (hg : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (g x)) : Convex ℝ (ballBody p g) :=
  fun _ hx _ hy _ _ ha hb hab ↦
    (le_min hx hy).trans (min_ballBodyIntegral_le_of_logConcave hp hg ha hb hab)

end BallConvexity

/-! ### Topological regularity and body characterizations -/

/-! ### Polar moment identities -/

section PolarMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If $g \colon E \to \mathbb{R}$ is Borel measurable, then `ballBodyIntegral p g` is measurable
(by Tonelli's theorem). -/
theorem measurable_ballBodyIntegral (p : ℝ) {g : E → ℝ}
    (hg : Measurable g) : Measurable (ballBodyIntegral p g) :=
  (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_snd.pow_const (p - 1))).mul
    (hg.comp (continuous_snd.smul continuous_fst).measurable))).lintegral_prod_right'

/-- If $g \colon E \to \mathbb{R}$ is Borel measurable, then `ballBody p g` is Borel measurable. -/
theorem measurableSet_ballBody (p : ℝ) {g : E → ℝ} (hg : Measurable g) :
    MeasurableSet (ballBody p g) :=
  (measurable_ballBodyIntegral p hg) measurableSet_Ici

/-- **General homogeneous polar moment identity** on any nontrivial finite-dimensional real normed
space with additive Haar measure $\mu$. For any $p \ge 0$, measurable $g \colon E \to \mathbb{R}$
with $g(0) > 0$, and measurable positive-homogeneous $\varphi \colon E \to [0, \infty]$ of degree
$p$, $\int_{K_{d+p}(g)}^- \varphi\,d\mu = \mathrm{ofReal}(g(0))^{-1} \int_E^- \varphi \cdot
\mathrm{ofReal}(g)\,d\mu$. -/
theorem lintegral_ballBody_of_homogeneous [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ} (hp : 0 ≤ p) {g : E → ℝ}
    (hg : Measurable g) (hg0 : 0 < g 0) {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ x : E, φ (t • x) = ENNReal.ofReal (t ^ p) * φ x) :
    ∫⁻ x in ballBody ((Module.finrank ℝ E : ℝ) + p) g, φ x ∂μ =
      (ENNReal.ofReal (g 0))⁻¹ * ∫⁻ x, φ x * ENNReal.ofReal (g x) ∂μ := by
  set d := Module.finrank ℝ E; have hd : 1 ≤ d := Module.finrank_pos
  set q : ℝ := (d : ℝ) + p; have hq : 0 < q := by positivity
  have hK_meas : MeasurableSet (ballBody q g) := measurableSet_ballBody q hg
  rw [← lintegral_indicator hK_meas,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hφ.indicator hK_meas),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun x ↦ φ x * ENNReal.ofReal (g x))
      (hφ.mul hg.ennreal_ofReal),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hg0).ne')]
  refine lintegral_congr fun u ↦ ?_
  have hrpow_id : ∀ r : ℝ, 0 < r → r ^ (d - 1) * r ^ p = r ^ (q - 1) := fun r hr ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1
    simp only [q, Nat.cast_sub hd, Nat.cast_one]; ring
  set Su : Set ℝ := {r : ℝ | 0 < r ∧ r • (u : E) ∈ ballBody q g}
  have hSu_meas : MeasurableSet Su :=
    measurableSet_Ioi.inter ((continuous_id.smul continuous_const).measurable hK_meas)
  have hLHS : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) * (ballBody q g).indicator φ (r • (u : E)) =
      φ u * ∫⁻ r in Su, ENNReal.ofReal (r ^ (q - 1)) := by
    have hmeas_ind : Measurable (Su.indicator fun r : ℝ ↦ ENNReal.ofReal (r ^ (q - 1))) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator hSu_meas
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hSu_meas,
      ← lintegral_const_mul _ hmeas_ind]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · by_cases hm : r • (u : E) ∈ ballBody q g
      · simp only [indicator_of_mem (mem_Ioi.mpr hr), indicator_of_mem hm,
          indicator_of_mem (show r ∈ Su from ⟨hr, hm⟩)]
        rw [hφ_hom r hr u, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
          hrpow_id r hr, mul_comm]
      · simp [indicator_of_notMem hm, indicator_of_notMem (show r ∉ Su from fun h ↦ hm h.2)]
    · simp [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Su from fun h ↦ hr h.1)]
  have hRHS : (ENNReal.ofReal (g 0))⁻¹ * ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) * (φ (r • (u : E)) * ENNReal.ofReal (g (r • (u : E)))) =
      φ u * ((ENNReal.ofReal (q * g 0))⁻¹ * ballBodyIntegral q g u) := by
    have h1 : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) * (φ (r • (u : E)) * ENNReal.ofReal (g (r • (u : E)))) =
        φ u * ((ENNReal.ofReal q)⁻¹ * ENNReal.ofReal (q * r ^ (q - 1) * g (r • (u : E)))) := by
      intro r hr; have hrp : 0 < r := mem_Ioi.mp hr
      have hqi := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      rw [hφ_hom r hrp u, ENNReal.ofReal_mul (mul_nonneg hq.le (Real.rpow_nonneg hrp.le _)),
        ENNReal.ofReal_mul hq.le]
      calc ENNReal.ofReal (r ^ (d - 1)) *
            (ENNReal.ofReal (r ^ p) * φ u * ENNReal.ofReal (g (r • (u : E))))
          = φ u * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (r ^ p) *
              ENNReal.ofReal (g (r • (u : E)))) := by ring
        _ = φ u * ((ENNReal.ofReal q)⁻¹ * ENNReal.ofReal q *
              (ENNReal.ofReal (r ^ (q - 1)) * ENNReal.ofReal (g (r • (u : E))))) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hrp.le _), hrpow_id r hrp, hqi, one_mul]
        _ = _ := by ring
    have hmeas_g : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (q * r ^ (q - 1) * g (r • (u : E)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_id.pow_const _)).mul
        (hg.comp (continuous_id.smul continuous_const).measurable))
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_const_mul _ (hmeas_g.const_mul _),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hq).ne'),
      ← ballBodyIntegral_def,
      show (ENNReal.ofReal (g 0))⁻¹ * (φ u * ((ENNReal.ofReal q)⁻¹ * ballBodyIntegral q g u)) =
        φ u * (((ENNReal.ofReal (g 0))⁻¹ * (ENNReal.ofReal q)⁻¹) * ballBodyIntegral q g u) by ring,
      ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hg0).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal (g 0)) (ENNReal.ofReal q), ← ENNReal.ofReal_mul hq.le]
  rw [hLHS, hRHS]; congr 1
  by_cases htop : ballBodyIntegral q g u = ⊤
  · have hset : Su = Ioi (0 : ℝ) := by
      ext r; simp only [Su, mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro hr; rw [smul_mem_ballBody_iff hr, htop]; exact le_top
    rw [hset, htop, lintegral_Ioi_rpow_sub_one hq,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  · have hset : Su = Ioc (0 : ℝ) (((ballBodyIntegral q g u).toReal / g 0) ^ (1 / q)) := by
      ext r; simp only [Su, mem_ofPred_eq]; rw [Set.mem_Ioc]
      refine and_congr_right fun hr ↦ ?_
      have h := Set.ext_iff.mp (radialSet_ballBody_eq_Icc hq hg0 (lt_top_iff_ne_top.mpr htop)) r
      rw [Set.mem_Icc] at h; simpa only [mem_ofPred_eq, hr.le, true_and] using h
    rw [hset, lintegral_Ioc_rpow_sub_one hq
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hg0.le) _),
      one_div, Real.rpow_inv_rpow (div_nonneg ENNReal.toReal_nonneg hg0.le) hq.ne',
      div_div, mul_comm (g 0) q, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hq hg0).le),
      ENNReal.ofReal_inv_of_pos (mul_pos hq hg0), ENNReal.ofReal_toReal htop]

end PolarMoments

/-! ### Positive and negative witnesses -/

end Convex
