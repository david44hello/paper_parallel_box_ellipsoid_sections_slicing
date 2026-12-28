-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityQuantile
public import Fibers.StabilityEnergy

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-- Normalized one-dimensional data. At the right endpoint f uses its continuous
extension. The density can use any endpoint value since it is only used a.e. -/
structure Width (L : ℝ) (h f H : ℝ → ℝ) : Prop where
  len : 0 < L
  conc : ConcaveOn ℝ (Icc 0 L) f
  cont : ContinuousOn f (Icc 0 L)
  anti : AntitoneOn f (Icc 0 L)
  init : f 0 = 1
  pos : ∀ x ∈ Ioo 0 L, 0 < f x
  otherAnti : AntitoneOn H (Icc 0 L)
  otherInit : H 0 = 1
  otherPos : ∀ x ∈ Ioo 0 L, 0 < H x
  factor : ∀ x ∈ Ioo 0 L, h x = f x * H x
  mass : prim h L = 1

variable {L : ℝ} {h f H : ℝ → ℝ}

/-- The standard tail bound from submultiplicativity and unit mass. -/
theorem tail_le_density (hi : IntervalIntegrable h volume 0 L)
    (hn : ∀ x ∈ Ioo 0 L, 0 < h x) (hm : prim h L = 1)
    (hsub : ∀ x t : ℝ, 0 < x → 0 < t → x + t < L → h (x + t) ≤ h x * h t)
    (x : ℝ) (hx : x ∈ Ioo 0 L) : 1 - prim h x ≤ h x := by
  have hy := Flow.integral hi
  have hs : L - x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2.le, sub_le_self _ hx.1.le⟩
  have h' : IntervalIntegrable h volume 0 (L - x) := hi.mono_set (uIcc_subset_uIcc (by simp) (Icc_subset_uIcc hs))
  have ht : IntervalIntegrable (fun t => h (x + t)) volume 0 (L - x) := by
    have hxt : IntervalIntegrable h volume x L :=
      hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hx)) (by simp))
    simpa only [sub_self] using hxt.comp_add_left x
  have ha := hy.mono hs.1 hs.2 le_rfl (fun t ht =>
    (hn t ⟨hs.1.trans_lt ht.1, ht.2⟩).le)
  rw [hm] at ha
  have hcomp := intervalIntegral.integral_mono_on_of_le_Ioo hs.1 ht (h'.const_mul (h x))
    (fun t ht => hsub x t hx.1 ht.1 (by linarith [ht.2]))
  rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
    intervalIntegral.integral_const_mul] at hcomp
  rw [← hm, hy.inc hx.1.le hx.2.le le_rfl]
  exact hcomp.trans (mul_le_of_le_one_right (hn x hx).le ha)

namespace Width

variable (W : Width L h f H)
include W

theorem density_pos (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 < h x := by
  rw [W.factor x hx]
  exact mul_pos (W.pos x hx) (W.otherPos x hx)

theorem intH : IntervalIntegrable H volume 0 L := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le W.len.le]
  exact W.otherAnti

theorem int : IntervalIntegrable h volume 0 L := by
  have hi := W.intH.continuousOn_mul (show ContinuousOn f (uIcc 0 L) by
    rw [uIcc_of_le W.len.le]; exact W.cont)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le W.len.le] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (W.factor x hx).symm

theorem derivative :
    ∃ d : ℝ → ℝ, Flow L f (fun x => -d x) ∧ MonotoneOn d (Ioo 0 L) ∧
      ∀ x ∈ Ioo 0 L, 0 ≤ d x := by
  have hc : ConvexOn ℝ (Icc 0 L) (-f) := neg_convexOn_iff.mpr W.conc
  have hm : MonotoneOn (-f) (Icc 0 L) :=
    fun _ hx _ hy hxy => neg_le_neg (W.anti hx hy hxy)
  have hac := convex_ac W.len hc hm W.cont.neg
  refine ⟨fun x => derivWithin (-f) (Ioi x) x, ⟨by simpa using hac.neg, ?_⟩,
    by simpa only [interior_Icc] using hc.monotoneOn_rightDeriv, ?_⟩
  · filter_upwards [hac.ae_differentiableAt] with x hx hi
    have hd := (hx (Icc_subset_uIcc (Ioo_subset_Icc_self hi))).hasDerivAt
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)]
    simpa only [neg_neg] using hd.neg
  intro x hx
  have hx' : x ∈ interior (Icc 0 L) := by rwa [interior_Icc]
  apply le_trans _ ((hc.slope_le_leftDeriv_of_mem_interior ⟨le_rfl, W.len.le⟩ hx' hx.1).trans
    (hc.leftDeriv_le_rightDeriv_of_mem_interior hx'))
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm ⟨le_rfl, W.len.le⟩ (Ioo_subset_Icc_self hx) hx.1.le))
    (sub_nonneg.mpr hx.1.le)

/-- The quantile excess, evaluated at the original coordinate. -/
def excess (h f : ℝ → ℝ) (x : ℝ) := f x ^ 2 - (1 - prim h x)

theorem quantile {d : ℝ → ℝ} (hd : Flow L f (fun x => -d x))
    (hmono : MonotoneOn d (Ioo 0 L)) (hn : ∀ x ∈ Ioo 0 L, 0 ≤ d x) :
    Quantile L (prim h) h (excess h f) (fun x => 2 * f x * -d x - (0 - h x))
      (fun x => 1 - 2 * (d x / H x)) := by
  have hy := Flow.integral W.int
  refine ⟨W.len, hy, W.density_pos, prim_zero _, W.mass,
    hd.sq.sub ((Flow.const L 1).sub hy), by simp [excess, W.init],
    by simpa [excess, W.mass] using sq_nonneg (f L), ?_, ?_⟩
  · intro x hx
    have hp := W.otherPos x hx
    rw [W.factor x hx]
    field_simp
    ring
  intro x hx y hy hxy
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div₀ (hn y hy) (hmono hx hy hxy) (W.otherPos y hy)
      (W.otherAnti (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)) (by norm_num)) _

theorem mean :
    prim (fun x => excess h f x * h x) L = prim (fun x => f x ^ 2 * h x) L - 1 / 2 := by
  have hp := (Flow.const L 1).sub (Flow.integral W.int)
  have hi := W.int.continuousOn_mul hp.ac.continuousOn
  have hs := Flow.integral hi
  have hsum := (hp.sq.add (hs.scale 2)).inc le_rfl W.len.le le_rfl
  simp only [W.mass, prim_zero] at hsum
  have hz : (fun x => 2 * (1 - prim h x) * (0 - h x) + 2 * ((1 - prim h x) * h x)) =
      (fun _ => (0 : ℝ)) := by funext; ring
  rw [hz, intervalIntegral.integral_zero] at hsum
  have hf := W.int.continuousOn_mul (show ContinuousOn (fun x => f x ^ 2) (uIcc 0 L) by
    rw [uIcc_of_le W.len.le]; exact W.cont.pow 2)
  unfold excess
  simp_rw [sub_mul (_ ^ 2)]
  unfold prim at *
  rw [intervalIntegral.integral_sub hf hi]
  linarith only [hsum]

theorem other_bound (x : ℝ) (hx : x ∈ Ioo 0 L) : 1 - H x ∈ Icc (0 : ℝ) 1 := by
  have ha := W.otherAnti ⟨le_rfl, W.len.le⟩ (Ioo_subset_Icc_self hx) hx.1.le
  rw [W.otherInit] at ha
  exact ⟨sub_nonneg.mpr ha, sub_le_self _ (W.otherPos x hx).le⟩

theorem other_int : IntervalIntegrable (fun x => (1 - H x) * h x) volume 0 L := by
  have hj : IntervalIntegrable (fun x => 1 - H x) volume 0 L :=
    intervalIntegrable_const.sub W.intH
  have hi := W.int
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le W.len.le] at hi hj ⊢
  apply Integrable.bdd_mul (c := 1) hi (Integrable.aestronglyMeasurable hj)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (W.other_bound x hx).1]
  exact (W.other_bound x hx).2

/-- The two pieces of twice the residual. The bounds are the squares of
2ε and 2√Δ. No time reparametrization or differentiability at corners is needed. -/
theorem parts {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hm : prim (fun x => f x ^ 2 * h x) L = 1 / (1 + δ))
    (hsub : ∀ x t : ℝ, 0 < x → 0 < t → x + t < L → h (x + t) ≤ h x * h t) :
    prim (fun x => (2 * (f x - 1) + prim H x) ^ 2 * h x) L ≤ (2 * (1 - δ)) ^ 2 ∧
    prim (fun x => (x - prim H x) ^ 2 * h x) L ≤ 4 * prim (fun x => (1 - H x) * h x) L := by
  obtain ⟨d, hd, hmono, hn⟩ := W.derivative
  have Q := W.quantile hd hmono hn
  have hy := Flow.integral W.int
  have hp : Flow L (fun x => 1 - prim h x) (fun x => -h x) := by
    simpa only [zero_sub] using (Flow.const L 1).sub hy
  have hpn : ∀ x ∈ Ioo 0 L, 0 ≤ 1 - prim h x := by
    intro x hx
    have hxy := Q.strict (Ioo_subset_Icc_self hx) ⟨W.len.le, le_rfl⟩ hx.2
    rw [W.mass] at hxy
    exact sub_nonneg.mpr hxy.le
  have hpL : 1 - prim h L = 0 := by rw [W.mass, sub_self]
  have hH := Flow.integral W.intH
  constructor
  · let du := fun x => 2 * f x * -d x - (0 - h x)
    have hv : Flow L (prim (fun x => |du x|)) (fun x => |du x|) :=
      Flow.integral (Q.curve.int W.len.le).abs
    have hpf : ∀ x ∈ Ioo 0 L, 1 - prim h x ≤ f x ^ 2 := fun x hx =>
      sub_nonneg.mp (Q.nonneg (Ioo_subset_Icc_self hx))
    have ha := ((hd.sub (Flow.const L 1)).scale 2).add hH
    refine (weighted_energy W.len.le W.int hp hpL hpn hpf W.anti
      (fun x hx => (W.pos x hx).le) ha (by simp [W.init]) hv (prim_zero _) ?_).trans ?_
    · intro x hx
      unfold du
      have he : 2 * f x * -d x - (0 - h x) = f x * (2 * (-d x - 0) + H x) := by
        rw [W.factor x hx]
        ring
      rw [he, abs_mul, abs_of_pos (W.pos x hx)]
    have hv0 := hv.mono le_rfl W.len.le le_rfl (fun _ _ => abs_nonneg _)
    rw [prim_zero] at hv0
    apply pow_le_pow_left₀ hv0 _ 2
    apply Q.variation.trans
    rw [W.mean, hm]
    have hpos : 0 < 1 + δ := by linarith [hδ.1]
    field_simp
    nlinarith [hδ.1, hδ.2]
  exact hazard_energy W.len.le W.int hp hpL hpn
    (tail_le_density W.int W.density_pos W.mass hsub)
    ((Flow.ident L).sub hH) (by simp) W.other_bound W.other_int

/-- Dominant width estimate in squared form, with an absolute constant. -/
theorem dominant {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hm : prim (fun x => f x ^ 2 * h x) L = 1 / (1 + δ))
    (hsub : ∀ x t : ℝ, 0 < x → 0 < t → x + t < L → h (x + t) ≤ h x * h t) :
    prim (fun x => (1 - f x - (1 / 2) * x) ^ 2 * h x) L ≤
      2 * (1 - δ) ^ 2 + 2 * prim (fun x => (1 - H x) * h x) L := by
  obtain ⟨ha, hb⟩ := W.parts hδ hm hsub
  have hf : ContinuousOn f (uIcc 0 L) := by rw [uIcc_of_le W.len.le]; exact W.cont
  have hh := (Flow.integral W.intH).ac.continuousOn
  have ia := W.int.continuousOn_mul (((hf.sub continuousOn_const).const_mul 2 |>.add hh).pow 2)
    (g := fun x => (2 * (f x - 1) + prim H x) ^ 2)
  have ib : IntervalIntegrable (fun x => (x - prim H x) ^ 2 * h x) volume 0 L :=
    W.int.continuousOn_mul (((show ContinuousOn (fun x : ℝ => x) (uIcc 0 L) from continuousOn_id).sub hh).pow 2)
  have ir : IntervalIntegrable (fun x => (1 - f x - (1 / 2) * x) ^ 2 * h x) volume 0 L :=
    W.int.continuousOn_mul (((continuousOn_const.sub hf).sub
      (continuousOn_const.mul (show ContinuousOn (fun x : ℝ => x) (uIcc 0 L) from continuousOn_id))).pow 2)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo W.len.le (ir.const_mul 2)
    (ia.add ib) (fun x hx => by
      have hn := mul_nonneg (sq_nonneg (2 * (f x - 1) + prim H x - (x - prim H x)))
        (W.density_pos x hx).le
      linarith only [hn])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ia ib] at he
  unfold prim at *
  linarith only [ha, hb, he]

end Width

end Fibers.Stability
