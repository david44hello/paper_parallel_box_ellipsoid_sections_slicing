-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackFinite

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- The exact mass on [b,L) of the original profile. -/
def p (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (b : ℝ) :=
  (Slack.box L V f).mass b

/-- The initial slack apart from the chosen coordinate. -/
def Δ (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (j : Fin d) :=
  xi (Stability.base L V f) V f - delta (Stability.base L V f) (f j)

/-- The mass of the candidate slice before normalization. -/
def s (b : ℝ) (g : ℝ → ℝ) := prim g b

theorem prim_congr {g u : ℝ → ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ Ioo 0 b, g x = u x) :
    prim g b = prim u b := by
  simp only [prim, intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono h)

theorem width (P : HalfProfile L V f) (j : Fin d) :
    Width L (density V f) (completed L f j) (other L V f j) := by
  have W := P.profile.width j
  have he : EqOn (other L V (completed L f) j) (other L V f j) (Icc 0 L) := by
    intro x hx
    by_cases h : x < L
    · simp [other, completed, complete_eq h, h]
    simp [other, h]
  refine ⟨P.len, W.conc, W.cont, W.anti, W.init, W.pos, ?_, ?_, ?_, ?_, P.mass⟩
  · intro x hx y hy hxy
    rw [← he hx, ← he hy]
    exact W.otherAnti hx hy hxy
  · rw [← he ⟨le_rfl, P.len.le⟩, W.otherInit]
  · intro x hx
    rw [← he (Ioo_subset_Icc_self hx)]
    exact W.otherPos x hx
  intro x hx
  rw [← he (Ioo_subset_Icc_self hx), ← W.factor x hx, HalfProfile.density_eq hx]

theorem p_eq (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Icc 0 L) :
    p L V f b = 1 - prim (density V f) b := by
  have he := (Flow.integral (width P j).int).inc hb.1 hb.2 le_rfl
  rw [P.mass, intervalIntegral.integral_of_le hb.2, integral_Ioc_eq_integral_Ioo] at he
  change (∫ x in Ico b L, density V f x) = _
  rw [integral_Ico_eq_integral_Ioo, he]

theorem density_le (P : HalfProfile L V f) {x : ℝ} (hx : x ∈ Ico 0 L) :
    density V f x ≤ 1 := by
  simpa [density, P.zero, P.init] using Slack.Box.density_anti P ⟨le_rfl,P.len⟩ hx hx.1

theorem one_le_length (P : HalfProfile L V f) (j : Fin d) : 1 ≤ L := by
  have hh := (Flow.integral (width P j).int).le (Flow.ident L) le_rfl P.len.le le_rfl
    (fun _ hx => density_le P (Ioo_subset_Ico_self hx))
  simpa only [P.mass, prim_zero, sub_zero] using hh

theorem delta_bounds (P : HalfProfile L V f) (j : Fin d) :
    delta (Stability.base L V f) (f j) ∈ Icc (0:ℝ) 1 := by
  rw [← P.delta_eq]
  exact (width P j).delta_bounds

theorem other_loss (P : HalfProfile L V f) (j : Fin d) :
    prim (fun x => (1 - other L V f j x) * density V f x) L ≤ Δ L V f j := by
  have ht := P.profile.other_mean j
  rw [HalfProfile.base_eq] at ht
  simp only [P.delta_eq] at ht
  have he : (∫ x, 1 - other L V (completed L f) j x ∂Stability.base L V f) =
      ∫ x, 1 - other L V f j x ∂Stability.base L V f := by
    apply integral_congr_ae
    filter_upwards [P.supp j] with x hx
    simp [other, completed, complete_eq hx.2, hx.2]
  rw [he] at ht
  unfold Δ xi
  rw [← Finset.add_sum_erase Finset.univ (fun i => delta (Stability.base L V f) (f i))
    (Finset.mem_univ j)]
  unfold Stability.base at ht ⊢
  rw [(width P j).expectation (fun x => 1 - other L V f j x)] at ht
  linarith only [ht]

theorem Δ_nonneg (P : HalfProfile L V f) (j : Fin d) : 0 ≤ Δ L V f j := by
  apply le_trans _ (other_loss P j)
  have W := width P j
  simpa only [prim_zero] using (Flow.integral W.other_int).mono le_rfl P.len.le le_rfl
    (fun x hx => mul_nonneg (W.other_bound x hx).1 (W.density_pos x hx).le)

/-- Primitive of a bounded observable against an integrable weight.
All a.e. comparisons below ignore endpoint values. -/
theorem weighted_flow {g : ℝ → ℝ} {M : ℝ} {w : ℝ → ℝ} (hL : 0 < L) (hi : IntervalIntegrable w volume 0 L)
    (hc : ContinuousOn g (Ioo 0 L)) (hg : ∀ x ∈ Ioo 0 L, g x ∈ Icc 0 M) :
    Flow L (prim (fun x => g x * w x)) (fun x => g x * w x) := by
  apply Flow.integral
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le] at hi ⊢
  apply Integrable.bdd_mul (c := M) hi (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hg x hx).1]
  exact (hg x hx).2

theorem density_cont (P : HalfProfile L V f) : ContinuousOn (density V f) (Ioo 0 L) := by
  have hv := P.convex.continuousOn_interior
  rw [interior_Ico] at hv
  have hf (i : Fin d) := (P.conc i).continuousOn_interior
  simp only [interior_Ico] at hf
  exact hv.neg.rexp.mul (continuousOn_finsetProd _ fun i _ => hf i)

theorem density_deficit (P : HalfProfile L V f) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    1 - density V f x ≤ V x + ∑ i, deficit (f i) x := by
  have hf (i : Fin d) : f i x ≤ 1 := by
    simpa [P.init] using P.anti i ⟨le_rfl,P.len⟩ (Ioo_subset_Ico_self hx) hx.1.le
  have hprod (S : Finset (Fin d)) : exp (-V x) * ∏ i ∈ S, f i x ≤ 1 :=
    (mul_le_of_le_one_right (exp_pos _).le
      (Finset.prod_le_one₀ (fun i _ => (P.pos i x (Ioo_subset_Ico_self hx)).le)
        (fun i _ => hf i))).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (P.profile.nonneg (Ioo_subset_Ico_self hx))))
  suffices ∀ S : Finset (Fin d), 1 - exp (-V x) * ∏ i ∈ S, f i x ≤
      V x + ∑ i ∈ S, deficit (f i) x from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,mul_one]; linarith [add_one_le_exp (-V x)]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, deficit]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hprod S)) (sub_nonneg.mpr (hf i))]

theorem mean_density_deficit (P : HalfProfile L V f) (j : Fin d) :
    (∫ x, 1 - density V f x ∂Stability.base L V f) ≤
      (∫ x, V x ∂Stability.base L V f) + ∑ i, ∫ x, deficit (f i) x ∂Stability.base L V f ∧
    (∫ x, V x ∂Stability.base L V f) + (∑ i, ∫ x, deficit (f i) x ∂Stability.base L V f) ≤
      xi (Stability.base L V f) V f := by
  have W := width P j
  have hw := W.prob
  have hprob : IsProbabilityMeasure (Stability.base L V f) := W.prob
  have iv := P.profile.int_V
  have hv := P.profile.V_nonneg j
  rw [HalfProfile.base_eq] at iv hv
  have iden : Integrable (density V f) (Stability.base L V f) :=
    (W.mem (C := 1) (density_cont P) fun x hx => by
      rw [abs_of_pos (W.density_pos x hx)]
      exact density_le P (Ioo_subset_Ico_self hx)).integrable (by norm_num)
  have hi (i : Fin d) := (P.mem_deficit i).integrable (by norm_num)
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  constructor
  · rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_add iv hs]
    exact integral_mono_ae ((integrable_const _).sub iden) (iv.add hs)
      ((P.supp j).mono fun _ hx => density_deficit P hx)
  apply add_le_add (by linarith only [hv]) (Finset.sum_le_sum _)
  intro i _
  have he : (∫ x, deficit (f i) x ∂Stability.base L V f) =
      ∫ x, deficit (completed L f i) x ∂Stability.base L V f := by
    apply integral_congr_ae
    filter_upwards [P.supp i] with x hx
    rw [deficit,deficit,HalfProfile.completed_eq i (Ioo_subset_Ico_self hx)]
  rw [he,← P.delta_eq i]
  exact (width P i).mean_deficit.1

/-- Compare the mass beyond one with the loss of the density on either side of one. -/
theorem tail_one_le_loss (P : HalfProfile L V f) (j : Fin d) :
    p L V f 1 ≤ 2 * (∫ x, 1 - density V f x ∂Stability.base L V f) := by
  have W := width P j
  have hL := one_le_length P j
  have hp := Flow.integral W.int
  have hc := (weighted_flow (g := fun x => 1 - density V f x) (M := 1) P.len W.int
    (continuousOn_const.sub (density_cont P)) fun x hx =>
      ⟨sub_nonneg.mpr (density_le P (Ioo_subset_Ico_self hx)),
       sub_le_self _ (W.density_pos x hx).le⟩).scale 2
  have hm := fun (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hcL : c ≤ L) =>
    hc.mono ha hac hcL (fun x hx =>
      mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr
        (density_le P ⟨ha.trans hx.1.le, hx.2.trans_le hcL⟩))
        (W.density_pos x ⟨ha.trans_lt hx.1, hx.2.trans_le hcL⟩).le))
  unfold Stability.base
  rw [W.expectation]
  rw [p_eq P j ⟨zero_le_one, hL⟩]
  by_cases h : ∀ x ∈ Ioo (0:ℝ) 1, 1 / 2 ≤ density V f x
  · have h1 := ((Flow.ident L).sub hp).le hc le_rfl zero_le_one hL (fun x hx => by
      have hs : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans_le hL⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h x hx))
        (sub_nonneg.mpr (density_le P (Ioo_subset_Ico_self hs)))])
    simp only [prim_zero] at h1
    linarith only [h1, hm 1 L zero_le_one hL le_rfl]
  push Not at h
  obtain ⟨y,hy,hy'⟩ := h
  have h1 := hp.le hc zero_le_one hL le_rfl (fun x hx => by
    have hs : x ∈ Ioo 0 L := ⟨zero_lt_one.trans hx.1, hx.2⟩
    have ha := Slack.Box.density_anti P ⟨hy.1.le,hy.2.trans_le hL⟩
      (Ioo_subset_Ico_self hs) (hy.2.trans hx.1).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.trans hy'.le)) (W.density_pos x hs).le])
  rw [P.mass] at h1
  have h0 := hm 0 1 le_rfl zero_le_one hL
  simp only [prim_zero] at h0
  linarith only [h1, h0]

theorem tail_one_le_xi (P : HalfProfile L V f) (j : Fin d) :
    p L V f 1 ≤ 2 * xi (Stability.base L V f) V f := by
  obtain ⟨ha,hb⟩ := mean_density_deficit P j
  exact (tail_one_le_loss P j).trans (mul_le_mul_of_nonneg_left (ha.trans hb) (by norm_num))

/-- The small branch of the slicing argument, including the dimension-free constant. -/
theorem small (P : HalfProfile L V f) (j : Fin d)
    (hmax : ∀ i, delta (Stability.base L V f) (f i) ≤ delta (Stability.base L V f) (f j))
    (hj : delta (Stability.base L V f) (f j) < 3 / 4) :
    p L V f 1 ≤ 2 * Slack.constant * centeredGap (Stability.base L V f) V f := by
  have hs := Slack.stabinitial P j hmax
  rw [initial, ite_eq_left hj] at hs
  linarith only [tail_one_le_xi P j, hs]

end Fibers.TVScalar
