-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! Calculus on a compact interval. All derivative comparisons ignore both endpoints. -/

variable {L : ℝ} {f g df dg : ℝ → ℝ}

/-- A primitive together with a chosen representative of its a.e. derivative. -/
structure Flow (L : ℝ) (f df : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 L
  diff : ∀ᵐ x : ℝ, x ∈ Ioo 0 L → HasDerivAt f (df x) x

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

@[simp] theorem prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]

namespace Flow

theorem integral (hf : IntervalIntegrable f volume 0 L) : Flow L (prim f) f := by
  refine ⟨hf.absolutelyContinuousOnInterval_intervalIntegral (by simp), ?_⟩
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx h
  exact hx (Icc_subset_uIcc ⟨h.1.le, h.2.le⟩) 0 (by simp)

theorem const (L c : ℝ) : Flow L (fun _ => c) (fun _ => 0) :=
  ⟨contDiffOn_const.absolutelyContinuousOnInterval, Eventually.of_forall fun _ _ => hasDerivAt_const _ _⟩

theorem ident (L : ℝ) : Flow L (fun x => x) (fun _ => 1) :=
  ⟨contDiffOn_id.absolutelyContinuousOnInterval, Eventually.of_forall fun x _ => hasDerivAt_id' x⟩

theorem add (hf : Flow L f df) (hg : Flow L g dg) :
    Flow L (fun x => f x + g x) (fun x => df x + dg x) := by
  refine ⟨hf.ac.add hg.ac, ?_⟩
  filter_upwards [hf.diff, hg.diff] with x hx hy h
  exact (hx h).add (hy h)

theorem sub (hf : Flow L f df) (hg : Flow L g dg) :
    Flow L (fun x => f x - g x) (fun x => df x - dg x) := by
  refine ⟨hf.ac.sub hg.ac, ?_⟩
  filter_upwards [hf.diff, hg.diff] with x hx hy h
  exact (hx h).sub (hy h)

theorem mul (hf : Flow L f df) (hg : Flow L g dg) :
    Flow L (fun x => f x * g x) (fun x => df x * g x + f x * dg x) := by
  refine ⟨hf.ac.mul hg.ac, ?_⟩
  filter_upwards [hf.diff, hg.diff] with x hx hy h
  exact (hx h).mul (hy h)

theorem scale (hf : Flow L f df) (c : ℝ) :
    Flow L (fun x => c * f x) (fun x => c * df x) := by
  refine ⟨hf.ac.const_mul c, ?_⟩
  filter_upwards [hf.diff] with x hx h
  exact (hx h).const_mul c

theorem sq (hf : Flow L f df) :
    Flow L (fun x => f x ^ 2) (fun x => 2 * f x * df x) := by
  simpa only [pow_two, two_mul, add_mul, mul_comm (df _)] using hf.mul hf

theorem cont (hf : Flow L f df) (hL : 0 ≤ L) : ContinuousOn f (Icc 0 L) := by
  simpa [uIcc_of_le hL] using hf.ac.continuousOn

theorem int (hf : Flow L f df) (hL : 0 ≤ L) : IntervalIntegrable df volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
  have hh := hf.ac.intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL] at hh
  apply hh.congr
  filter_upwards [ae_restrict_of_ae hf.diff, ae_restrict_mem measurableSet_Ioo] with x hx hm
  exact (hx hm).deriv

theorem inc (hf : Flow L f df) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    f b - f a = ∫ x in a..b, df x := by
  have hs := uIcc_subset_uIcc (Icc_subset_uIcc (show a ∈ Icc 0 L from ⟨ha, hab.trans hb⟩))
    (Icc_subset_uIcc (show b ∈ Icc 0 L from ⟨ha.trans hab, hb⟩))
  rw [← (hf.ac.mono hs).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  filter_upwards [hf.diff, show Ioo a b =ᵐ[volume] Ioc a b from Ioo_ae_eq_Ioc] with x hx hn hm
  have ht : x ∈ Ioo a b := hn.mpr hm
  exact (hx ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).deriv

theorem le (hf : Flow L f df) (hg : Flow L g dg) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (h : ∀ x ∈ Ioo a b, df x ≤ dg x) :
    f b - f a ≤ g b - g a := by
  have hL := ha.trans (hab.trans hb)
  have hs := uIcc_subset_uIcc (Icc_subset_uIcc (show a ∈ Icc 0 L from ⟨ha, hab.trans hb⟩))
    (Icc_subset_uIcc (show b ∈ Icc 0 L from ⟨ha.trans hab, hb⟩))
  rw [hf.inc ha hab hb, hg.inc ha hab hb]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab ((hf.int hL).mono_set hs)
    ((hg.int hL).mono_set hs) h

theorem mono (hf : Flow L f df) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (h : ∀ x ∈ Ioo a b, 0 ≤ df x) : f a ≤ f b := by
  simpa using (const L 0).le hf ha hab hb h

end Flow

/-- Convexity gives local Lipschitz bounds up to the left endpoint. Monotonicity
gives an integrable derivative and continuity supplies the right endpoint. -/
theorem convex_ac (hL : 0 < L) (hf : ConvexOn ℝ (Icc 0 L) f)
    (hm : MonotoneOn f (Icc 0 L)) (hc : ContinuousOn f (Icc 0 L)) :
    AbsolutelyContinuousOnInterval f 0 L := by
  have hj : IntervalIntegrable (deriv f) volume 0 L :=
    MonotoneOn.intervalIntegrable_deriv (by rwa [uIcc_of_le hL.le])
  have hp := (Flow.integral hj).add (Flow.const L (f 0))
  apply hp.ac.congr
  rw [uIcc_of_le hL.le]
  refine EqOn.of_subset_closure ?_ (hp.cont hL.le) hc Ico_subset_Icc_self
    (by rw [closure_Ico hL.ne])
  intro b hb
  have hbi : b ∈ Icc 0 L := ⟨hb.1, hb.2.le⟩
  let K := (f L - f b) / (L - b)
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr (hm hbi ⟨hL.le, le_rfl⟩ hb.2.le))
    (sub_nonneg.mpr hb.2.le)
  have bound : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, x ≤ y → dist (f x) (f y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with he | hl
    · simp [he]
    have hx' : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hb.2.le⟩
    have hy' : y ∈ Icc 0 L := ⟨hy.1, hy.2.trans hb.2.le⟩
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hm hx' hy' hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply (div_le_iff₀ (sub_pos.mpr hl)).mp
    rcases hy.2.eq_or_lt with rfl | hlt
    · exact hf.slope_mono_adjacent hx' ⟨hL.le, le_rfl⟩ hl hb.2
    exact (hf.slope_mono_adjacent hx' hbi hl hlt).trans
      (hf.slope_mono_adjacent hy' ⟨hL.le, le_rfl⟩ hlt hb.2)
  have hlip : LipschitzOnWith K.toNNReal f (uIcc 0 b) := by
    rw [uIcc_of_le hb.1, lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hK]
    intro x hx y hy
    rcases le_total x y with h | h
    · exact bound x hx y hy h
    rw [dist_comm, dist_comm x]
    exact bound y hy x hx h
  change (∫ x in (0 : ℝ)..b, deriv f x) + f 0 = f b
  rw [hlip.absolutelyContinuousOnInterval.integral_deriv_eq_sub, sub_add_cancel]

end Fibers.Stability
