-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Sign
public import Fibers.StabilityEndpoint

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

def box (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) : Fibers.Profile d where
  L := .finite L
  V := V
  h := Stability.density V f
  M := fun x => Matrix.diagonal fun i => f i x ^ 2

theorem avg_diag (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (x : ℝ) :
    (box L V f).A x = Matrix.diagonal fun i => (box L V f).avg x (fun t => f i t ^ 2) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [Profile.A, box]
  simp [Profile.A, Profile.avg, box, h]

private theorem local_ac {g : ℝ → ℝ} (hc : ConvexOn ℝ (Ico 0 L) g)
    (hm : MonotoneOn g (Ico 0 L)) (b : ℝ) (hb : b ∈ Ico 0 L) :
    AbsolutelyContinuousOnInterval g 0 b := by
  obtain ⟨c,hbc,hcl⟩ := exists_between hb.2
  let K := (g c - g b) / (c - b)
  have hc' : c ∈ Ico 0 L := ⟨hb.1.trans hbc.le, hcl⟩
  have hk : 0 ≤ K := div_nonneg (sub_nonneg.mpr (hm hb hc' hbc.le)) (sub_nonneg.mpr hbc.le)
  have bound : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, x ≤ y → dist (g x) (g y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with he | hl
    · simp [he]
    have hx' : x ∈ Ico 0 L := ⟨hx.1, hx.2.trans_lt hb.2⟩
    have hy' : y ∈ Ico 0 L := ⟨hy.1, hy.2.trans_lt hb.2⟩
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hm hx' hy' hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply (div_le_iff₀ (sub_pos.mpr hl)).mp
    rcases hy.2.eq_or_lt with rfl | hlt
    · exact hc.slope_mono_adjacent hx' hc' hl hbc
    exact (hc.slope_mono_adjacent hx' hb hl hlt).trans
      (hc.slope_mono_adjacent hy' hc' hlt hbc)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K.toNNReal)
  rw [uIcc_of_le hb.1, lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hk]
  intro x hx y hy
  rcases le_total x y with h | h
  · exact bound x hx y hy h
  rw [dist_comm, dist_comm x]
  exact bound y hy x hx h

namespace Box

variable (P : Stability.HalfProfile L V f)
include P

theorem acV : (box L V f).L.localAC V := local_ac P.convex P.mono

theorem acF (i : Fin d) : (box L V f).L.localAC (f i) := by
  intro b hb
  have hm : MonotoneOn (-(f i)) (Ico 0 L) :=
    fun _ hx _ hy hxy => neg_le_neg (P.anti i hx hy hxy)
  simpa using (local_ac (neg_convexOn_iff.mpr (P.conc i)) hm b hb).neg

theorem acH : (box L V f).L.localAC (Stability.density V f) := by
  intro b hb
  have hV := (acV P b hb).neg
  obtain ⟨B,hB⟩ := hV.exists_bound
  have hc : ContDiffOn ℝ 1 Real.exp (Icc (-B) B) := by fun_prop
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have he : AbsolutelyContinuousOnInterval (fun t => exp (-V t)) 0 b :=
    hK.comp_absolutelyContinuousOnInterval (fun t ht =>
      abs_le.mp (by rw [← Real.norm_eq_abs]; exact hB t ht)) hV
  apply he.mul
  suffices hh : ∀ s : Finset (Fin d),
      AbsolutelyContinuousOnInterval (fun x => ∏ i ∈ s, f i x) 0 b from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Stability.Flow.const b 1).ac
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (acF P i b hb).mul ih

theorem density_pos (hx : x ∈ Ico 0 L) : 0 < Stability.density V f x :=
  mul_pos (exp_pos _) (Finset.prod_pos fun i _ => P.pos i x hx)

theorem density_anti : AntitoneOn (Stability.density V f) (Ico 0 L) := by
  intro s hs t ht h
  unfold Stability.density
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (P.mono hs ht h)))
    (Finset.prod_le_prod₀ (fun i _ => (P.pos i t ht).le) (fun i _ => P.anti i hs ht h))
    (Finset.prod_nonneg fun i _ => (P.pos i t ht).le) (exp_pos _).le

theorem mass : (box L V f).mass 0 = 1 := by
  have h := P.mass
  rw [Stability.prim, intervalIntegral.integral_of_le P.len.le, integral_Ioc_eq_integral_Ioo] at h
  change (∫ x in Ico (0:ℝ) L, Stability.density V f x) = 1
  rwa [integral_Ico_eq_integral_Ioo]

theorem regular (j : Fin d) : (box L V f).Regular := by
  refine ⟨Nat.zero_lt_of_lt j.isLt, ⟨le_rfl, P.len⟩, fun x hx => density_pos P hx,
    fun x hx => Matrix.PosDef.diagonal (fun i => pow_pos (P.pos i x hx) _),
    acH P, acV P, ?_, ?_⟩
  · intro i k b hb
    by_cases h : i = k
    · subst k
      simpa [box, pow_two] using! (acF P i b hb).mul (acF P i b hb)
    simpa [box, h] using (Stability.Flow.const b 0).ac
  change IntegrableOn (fun t => Stability.density V f t *
    (1 + |V t| + (Matrix.diagonal fun i => f i t ^ 2).trace)) (Ico 0 L)
  rw [integrableOn_Ico_iff_integrableOn_Ioo]
  have hv := P.convex.continuousOn_interior
  rw [interior_Ico] at hv
  have hf (i : Fin d) := (P.conc i).continuousOn_interior
  simp only [interior_Ico] at hf
  have hc : ContinuousOn (Stability.density V f) (Ioo 0 L) :=
    hv.neg.rexp.mul (continuousOn_finsetProd _ fun i _ => hf i)
  simp only [Matrix.trace_diagonal]
  have hmeas : ContinuousOn (fun t => Stability.density V f t *
      (1 + |V t| + ∑ i, f i t ^ 2)) (Ioo 0 L) :=
    hc.mul ((continuousOn_const.add hv.abs).add (continuousOn_finsetSum _ fun i _ => (hf i).pow 2))
  apply (integrableOn_const (s := Ioo 0 L) (C := 2 + (d:ℝ)) (μ := volume)
    (by simp)).mono' (hmeas.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Ico_self ht
  have hn := (density_pos P ht').le
  have hV := P.mono ⟨le_rfl, P.len⟩ ht' ht.1.le
  rw [P.zero] at hV
  have hle (i : Fin d) : f i t ≤ 1 := by
    simpa [P.init] using P.anti i ⟨le_rfl, P.len⟩ ht' ht.1.le
  have hh := density_anti P ⟨le_rfl, P.len⟩ ht' ht.1.le
  have h1 : Stability.density V f t ≤ 1 := by simpa [Stability.density, P.zero, P.init] using hh
  have h2 : Stability.density V f t * V t ≤ 1 := by
    have hp := Finset.prod_le_one₀ (s := Finset.univ) (f := fun i => f i t)
      (fun i _ => (P.pos i t ht').le) (fun i _ => hle i)
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (exp_pos (-V t)).le hp) hV).trans
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (V t)]
  have h3 : (∑ i, f i t ^ 2) ≤ d := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_one₀ (P.pos i t ht').le (hle i) (n := 2))
  rw [Real.norm_eq_abs, abs_of_nonneg hV, abs_of_nonneg (by positivity)]
  linarith only [h1,h2,mul_le_mul h1 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one]

theorem defect (hx : x ∈ Ico 0 L) : (box L V f).D x = 0 := by
  have hp (i : Fin d) := (P.pos i x hx).ne'
  simp only [Profile.D, box, Stability.density, Matrix.det_diagonal,
    Real.log_mul (exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)),
    Real.log_exp, Real.log_prod (fun i _ => hp i),
    Real.log_prod (fun i _ => pow_ne_zero 2 (hp i)), Real.log_pow, ← Finset.mul_sum]
  push_cast
  ring

end Box

end Fibers.Slack
