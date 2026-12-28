-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarBase

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

open scoped Topology

/-- The endpoints are immaterial. The inequalities hold throughout the open pieces. -/
structure Cut (L : ℝ) (V : ℝ → ℝ) (f : Fin d → ℝ → ℝ) (j : Fin d) (b : ℝ) : Prop where
  mem : b ∈ Ioc 0 L
  before : ∀ x ∈ Ioo 0 b, 1 / 2 ≤ other L V f j x
  after : ∀ x ∈ Ioo b L, other L V f j x ≤ 1 / 2

theorem exists_cut (P : HalfProfile L V f) (j : Fin d) : ∃ b, Cut L V f j b := by
  let c := L / 2
  have hc : c ∈ Ioo 0 L := ⟨half_pos P.len, half_lt_self P.len⟩
  have ha := (Slack.Box.acH P c (Ioo_subset_Ico_self hc)).continuousOn
  rw [uIcc_of_le hc.1.le] at ha
  have ht : Tendsto (density V f) (𝓝[>] 0) (𝓝 (density V f 0)) :=
    (ha 0 ⟨le_rfl,hc.1.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hc.1) Ioo_subset_Icc_self)
  have hh : 1 / 2 < density V f 0 := by norm_num [density,P.zero,P.init]
  obtain ⟨t,htL,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT P.len)).and
    (ht.eventually (lt_mem_nhds hh))).exists
  have W := width P j
  let S := {x ∈ Ioo 0 L | 1 / 2 ≤ other L V f j x}
  have hS : t ∈ S := by
    refine ⟨htL, le_trans (le_of_lt ht') ?_⟩
    rw [W.factor t htL]
    exact mul_le_of_le_one_left (W.otherPos t htL).le (W.range t htL).2
  have hu : L ∈ upperBounds S := fun _ hx => hx.1.2.le
  have hb : sSup S ∈ Ioc 0 L :=
    ⟨htL.1.trans_le (le_csSup ⟨L,hu⟩ hS), csSup_le ⟨t,hS⟩ hu⟩
  refine ⟨sSup S, hb, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup ⟨t,hS⟩ hx.2
    exact hy.2.trans (W.otherAnti ⟨hx.1.le,hx.2.le.trans hb.2⟩
      (Ioo_subset_Icc_self hy.1) hxy.le)
  intro x hx
  by_contra! he
  exact (le_csSup ⟨L,hu⟩ (show x ∈ S from ⟨⟨hb.1.trans hx.1,hx.2⟩,he.le⟩)).not_gt hx.1

theorem s_eq (j : Fin d) (hb : b ∈ Icc 0 L) :
    s b (f j) = prim (completed L f j) b :=
  prim_congr hb.1 fun _ hx => (HalfProfile.completed_eq j
    ⟨hx.1.le, hx.2.trans_le hb.2⟩).symm

theorem int_f (P : HalfProfile L V f) (j : Fin d) :
    IntervalIntegrable (completed L f j) volume 0 L := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le P.len.le]
  exact (width P j).cont

variable {j : Fin d}

theorem mass_bounds (P : HalfProfile L V f) (C : Cut L V f j b) :
    p L V f b ∈ Icc 0 (2 * Δ L V f j) ∧
    s b (f j) - (1 - p L V f b) ∈ Icc 0 (2 * Δ L V f j) := by
  have W := width P j
  have hb := Ioc_subset_Icc_self C.mem
  have ht := Flow.integral W.int
  have hu := Flow.integral (int_f P j)
  have hv := Flow.integral W.other_int
  have hh := other_loss P j
  have h1 := hv.mono le_rfl hb.1 hb.2 fun x hx => by
    have hx' : x ∈ Ioo 0 L := ⟨hx.1, hx.2.trans_le hb.2⟩
    exact mul_nonneg (W.other_bound x hx').1 (W.density_pos x hx').le
  rw [prim_zero] at h1
  have h2 := hv.mono hb.1 hb.2 le_rfl fun x hx => by
    have hx' : x ∈ Ioo 0 L := ⟨hb.1.trans_lt hx.1, hx.2⟩
    exact mul_nonneg (W.other_bound x hx').1 (W.density_pos x hx').le
  rw [p_eq P j hb, s_eq j hb]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hi := ht.mono hb.1 hb.2 le_rfl (fun x hx =>
      (W.density_pos x ⟨hb.1.trans_lt hx.1,hx.2⟩).le)
    rw [P.mass] at hi
    exact sub_nonneg.mpr hi
  · have hi := ht.le (hv.scale 2) hb.1 hb.2 le_rfl (fun x hx => by
      have hn := W.density_pos x ⟨hb.1.trans_lt hx.1,hx.2⟩
      linarith only [mul_nonneg (sub_nonneg.mpr (C.after x hx)) hn.le])
    rw [P.mass] at hi
    linarith only [hi, h1, hh]
  · have hi := ht.le hu le_rfl hb.1 hb.2 (fun x hx => by
      have hx' : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans_le hb.2⟩
      rw [W.factor x hx']
      exact mul_le_of_le_one_right (W.pos x hx').le (sub_nonneg.mp (W.other_bound x hx').1))
    simp only [prim_zero] at hi
    linarith only [hi]
  have hi := (hu.sub ht).le (hv.scale 2) le_rfl hb.1 hb.2 (fun x hx => by
    have hx' : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans_le hb.2⟩
    rw [W.factor x hx']
    linarith only [mul_nonneg (mul_nonneg (W.pos x hx').le (W.other_bound x hx').1)
      (sub_nonneg.mpr (C.before x hx))])
  simp only [prim_zero] at hi
  linarith only [hi, h2, hh]

theorem mass_error (P : HalfProfile L V f) (C : Cut L V f j b) :
    |s b (f j) - 1| ≤ 2 * Δ L V f j := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mass_bounds P C
  rw [abs_le]
  constructor <;> linarith

theorem cut_estimates (P : HalfProfile L V f) (j : Fin d) :
    ∃ b ∈ Ioc 0 L, Cut L V f j b ∧ p L V f b ≤ 2 * Δ L V f j ∧
      |s b (f j) - 1| ≤ 4 * Δ L V f j := by
  obtain ⟨b,hb⟩ := exists_cut P j
  exact ⟨b, hb.mem, hb, (mass_bounds P hb).1.2,
    (mass_error P hb).trans (by linarith [Δ_nonneg P j])⟩

theorem chord (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L)
    {x : ℝ} (hx : x ∈ Ioo 0 b) : b - x ≤ b * completed L f j x := by
  have W := width P j
  have hp : 0 ≤ completed L f j b := by
    have hh : closure (Ioo 0 L) = Icc 0 L := closure_Ioo P.len.ne
    exact le_on_closure (fun t ht => (W.pos t ht).le) continuousOn_const
      (by rw [hh]; exact W.cont) (by rw [hh]; exact Ioc_subset_Icc_self hb)
  have h := W.conc.slope_anti_adjacent ⟨le_rfl, P.len.le⟩
    (Ioc_subset_Icc_self hb) hx.1 hx.2
  rw [W.init, div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)] at h
  linarith only [h, mul_nonneg hp hx.1.le]

theorem square_eq (P : HalfProfile L V f) (j : Fin d) :
    square (Stability.base L V f) (f j) =
      prim (fun x => completed L f j x ^ 2 * density V f x) L := by
  unfold square Stability.base
  rw [(width P j).expectation]
  exact prim_congr P.len.le fun x hx => by
    rw [HalfProfile.completed_eq j (Ioo_subset_Ico_self hx)]

/-- Integrating L(1-f²) ≤ 2x and E X ≤ 1 with the same primitive.
The latter estimate follows from p ≤ h. -/
theorem length_deficit (P : HalfProfile L V f) (j : Fin d) :
    L * (1 - square (Stability.base L V f) (f j)) ≤ 2 := by
  have W := width P j
  have hu := Flow.integral W.int
  have hv := Flow.integral (W.int.continuousOn_mul (show
    ContinuousOn (fun x => completed L f j x ^ 2) (uIcc 0 L) by
      rw [uIcc_of_le P.len.le]; exact W.cont.pow 2))
  have hs : ∀ x t : ℝ, 0 < x → 0 < t → x + t < L →
      density V f (x + t) ≤ density V f x * density V f t := by
    intro x t hx ht hxt
    have hi := P.profile.submul x t hx ht hxt
    rwa [HalfProfile.density_eq ⟨by positivity,hxt⟩,
      HalfProfile.density_eq ⟨hx,by linarith⟩,HalfProfile.density_eq ⟨ht,by linarith⟩] at hi
  have hn := ((hu.sub hv).scale L).le
    ((hu.add ((Flow.ident L).mul (hu.sub (Flow.const L 1)))).scale 2)
    le_rfl P.len.le le_rfl (fun x hx => by
      have ha := chord P j ⟨P.len,le_rfl⟩ hx
      have hb : L * (1 - completed L f j x ^ 2) ≤ 2 * x := by
        linarith only [ha, mul_nonneg P.len.le (sq_nonneg (1 - completed L f j x))]
      linarith only [mul_le_mul_of_nonneg_right hb (W.density_pos x hx).le,
        tail_le_density W.int W.density_pos W.mass hs x hx])
  simp only [prim_zero,P.mass] at hn
  rw [square_eq P j]
  linarith only [hn]

theorem dominant_length_sharp (P : HalfProfile L V f) (j : Fin d)
    (hj : 3 / 4 ≤ delta (Stability.base L V f) (f j)) : L ≤ 14 / 3 := by
  have hf : square (Stability.base L V f) (f j) ≤ 4 / 7 := by
    rw [Width.sq_eq, div_le_iff₀ (by linarith : 0 < 1 + delta (Stability.base L V f) (f j))]
    linarith
  linarith only [length_deficit P j, mul_le_mul_of_nonneg_left hf P.len.le]

theorem dominant_length (P : HalfProfile L V f) (j : Fin d)
    (hj : 3 / 4 ≤ delta (Stability.base L V f) (f j)) : L ≤ 40 :=
  (dominant_length_sharp P j hj).trans (by norm_num)

end Fibers.TVScalar
