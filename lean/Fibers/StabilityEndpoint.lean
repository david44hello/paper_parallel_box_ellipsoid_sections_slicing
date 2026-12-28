-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityProfile

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

open scoped Topology

/-- Choose the left limit at the missing right endpoint. -/
def completeWidth (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < L then f x else sInf (f '' Ioo 0 L)

variable {L : ℝ} {g : ℝ → ℝ}

theorem complete_eq {x : ℝ} (hx : x < L) : completeWidth L g x = g x :=
  ite_eq_left hx

theorem complete_width (hL : 0 < L) (hc : ConcaveOn ℝ (Ico 0 L) g)
    (ha : AntitoneOn g (Ico 0 L)) (hg : ∀ x ∈ Ico 0 L, 0 < g x) :
    ContinuousOn (completeWidth L g) (Icc 0 L) ∧
    AntitoneOn (completeWidth L g) (Icc 0 L) ∧
    ConcaveOn ℝ (Icc 0 L) (completeWidth L g) := by
  let F := completeWidth L g
  have hi : ContinuousOn F (Ioo 0 L) := by
    have hr := hc.continuousOn_interior
    rw [interior_Ico] at hr
    exact hr.congr fun _ hx => complete_eq hx.2
  have hb : BddBelow (g '' Ioo 0 L) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hg _ (Ioo_subset_Ico_self hx)).le
  have hleft : Tendsto F (𝓝[<] L) (𝓝 (F L)) := by
    have he : F L = sInf (g '' Ioo 0 L) := by simp [F, completeWidth]
    rw [he]
    have ht := AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hL)
      (ha.mono Ioo_subset_Ico_self) hb
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (complete_eq (g := g) hx).symm
  have hright : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    let b := L / 2
    have hh : b ∈ Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
    let A := fun x : ℝ => g 0 + x * ((g b - g 0) / b)
    have ht : Tendsto A (𝓝[>] 0) (𝓝 (F 0)) := by
      have he : F 0 = A 0 := by simp [A, F, complete_eq hL]
      rw [he]
      exact (show Continuous A by unfold A; fun_prop).continuousWithinAt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh.1)]
        with x hx hxb
      have hx0 : 0 < x := hx
      have hxb' : x < b := hxb
      have hs := hc.slope_anti_adjacent ⟨le_rfl, hL⟩ (Ioo_subset_Ico_self hh) hx0 hxb'
      rw [div_le_div_iff₀ (sub_pos.mpr hxb') (sub_pos.mpr hx0)] at hs
      change g 0 + x * ((g b - g 0) / b) ≤ completeWidth L g x
      rw [complete_eq (hxb'.trans hh.2)]
      have hp := hh.1
      field_simp
      linarith only [hs]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)]
      with x hx hxb
    change completeWidth L g x ≤ completeWidth L g 0
    rw [complete_eq hL, complete_eq (show x < L from hxb)]
    exact ha ⟨le_rfl, hL⟩ ⟨le_of_lt hx, hxb⟩ (le_of_lt hx)
  have hcont : ContinuousOn F (Icc 0 L) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      have hci : ContinuousWithinAt F (Ici 0) 0 := by
        rw [← insert_Ioi, continuousWithinAt_insert_self]; exact hright
      exact hci.mono Icc_subset_Ici_self
    rcases hx.2.eq_or_lt with h' | h'
    · subst x
      have hci : ContinuousWithinAt F (Iic L) L := by
        rw [← insert_Iio, continuousWithinAt_insert_self]; exact hleft
      exact hci.mono Icc_subset_Iic_self
    exact (hi.continuousAt (isOpen_Ioo.mem_nhds ⟨h, h'⟩)).continuousWithinAt
  refine ⟨hcont, ?_, concaveOn_of_slope_anti_adjacent (convex_Icc 0 L) ?_⟩
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with he | he
    · rw [he]
    have hxl := he.trans_le hy.2
    have hmono (t : ℝ) (ht : t ∈ Ioo x L) : F t ≤ F x := by
      rw [show F t = _ from complete_eq (g := g) ht.2, show F x = _ from complete_eq (g := g) hxl]
      exact ha ⟨hx.1, hxl⟩ ⟨hx.1.trans ht.1.le, ht.2⟩ ht.1.le
    exact le_on_closure hmono (hcont.mono (by rw [closure_Ioo hxl.ne]; exact Icc_subset_Icc hx.1 le_rfl))
      continuousOn_const (by rw [closure_Ioo hxl.ne]; exact ⟨hxy, hy.2⟩)
  intro x y z hx hz hxy hyz
  have hyl := hyz.trans_le hz.2
  have hxl := hxy.trans hyl
  have hm (t : ℝ) (ht : t ∈ Ioo y L) :
      (F t - F y) * (y - x) ≤ (F y - F x) * (t - y) := by
    have hs := hc.slope_anti_adjacent ⟨hx.1, hxl⟩ ⟨hx.1.trans (hxy.trans ht.1).le, ht.2⟩ hxy ht.1
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr hxy)] at hs
    simpa only [F, complete_eq ht.2, complete_eq hyl, complete_eq hxl] using hs
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  have ht : ContinuousOn F (closure (Ioo y L)) :=
    hcont.mono (by rw [closure_Ioo hyl.ne]; exact Icc_subset_Icc (hx.1.trans hxy.le) le_rfl)
  exact le_on_closure hm ((ht.sub continuousOn_const).mul continuousOn_const)
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    (by rw [closure_Ioo hyl.ne]; exact ⟨hyz.le, hz.2⟩)

variable {ι : Type*} [Fintype ι] {V : ℝ → ℝ} {f m : ι → ℝ → ℝ} {θ : ℝ}

/-- Direct half-open interface, requiring no endpoint or regularity data. -/
structure HalfProfile (L : ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) : Prop where
  len : 0 < L
  convex : ConvexOn ℝ (Ico 0 L) V
  mono : MonotoneOn V (Ico 0 L)
  zero : V 0 = 0
  conc : ∀ i, ConcaveOn ℝ (Ico 0 L) (f i)
  anti : ∀ i, AntitoneOn (f i) (Ico 0 L)
  init : ∀ i, f i 0 = 1
  pos : ∀ i, ∀ x ∈ Ico 0 L, 0 < f i x
  mass : prim (density V f) L = 1

def completed (L : ℝ) (f : ι → ℝ → ℝ) (i : ι) := completeWidth L (f i)

namespace HalfProfile

variable (P : HalfProfile L V f)

omit [Fintype ι] in
theorem completed_eq (i : ι) {x : ℝ} (hx : x ∈ Ico 0 L) :
    completed L f i x = f i x := complete_eq hx.2

theorem density_eq {x : ℝ} (hx : x ∈ Ioo 0 L) :
    density V (completed L f) x = density V f x := by
  simp [density, completed, complete_eq hx.2]

theorem base_eq : base L V (completed L f) = base L V f := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [density_eq hx]

include P

theorem profile : Profile L V (completed L f) := by
  have hh (i : ι) := complete_width P.len (P.conc i) (P.anti i) (P.pos i)
  refine ⟨P.len, P.convex, P.mono, P.zero, fun i => (hh i).2.2, fun i => (hh i).1,
    fun i => (hh i).2.1, ?_, ?_, ?_⟩
  · intro i
    rw [completed, complete_eq P.len, P.init]
  · intro i x hx
    rw [completed, complete_eq hx.2]
    exact P.pos i x (Ioo_subset_Ico_self hx)
  apply Eq.trans _ P.mass
  simp only [prim, intervalIntegral.integral_of_le P.len.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact density_eq hx

variable [DecidableEq ι]

theorem delta_eq (i : ι) :
    delta (base L V f) (completed L f i) = delta (base L V f) (f i) := by
  have hs := (P.profile.width i).supp
  change ∀ᵐ x ∂base L V (completed L f), x ∈ Ioo 0 L at hs
  rw [base_eq] at hs
  have he : square (base L V f) (completed L f i) = square (base L V f) (f i) := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [completed_eq i (Ioo_subset_Ico_self hx)]
  rw [delta, delta, he]

end HalfProfile

end Fibers.Stability
