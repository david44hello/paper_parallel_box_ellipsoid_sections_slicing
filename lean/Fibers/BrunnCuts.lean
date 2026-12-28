-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BrunnBase

@[expose] public section
noncomputable section
open MeasureTheory Set LogConcaveEntropy278
open scoped Classical Pointwise ENNReal

namespace Fibers.Volume

variable {n : ℕ} {A B C : Set (Vec n)}

namespace Brunn

variable {L : Vec n →L[ℝ] ℝ}

def cut (A : Set (Vec n)) (L : Vec n →L[ℝ] ℝ) (t : ℝ) : Set (Vec n) :=
  A ∩ L ⁻¹' Iic t

lemma compact_cut (hA : IsCompact A) (L : Vec n →L[ℝ] ℝ) (t : ℝ) :
    IsCompact (cut A L t) :=
  hA.inter_right (isClosed_Iic.preimage L.continuous)

lemma cut_subset (A : Set (Vec n)) (L : Vec n →L[ℝ] ℝ) (t : ℝ) :
    cut A L t ⊆ A := inter_subset_left

lemma cut_mono (A : Set (Vec n)) (L : Vec n →L[ℝ] ℝ) :
    Monotone (cut A L) :=
  fun _ _ h => inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr h))

lemma root_mono (hC : IsCompact C) (hAC : A ⊆ C) : root A ≤ root C :=
  Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hAC hC.measure_lt_top.ne)
    (by positivity)

lemma root_cut_mono (hA : IsCompact A) (L : Vec n →L[ℝ] ℝ) :
    Monotone (fun t => root (cut A L t)) :=
  fun _ _ h => root_mono (compact_cut hA L _) (cut_mono _ _ h)

lemma level_null (hL : L ≠ 0) (t : ℝ) : volume {x | L x = t} = 0 := by
  rcases ({x | L x = t} : Set (Vec n)).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, measure_empty]
  change L z = t at hz
  have hk : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro he
    apply hL
    ext x
    have hx : x ∈ LinearMap.ker L.toLinearMap := he.symm ▸ Submodule.mem_top
    exact hx
  have e : {x | L x = t} =
      (fun x => x + -z) ⁻¹' (↑(LinearMap.ker L.toLinearMap) : Set (Vec n)) := by
    ext x
    change L x = t ↔ L (x + -z) = 0
    rw [map_add, map_neg, hz, ← sub_eq_add_neg, sub_eq_zero]
  rw [e, measure_preimage_add_right, Measure.addHaar_submodule volume _ hk]

lemma cut_continuous (hA : IsCompact A) (hL : L ≠ 0) :
    Continuous (fun t => volume.real (cut A L t)) := by
  let F : ℝ → Vec n → ℝ := fun t => (L ⁻¹' Iic t).indicator 1
  have hm (t : ℝ) : MeasurableSet (L ⁻¹' Iic t) :=
    L.continuous.measurable measurableSet_Iic
  have key : (fun t => volume.real (cut A L t)) =
      (fun t => ∫ x in A, F t x) := by
    funext t
    unfold F
    rw [integral_indicator_one (hm t), Measure.real, Measure.real,
      Measure.restrict_apply (hm t), inter_comm]
    rfl
  rw [key, continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · filter_upwards with u using (measurable_one.indicator (hm u)).aestronglyMeasurable
  · filter_upwards with u
    filter_upwards with x
    by_cases hx : x ∈ L ⁻¹' Iic u <;> simp [F, hx]
  · exact integrableOn_const hA.measure_lt_top.ne
  · have he : ∀ᵐ x ∂(volume : Measure (Vec n)), L x ≠ t := by
      rw [ae_iff]
      simpa using level_null hL t
    filter_upwards [ae_restrict_of_ae he] with x hx
    rcases hx.lt_or_gt with hx | hx
    · apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [lt_mem_nhds hx] with u hu
      exact (indicator_of_mem (show x ∈ L ⁻¹' Iic u from hu.le) (1 : Vec n → ℝ)).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [gt_mem_nhds hx] with u hu
      exact (indicator_of_notMem (show x ∉ L ⁻¹' Iic u from not_le.mpr hu) (1 : Vec n → ℝ)).symm

lemma cut_split (hA : IsCompact A) (hL : L ≠ 0) (t : ℝ) :
    volume.real (cut A L t) + volume.real (cut A (-L) (-t)) = volume.real A := by
  have h := measureReal_union_add_inter (μ := volume) (compact_cut hA (-L) (-t)).measurableSet
    (compact_cut hA L t).measure_lt_top.ne (compact_cut hA (-L) (-t)).measure_lt_top.ne
  have he : cut A L t ∪ cut A (-L) (-t) = A := by
    ext x
    simp only [cut, mem_union, mem_inter_iff, mem_preimage, mem_Iic,
      show (-L) x = -L x from rfl, neg_le_neg_iff, ← and_or_left, le_total, and_true]
  have hz : volume (cut A L t ∩ cut A (-L) (-t)) = 0 := by
    refine measure_mono_null ?_ (level_null hL t)
    rintro x ⟨⟨_, (hx : L x ≤ t)⟩, _, (hy : -L x ≤ -t)⟩
    exact hx.antisymm (neg_le_neg_iff.mp hy)
  rw [← h, he, Measure.real, Measure.real, hz, ENNReal.toReal_zero, add_zero]

lemma exists_cut (hn : 0 < n) (hA : Body A) (hL : L ≠ 0)
    {r : ℝ} (hr : r ∈ Ioo 0 (root A)) : ∃ t, root (cut A L t) = r := by
  obtain ⟨a, ha⟩ := hA.1.bddBelow_image L.continuous.continuousOn
  obtain ⟨b, hb⟩ := hA.1.bddAbove_image L.continuous.continuousOn
  have hlo : cut A L (a-1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, (h : L x ≤ a - 1)⟩
    have : a ≤ L x := ha (mem_image_of_mem _ hx)
    linarith
  have hhi : cut A L b = A :=
    inter_eq_self_of_subset_left (fun x hx => hb (mem_image_of_mem _ hx))
  have hc : Continuous (fun t => root (cut A L t)) :=
    (cut_continuous hA.1 hL).rpow_const (fun _ => Or.inr (by positivity))
  apply intermediate_value_univ (a-1) b hc
  change r ∈ Icc (root (cut A L (a-1))) (root (cut A L b))
  rw [hlo, hhi]
  refine ⟨?_, hr.2.le⟩
  simpa [root, Real.zero_rpow (show (n : ℝ)⁻¹ ≠ 0 by positivity)] using hr.1.le

/-- An open set meeting a body intersects it in a set of positive volume. -/
lemma open_pos (hA : Body A) {U : Set (Vec n)} (hU : IsOpen U)
    {x : Vec n} (hx : x ∈ A) (hu : x ∈ U) : 0 < volume (U ∩ A) := by
  have hcl : x ∈ closure (interior A) := by
    rw [hA.2.1.closure_interior_eq_closure_of_nonempty_interior hA.2.2]
    exact subset_closure hx
  exact ((hU.inter isOpen_interior).measure_pos volume
    (mem_closure_iff.mp hcl U hU hu)).trans_le
      (measure_mono (inter_subset_inter_right U interior_subset))

/-- Increasing any cut of strictly intermediate volume gives a strict gain. -/
lemma cut_strict (hn : 0 < n) (hA : Body A) {t u : ℝ}
    (ht : root (cut A L t) ∈ Ioo 0 (root A)) (htu : t < u) :
    root (cut A L t) < root (cut A L u) := by
  obtain ⟨x, hx, (hl : L x ≤ t)⟩ : (cut A L t).Nonempty :=
    nonempty_of_measure_ne_zero (vol_ne_zero hn ht.1)
  have hy : ∃ y ∈ A, t < L y := by
    by_contra! h
    have e : cut A L t = A := inter_eq_self_of_subset_left h
    exact ht.2.ne (congrArg root e)
  obtain ⟨y, hy, hy'⟩ := hy
  obtain ⟨v, htv, hv⟩ := exists_between (lt_min htu hy')
  obtain ⟨hvu, hvy⟩ := lt_min_iff.mp hv
  obtain ⟨z, hz, hz'⟩ := hA.2.1.isPreconnected.intermediate_value hx hy
    L.continuous.continuousOn (show v ∈ Icc (L x) (L y) from ⟨hl.trans htv.le, hvy.le⟩)
  have hp := open_pos hA (isOpen_Ioo.preimage L.continuous) hz
    (show z ∈ L ⁻¹' Ioo t u from show L z ∈ Ioo t u by rw [hz']; exact ⟨htv, hvu⟩)
  have hpos : 0 < volume (cut A L u \ cut A L t) := by
    refine hp.trans_le (measure_mono ?_)
    rintro w ⟨⟨hw, hw'⟩, hwA⟩
    exact ⟨⟨hwA, hw'.le⟩, fun h => hw.not_ge h.2⟩
  have hfin := (compact_cut hA.1 L u).measure_lt_top (μ := volume)
  have hpr : 0 < volume.real (cut A L u \ cut A L t) :=
    ENNReal.toReal_pos hpos.ne' ((measure_mono sdiff_subset).trans_lt hfin).ne
  rw [measureReal_sdiff (cut_mono A L htu.le) (compact_cut hA.1 L t).measurableSet hfin.ne] at hpr
  exact Real.rpow_lt_rpow measureReal_nonneg (sub_pos.mp hpr) (by positivity)

end Brunn
end Fibers.Volume
