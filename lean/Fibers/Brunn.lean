-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BrunnMatch

@[expose] public section

/-!
For each linear functional, index the cuts by the nth root of their volume.
In `BrunnMatch` the lower and upper cuts exhaust the entire midpoint volume.
This gives the midpoint comparison used by the finite mesh argument in
`BrunnMesh`, so the two quantiles differ by a constant. Here we identify
that constant from first moments and use separation to recover the sets.
-/

noncomputable section
open MeasureTheory Set LogConcaveEntropy278
open scoped Classical Pointwise ENNReal

namespace Fibers.Volume

variable {n : ℕ} {A B : Set (Vec n)}

namespace Brunn

variable {L : Vec n →L[ℝ] ℝ} {m c : ℝ} {f g : ℝ → ℝ}

lemma cut_le_of_shift (hf : Quantile A L m f) (hg : Quantile B L m g)
    (hs : ∀ r ∈ Ioo 0 m, g r = f r + c) (t : ℝ) :
    root (cut A L t) ≤ root (cut B L (t + c)) := by
  by_contra! h
  obtain ⟨r, hlo, hhi⟩ := exists_between h
  have hr : r ∈ Ioo 0 m := ⟨(root_nonneg _).trans_lt hlo,
    hhi.trans_le ((root_mono hf.body.1 (cut_subset _ _ _)).trans_eq hf.total)⟩
  have hft : f r ≤ t := by
    by_contra! h'
    exact hhi.not_ge ((root_cut_mono hf.body.1 L h'.le).trans_eq (hf.level r hr))
  have hgt : g r ≤ t + c := by rw [hs r hr]; exact add_le_add_left hft _
  exact hlo.not_ge ((hg.level r hr).symm.trans_le (root_cut_mono hg.body.1 L hgt))

lemma shift_cuts (hn : 0 < n) (hf : Quantile A L m f) (hg : Quantile B L m g)
    (hs : ∀ r ∈ Ioo 0 m, g r = f r + c) (t : ℝ) :
    volume (cut A L t) = volume (cut B L (t + c)) := by
  have h' := cut_le_of_shift (c := -c) hg hf
    (fun r hr => by rw [hs r hr]; ring) (t+c)
  rw [add_neg_cancel_right] at h'
  have he := (cut_le_of_shift hf hg hs t).antisymm h'
  apply (ENNReal.toReal_eq_toReal_iff' (compact_cut hf.body.1 L t).measure_lt_top.ne
    (compact_cut hg.body.1 L (t+c)).measure_lt_top.ne).mp
  change volume.real (cut A L t) = volume.real (cut B L (t+c))
  rw [← root_pow hn, ← root_pow hn (cut B L (t+c)), he]

/-- Equal cumulative masses identify the projections as measures on the line. -/
lemma projected_eq (hA : IsCompact A)
    (he : ∀ t, volume (cut A L t) = volume (cut B L (t+c))) :
    (volume.restrict A).map (fun x => L x + c) = (volume.restrict B).map L := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have hm : Measurable (fun x => L x + c) := L.continuous.measurable.add measurable_const
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic,
    Measure.map_apply L.continuous.measurable measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic),
    Measure.restrict_apply (L.continuous.measurable measurableSet_Iic),
    inter_comm _ A, inter_comm _ B]
  have hpre : (fun x => L x + c) ⁻¹' Iic t = L ⁻¹' Iic (t - c) := by
    ext x
    exact le_sub_iff_add_le.symm
  rw [hpre]
  simpa only [sub_add_cancel, cut] using he (t-c)

/-- For equal-volume bodies this is the centroid of B minus the centroid of A. -/
def displacement (A B : Set (Vec n)) : Vec n :=
  (volume.real A)⁻¹ • ((∫ y in B, y) - (∫ x in A, x))

/-- Taking first moments recovers the same translation vector in every direction. -/
lemma shift_eq (hA : Body A) (hB : Body B)
    (he : ∀ t, volume (cut A L t) = volume (cut B L (t+c))) :
    L (displacement A B) = c := by
  have hi : (∫ x in A, L x + c) = ∫ y in B, L y := by
    calc
      _ = ∫ t : ℝ, t ∂(volume.restrict A).map (fun x => L x + c) :=
        (integral_map (L.continuous.add continuous_const).measurable.aemeasurable
          continuous_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [projected_eq hA.1 he]
        exact integral_map L.continuous.measurable.aemeasurable continuous_id.aestronglyMeasurable
  have ia : Integrable (fun x => x) (volume.restrict A) :=
    continuous_id.continuousOn.integrableOn_compact hA.1
  have ib : Integrable (fun x => x) (volume.restrict B) :=
    continuous_id.continuousOn.integrableOn_compact hB.1
  rw [integral_add (L.continuous.continuousOn.integrableOn_compact hA.1)
    (integrableOn_const hA.1.measure_lt_top.ne), setIntegral_const,
    L.integral_comp_comm ia, L.integral_comp_comm ib, smul_eq_mul] at hi
  unfold displacement
  rw [map_smul, map_sub, smul_eq_mul, ← hi, add_sub_cancel_left,
    inv_mul_cancel_left₀ (body_pos hA).ne']

lemma all_cuts (hn : 0 < n) (hA : Body A) (hB : Body B)
    (hab : volume.real A = volume.real B)
    (hc : volume.real (halfSum A B) = volume.real A)
    (L : Vec n →L[ℝ] ℝ) (hL : L ≠ 0) (t : ℝ) :
    volume (cut A L t) = volume (cut B L (t + L (displacement A B))) := by
  obtain ⟨f, hf⟩ := quantile_exists hn hA hL rfl
  obtain ⟨g, hg⟩ := quantile_exists hn hB hL (show root B = root A by unfold root; rw [hab])
  obtain ⟨c, hs⟩ := (matched_of_equal hn hL hf hg hab hc).shift hn hf hg
  have he := shift_cuts hn hf hg hs
  rw [shift_eq hA hB he]
  exact he t

/-- A strictly separating hyperplane would yield a positive cut of A
corresponding to an empty cut of B. -/
lemma translated_mem (hA : Body A) (hB : Body B) {w : Vec n}
    (he : ∀ L : Vec n →L[ℝ] ℝ, L ≠ 0 → ∀ t : ℝ,
      volume (cut A L t) = volume (cut B L (t + L w))) {x : Vec n} (hx : x ∈ A) :
    w + x ∈ B := by
  by_contra h
  obtain ⟨L, t, hlt, hgt⟩ := geometric_hahn_banach_point_closed hB.2.1 hB.1.isClosed h
  have hL : L ≠ 0 := by
    obtain ⟨y, hy⟩ := body_nonempty hB
    intro h0
    simpa [h0] using hlt.trans (hgt y hy)
  rw [map_add] at hlt
  have hp := open_pos hA (isOpen_Iio.preimage L.continuous) hx
    (show x ∈ L ⁻¹' Iio (t - L w) from show L x < t - L w by linarith)
  have hpos : 0 < volume (cut A L (t - L w)) :=
    hp.trans_le (measure_mono fun _ hu => ⟨hu.2, (show _ < _ from hu.1).le⟩)
  have hzero : cut B L t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => (hgt y hy.1).not_ge hy.2
  rw [he L hL, sub_add_cancel, hzero, measure_empty] at hpos
  exact lt_irrefl _ hpos

end Brunn

open Brunn in
/-- Brunn–Minkowski for nonnegative weights summing to one. -/
theorem bm (n : ℕ) (hn : 0 < n) : BrunnMinkowski n := by
  intro A B hA hB a d ha hd had
  rw [blend_eq]
  rcases ha.eq_or_lt with rfl | ha
  · simp [show d = 1 by linarith, Set.zero_smul_set (body_nonempty hA)]
  rcases hd.eq_or_lt with rfl | hd
  · simp [show a = 1 by linarith, Set.zero_smul_set (body_nonempty hB)]
  exact subset_weighted hn hA.1 hB.1 ((hA.1.smul a).add (hB.1.smul d))
    (root_pos (body_pos hA)) (root_pos (body_pos hB)) ha hd (Subset.refl _)

open Brunn in
/-- Equal volumes and equality at the midpoint force translation by the
difference of the centroids. -/
theorem bmEq (n : ℕ) (hn : 0 < n) : BrunnMinkowskiEquality n := by
  intro A B hA hB hab hc
  rw [blend_eq] at hc
  have he := all_cuts hn hA hB hab hc
  let w := displacement A B
  refine ⟨w, Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hy' : -w + y ∈ A := by
      apply translated_mem hB hA _ hy
      intro L hL t
      rw [he L hL, map_neg, neg_add_cancel_right]
    exact ⟨-w + y, hy', add_neg_cancel_left w y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact translated_mem hA hB he hx

end Fibers.Volume
