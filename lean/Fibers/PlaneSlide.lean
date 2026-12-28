-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.PlaneNear

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter Real
open scoped Topology

namespace Fibers.Plane

variable {K : Region} {a b t : ℝ} {P : ℝ → Region}

/-- At each parameter, the region is the convex hull of finitely many
continuously moving points. Redundant points are allowed throughout. -/
def Moving (P : ℝ → Region) : Prop :=
  ∃ (n : ℕ) (v : Fin n → ℝ → Vec 2), (∀ i, Continuous (v i)) ∧
    ∀ u, P u = convexHull ℝ (range (fun i => v i u))

private theorem eventually_subset (hm : Moving P) (hc : Convex ℝ (P t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 t, P s ⊆ cthickening ε (P t) := by
  obtain ⟨n,v,hv,he⟩ := hm
  have h (i : Fin n) : ∀ᶠ s in 𝓝 t, dist (v i s) (v i t) < ε :=
    (hv i).continuousAt.eventually (ball_mem_nhds _ hε)
  filter_upwards [eventually_all.mpr h] with s hs
  rw [he s]
  refine (convexHull_min ?_ (hc.thickening ε)).trans (thickening_subset_cthickening _ _)
  rintro _ ⟨i,rfl⟩
  refine mem_thickening_iff.mpr ⟨v i t, ?_,hs i⟩
  rw [he t]
  exact subset_convexHull ℝ _ (mem_range_self i)

theorem continuous_distance (hm : Moving P) (hk : ∀ t ∈ Icc a b, CubeLocal.Body (P t))
    (hv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, volume.real (P s) = volume.real (P t)) :
    ContinuousOn (fun t => D (P t)) (Icc a b) := by
  intro t ht
  have h := hk t ht
  have hp : 0 < volume.real (P t) := h.vol_pos
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hc := tendsto_measure_cthickening_of_isCompact (μ := volume) h.compact
  have hr := (ENNReal.tendsto_toReal h.compact.measure_lt_top.ne).comp hc
  have hlt : volume.real (P t) < volume.real (P t) + ε * volume.real (P t) :=
    lt_add_of_pos_right _ (mul_pos hε hp)
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), volume.real (cthickening r (P t)) <
      volume.real (P t) + ε * volume.real (P t) :=
    (hr.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hpos,hr'⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  change volume.real (cthickening r (P t)) < _ at hr'
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (eventually_subset hm h.convex hpos)
  refine ⟨δ,hδ,?_⟩
  intro s hs hst
  have H := hk s hs
  rw [Real.dist_eq]
  refine (abs_distance_sub H h).trans_lt ?_
  rw [CubeLocal.tv_unif_overlap H h, CubeLocal.vol, CubeLocal.vol, CubeLocal.vol,
      hv s hs t ht,max_self, sub_lt_comm, lt_div_iff₀ hp]
  have hu : P s ∪ P t ⊆ cthickening r (P t) :=
    union_subset (hsub (show s ∈ Metric.ball t δ from hst)) (self_subset_cthickening _)
  have hμ := (measureReal_mono (μ := volume) hu
    h.compact.isBounded.cthickening.measure_lt_top.ne).trans_lt hr'
  have ha := measureReal_union_add_inter (μ := volume) (s := P s) h.compact.measurableSet
    H.compact.measure_lt_top.ne h.compact.measure_lt_top.ne
  rw [hv s hs t ht] at ha
  linarith

end Fibers.Plane
