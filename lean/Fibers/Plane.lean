-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.PlanePolygon
public import Fibers.Polygon
public import Fibers.TreeClaim

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology
namespace Fibers.Plane

/-- Extend the polygon bound by convergence of area, covariance and total variation. -/
theorem global_estimate (hslide : MeckesSlide) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : Region, CubeLocal.Body K → c * D K ≤ gapOf K := by
  obtain ⟨c,hc,h⟩ := polygon_bound hslide
  refine ⟨c,hc,?_⟩
  intro K hK
  obtain ⟨hk,hs⟩ := body_iff.mp hK
  obtain ⟨P,hP,ht,hg⟩ := Fibers.Polygon.approx K hk hs
  have hp (n) := (body_iff (K := P n)).mpr ⟨(hP n).1,(hP n).2.1⟩
  have hd : Tendsto (fun n => D (P n)) atTop (𝓝 (D K)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
    intro n
    rw [Real.dist_eq]
    exact abs_distance_sub (hp n) hK
  refine le_of_tendsto_of_tendsto' (hd.const_mul c) hg ?_
  intro n
  obtain ⟨s,he⟩ := (hP n).2.2
  exact h s.card _ (hp n) ⟨s,le_rfl,he⟩

/-- Lemma 5.2. The input is the polygon movement of Meckes, including
convexity of the objective. The local theorem is proved in the imported library. -/
theorem planeClaim (hslide : MeckesSlide) : PlaneClaim := by
  obtain ⟨c,hc,h⟩ := global_estimate hslide
  obtain ⟨_,_,_,hr,_,hnear⟩ := local_estimate
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro K hk hs
  have hb := body_iff.mpr ⟨hk,hs⟩
  have he := h K hb
  have hn : 0 ≤ D K := distance_nonneg _
  refine ⟨⟨(mul_nonneg hc.le hn).trans he,?_,Sums.G_centeredBox⟩,(le_inv_mul_iff₀ hc).mpr he⟩
  intro hz
  have hz' : gapOf K = 0 := hz
  have hd : D K ≤ 0 := nonpos_of_mul_nonpos_right (he.trans_eq hz') hc
  exact (hnear K hb (hd.trans_lt hr)).2.mp hz'

/-- Theorem 7.2 for the full quotient with one nonzero vector at each end of every edge. -/
theorem treeClaim (hslide : MeckesSlide) : TreeClaim :=
  treeClaim_of_planeClaim (planeClaim hslide)

end Fibers.Plane
