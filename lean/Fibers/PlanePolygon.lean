-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Inputs.Published

@[expose] public section
noncomputable section
open Set MeasureTheory Real LogConcaveEntropy278
namespace Fibers.Plane

theorem objective_eq {K : Region} (h : CubeLocal.Body K) :
    objective K = Real.exp (-gapOf K) / 12^2 := by
  have hs := body_iff.mp h
  have hv := Sums.body_volume_pos hs.1
  have hd := (Sums.cov_uniform_pos h.compact hv hs.2).det_pos
  rw [gapOf,G, gap, Sums.uniform_entropy h.compact.measurableSet hv,Fintype.card_fin]
  push_cast
  rw [show ∀ x y z : ℝ, -(2*x-2*y-z) = z+ (y+y) - (x+x) by intros; ring,
    Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hd,Real.exp_log hv,
    Real.exp_log (by norm_num : (0:ℝ)<12)]
  unfold objective
  ring

private theorem along {P : ℝ → Region} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : ConvexOn ℝ (Icc a b) (fun t => objective (P t))) :
    (∀ t ∈ Icc a 0, objective (P 0) ≤ objective (P t)) ∨
    (∀ t ∈ Icc 0 b, objective (P 0) ≤ objective (P t)) := by
  by_cases h : ∀ t ∈ Icc a 0, objective (P 0) ≤ objective (P t)
  · exact Or.inl h
  push Not at h
  obtain ⟨s,hs,hlt⟩ := h
  have hs0 := hs.2.lt_of_ne (by intro he; subst s; exact lt_irrefl _ hlt)
  right
  intro t ht
  rcases ht.1.eq_or_lt with he | he
  · rw [he]
  have hmono := hc.slope_mono_adjacent ⟨hs.1,hs.2.trans hb.le⟩ ⟨ha.le.trans ht.1,ht.2⟩ hs0 he
  have hpos := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hs0)
  have h' := (le_div_iff₀ (sub_pos.mpr he)).mp (hpos.le.trans hmono)
  rw [zero_mul] at h'
  exact sub_nonneg.mp h'

private theorem gap_mono {K T : Region} (hk : CubeLocal.Body K) (ht : CubeLocal.Body T)
    (hle : objective K ≤ objective T) : gapOf T ≤ gapOf K := by
  rw [objective_eq hk,objective_eq ht,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<12^2),
    Real.exp_le_exp,neg_le_neg_iff] at hle
  exact hle

/-- A path along which the objective does not drop below its initial
value either reaches the smaller polygon or crosses the chosen distance. -/
private theorem step {P : ℝ → Region} {a b u v r : ℝ} (hs : Icc u v ⊆ Icc a b)
    (hk : ∀ t ∈ Icc a b, CubeLocal.Body (P t))
    (hc : ContinuousOn (fun t => D (P t)) (Icc a b))
    (hsl : ∀ t ∈ Icc u v, objective (P 0) ≤ objective (P t))
    (h0 : 0 ∈ Icc a b) (h : r ∈ uIcc (D (P u)) (D (P v))) (huv : u ≤ v) :
    ∃ K : Region, CubeLocal.Body K ∧ D K = r ∧ gapOf K ≤ gapOf (P 0) := by
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f := fun t => D (P t)) (a := u) (b := v)
    (by rw [uIcc_of_le huv]; exact hc.mono hs) h
  rw [uIcc_of_le huv] at ht
  exact ⟨P t,hk t (hs ht),he,gap_mono (hk 0 h0) (hk _ (hs ht)) (hsl _ ht)⟩

private theorem cross (hslide : MeckesSlide) {r : ℝ} (hr : 0 < r) (n : ℕ) (K : Region)
    (hk : CubeLocal.Body K) (hp : Polygon n K) (hd : r ≤ D K) :
    ∃ T : Region, CubeLocal.Body T ∧ D T = r ∧ gapOf T ≤ gapOf K := by
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    have hnb : ¬CenteredBox K := by
      rintro ⟨A,rfl⟩
      rw [D,dist_eq,uniform_eq,ref_eq] at hd
      have he := CubeLocal.distCube_le (CubeLocal.unif (A '' CubeLocal.cube 2)) A
      simp [CubeLocal.tv] at he
      exact hr.not_ge (hd.trans he)
    obtain ⟨a,b,P,ha,hb,rfl,hm,hbdy,hv,hcv,⟨i,hi,hL⟩,⟨j,hj,hR⟩⟩ := hslide n K hk hp hnb
    have hcont := continuous_distance hm hbdy (fun s hs t ht => (hv s hs).trans (hv t ht).symm)
    have h0 : (0:ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
    rcases along ha hb hcv with hleft | hright
    · have hA := hbdy a (left_mem_Icc.mpr (ha.trans hb).le)
      rcases le_total r (D (P a)) with hge | hle
      · obtain ⟨T,hT,he,hg⟩ := ih i hi _ hA hL hge
        exact ⟨T,hT,he,hg.trans (gap_mono hk hA (hleft a (left_mem_Icc.mpr ha.le)))⟩
      · exact step (Icc_subset_Icc le_rfl hb.le) hbdy hcont hleft h0
          (Icc_subset_uIcc ⟨hle,hd⟩) ha.le
    · have hB := hbdy b (right_mem_Icc.mpr (ha.trans hb).le)
      rcases le_total r (D (P b)) with hge | hle
      · obtain ⟨T,hT,he,hg⟩ := ih j hj _ hB hR hge
        exact ⟨T,hT,he,hg.trans (gap_mono hk hB (hright b (right_mem_Icc.mpr hb.le)))⟩
      · exact step (Icc_subset_Icc ha.le le_rfl) hbdy hcont hright h0
          (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨hle,hd⟩) hb.le

theorem polygon_bound (hslide : MeckesSlide) :
    ∃ c : ℝ, 0 < c ∧ ∀ n K, CubeLocal.Body K → Polygon n K → c * D K ≤ gapOf K := by
  obtain ⟨c,r,hc,hr,hr',h⟩ := local_estimate
  refine ⟨c*(r/2),by positivity,?_⟩
  intro n K hk hp
  rcases lt_or_ge (D K) (r/2) with hnear | hfar
  · have hd : 0 ≤ D K := distance_nonneg _
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le (by linarith)) hd).trans
      (h K hk (by linarith)).1
  · obtain ⟨T,hT,he,hg⟩ := cross hslide (half_pos hr) n K hk hp hfar
    have ht := (h T hT (he.trans_lt (half_lt_self hr))).1
    rw [he] at ht
    exact (mul_le_of_le_one_right (by positivity) (distance_le_one hk)).trans (ht.trans hg)

end Fibers.Plane
