-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityRigidity

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! The converse on the normalized half-interval, computed from the moments. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L θ : ℝ} {V : ℝ → ℝ} {f m : ι → ℝ → ℝ}

private theorem prim_eq {g h : ℝ → ℝ} (hL : 0 < L) (hh : ∀ x ∈ Ioo 0 L, g x = h x) :
    prim g L = prim h L := by
  simp only [prim, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hh)

private theorem slope_moments (hL : 0 < L)
    (h : prim (fun x => 1 - x / L) L = 1) :
    L = 2 ∧ prim (fun x => x ^ 2 * (1 - x / L)) L = 2 / 3 ∧
      prim (fun x => (1 - x / L) ^ 2 * (1 - x / L)) L = 1 / 2 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 L :=
    continuous_id.intervalIntegrable _ _
  unfold prim at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.div_const L),
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id] at h
  simp only [smul_eq_mul] at h
  field_simp at h
  have he : L = 2 := by nlinarith
  subst L
  have hi2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 2 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x : ℝ => x ^ 3) volume 0 2 :=
    (continuous_id.pow 3).intervalIntegrable _ _
  refine ⟨rfl, ?_, ?_⟩
  · have hpoly : (fun x : ℝ => x ^ 2 * (1 - x / 2)) = fun x => x ^ 2 - x ^ 3 / 2 := by
      funext; ring
    rw [hpoly, prim, intervalIntegral.integral_sub hi2 (hi3.div_const 2),
      intervalIntegral.integral_div, integral_pow, integral_pow]
    norm_num
  have hpoly : (fun x : ℝ => (1 - x / 2) ^ 2 * (1 - x / 2)) =
      fun x => 1 - 3 / 2 * x + 3 / 4 * x ^ 2 - x ^ 3 / 8 := by
    funext; ring
  have hi1 : IntervalIntegrable (fun x : ℝ => 1 - 3 / 2 * x) volume 0 2 :=
    intervalIntegrable_const.sub (hi.const_mul _)
  rw [hpoly, prim, intervalIntegral.integral_sub (hi1.add (hi2.const_mul (3 / 4)))
    (hi3.div_const 8), intervalIntegral.integral_add hi1 (hi2.const_mul (3 / 4)),
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow, integral_pow,
    integral_id]
  norm_num

namespace Profile

variable (P : Profile L V f)
include P

theorem v_flat (i : ι) (hf : ∀ x ∈ Ico 0 L, f i x = 1) : v (base L V f) f i = 1 := by
  have hprob := (P.width i).prob
  have hs : square (law L (density V f)) (f i) = 1 := by
    rw [square]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂law L (density V f) := by
        apply integral_congr_ae
        filter_upwards [(P.width i).supp] with x hx
        simp [hf x (Ioo_subset_Ico_self hx)]
      _ = 1 := by simp
  simp [v, base, delta, hs]

theorem centered_extremal (j : ι) (he : Extremal L V f m) :
    centeredGap (base L V f) V f = 0 := by
  obtain ⟨hv, _, he⟩ := he
  have hV : (∫ x, V x ∂base L V f) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(P.width j).supp] with x hx
    exact hv x (Ioo_subset_Ico_self hx)
  have hq : square (base L V f) id = prim (fun x => x ^ 2 * density V f x) L :=
    (P.width j).expectation _
  rw [centeredGap, hV, mul_zero, Real.exp_zero, one_mul, hq]
  have hmass := P.mass
  rcases he with hf | ⟨k, hk, hr⟩
  · have hh (x : ℝ) (hx : x ∈ Ioo 0 L) : density V f x = 1 := by
      simp [density, hv x (Ioo_subset_Ico_self hx), fun i => hf i x (Ioo_subset_Ico_self hx)]
    rw [prim_eq P.len hh, prim, intervalIntegral.integral_const] at hmass
    have hL : L = 1 := by simpa using hmass
    have hq' : prim (fun x => x ^ 2 * density V f x) L = 1 / 3 := by
      rw [prim_eq (h := fun x => x ^ 2) P.len (by intro x hx; rw [hh x hx, mul_one]),
        prim, integral_pow, hL]
      norm_num
    rw [hq', Finset.prod_eq_one (fun i _ => P.v_flat i (hf i))]
    norm_num
  have hh (x : ℝ) (hx : x ∈ Ioo 0 L) : density V f x = 1 - x / L := by
    rw [density, hv x (Ioo_subset_Ico_self hx), neg_zero, Real.exp_zero, one_mul,
      Finset.prod_eq_single_of_mem k (Finset.mem_univ k)
        (fun i _ hi => hr i hi x (Ioo_subset_Ico_self hx)), hk x (Ioo_subset_Ico_self hx)]
  rw [prim_eq P.len hh] at hmass
  obtain ⟨_, h2, h3⟩ := slope_moments P.len hmass
  have hs : square (base L V f) (f k) = 1 / 2 := by
    rw [square, base, (P.width k).expectation]
    refine Eq.trans (prim_eq P.len ?_) h3
    intro x hx
    rw [hh x hx, hk x (Ioo_subset_Ico_self hx)]
  have hq' : prim (fun x => x ^ 2 * density V f x) L = 2 / 3 := by
    refine Eq.trans (prim_eq P.len ?_) h2
    intro x hx
    rw [hh x hx]
  rw [hq', Finset.prod_eq_single_of_mem k (Finset.mem_univ k)
    (fun i _ hi => P.v_flat i (hr i hi)), v, delta, hs]
  norm_num

theorem extremal_gap (C : Curvature L θ f m) (j : ι) (he : Extremal L V f m) :
    gap (base L V f) V f m = 0 := by
  have hz (i : ι) : loss (base L V f) (m i) = 0 := by
    obtain ⟨c, hc⟩ := he.2.1 i
    have hx : MemLp id 2 (base L V f) := (P.width i).mem_id
    apply le_antisymm _ (loss_nonneg _ _)
    apply (loss_le hx (P.width i).square_id (P.center_mem C i) c).trans
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [(P.width i).supp] with x hx'
    simp [hc x (Ioo_subset_Ico_self hx')]
  have hx : MemLp id 2 (base L V f) := (P.width j).mem_id
  have hb := cost_bound hx (P.width j).square_id (P.center_mem C) P.v_pos
  rw [← P.gap_difference C j, P.centered_extremal j he] at hb
  simpa [hz] using hb

theorem gap_eq_zero_iff (C : Curvature L θ f m) (j : ι) {K : ℝ} (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) :
    gap (base L V f) V f m = 0 ↔ Extremal L V f m :=
  ⟨P.rigidity C j hk hs ht, P.extremal_gap C j⟩

end Profile

end Fibers.Stability
