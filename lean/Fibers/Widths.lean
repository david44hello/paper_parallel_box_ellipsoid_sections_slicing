-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Profile
public import Fibers.Concave

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Matrix Topology
namespace Fibers
open Clock Global

variable {m d : ℕ} {L : Length} {V g : ℝ → ℝ} {f : ℝ → Vec m} {dims : Fin m → ℕ}

theorem Length.initial {x : ℝ} (hx : x ∈ L.axis) : Icc 0 x ⊆ L.axis := by
  cases L with
  | finite b => exact fun _ ht => ⟨ht.1,ht.2.trans_lt hx.2⟩
  | infinite => exact fun _ ht => ht.1

theorem Length.localAC.continuousOn (h : L.localAC g) : ContinuousOn g L.axis := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := axis_exists_gt hx
  have hc := (h y hy).continuousOn
  rw [uIcc_of_le (axis_nonneg hy)] at hc
  apply (hc x ⟨axis_nonneg hx,hxy.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
    with t ht ht'
  exact ⟨axis_nonneg ht, le_of_lt ht'⟩

theorem Length.localAC.mul {h : ℝ → ℝ} (hg : L.localAC g) (hh : L.localAC h) :
    L.localAC (fun x => g x * h x) := fun b hb => (hg b hb).mul (hh b hb)

theorem Length.localAC.const (c : ℝ) : L.localAC (fun _ => c) :=
  fun _ _ => (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem Length.localAC.pow (h : L.localAC g) (n : ℕ) : L.localAC (fun x => (g x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem Length.localAC.prod {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ)
    (hu : ∀ i, L.localAC (u i)) : L.localAC (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s h ih => simp only [Finset.prod_insert h]; exact (hu i).mul ih

theorem Length.localAC.exp (h : L.localAC g) : L.localAC (fun x => Real.exp (g x)) := by
  intro t ht
  obtain ⟨B,hB⟩ := (h t ht).exists_bound
  have hc : ContDiffOn ℝ 1 Real.exp (Icc (-B) B) := by fun_prop
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.mp
    (by rw [← Real.norm_eq_abs]; exact hB x hx)) (h t ht)

theorem Length.localAC.neg (h : L.localAC g) : L.localAC (-g) :=
  fun b hb => (h b hb).neg

/-- The secants on every closed initial subinterval are bounded by those
to a point beyond the right endpoint. This also controls the origin. -/
theorem convex_ac (hc : ConvexOn ℝ L.axis g) (hm : MonotoneOn g L.axis) : L.localAC g := by
  intro b hb
  obtain ⟨c,hy,hbc⟩ := axis_exists_gt hb
  have h0 := axis_nonneg hb
  have h0' := Length.initial hb (left_mem_Icc.mpr h0)
  let K := (g c - g 0) / (c-b)
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr (hm h0' hy (axis_nonneg hy))) (sub_pos.mpr hbc).le
  have bound (x y : ℝ) (hx : x ∈ Icc 0 b) (hy' : y ∈ Icc 0 b) (hxy : x ≤ y) :
      dist (g y) (g x) ≤ K * dist y x := by
    have hx' := Length.initial hb hx
    have hy0 := Length.initial hb hy'
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm hx' hy0 hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    rw [← div_le_iff₀ (sub_pos.mpr hlt)]
    refine (hc.slope_mono_adjacent hx' hy hlt (hy'.2.trans_lt hbc)).trans ?_
    refine (div_le_div_of_nonneg_right (sub_le_sub_left (hm h0' hy0 hy'.1) (g c))
      (sub_pos.mpr (hy'.2.trans_lt hbc)).le).trans ?_
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hm h0' hy (axis_nonneg hy)))
      (sub_pos.mpr hbc) (sub_le_sub_left hy'.2 _)
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K,hK⟩) ?_
  rw [uIcc_of_le h0]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy'
  rcases le_total y x with h | h
  · exact bound y x hy' hx h
  · rw [dist_comm, dist_comm x]
    exact bound x y hx hy' h

def axialDensity (V : ℝ → ℝ) (f : ℝ → Vec m) (dims : Fin m → ℕ) (x : ℝ) : ℝ :=
  Real.exp (-V x) * ∏ i, f x i ^ dims i

def scaleProfile (L : Length) (V : ℝ → ℝ) (f : ℝ → Vec m) (dims : Fin m → ℕ)
    (e : Fin d ≃ Σ i, Fin (dims i)) : Profile d where
  L := L
  V := V
  h := axialDensity V f dims
  M := fun x => Matrix.diagonal fun j => f x (e j).1 ^ 2

namespace Scales
variable (h : Scales L V f dims)
include h

theorem potential_ac : L.localAC V := convex_ac h.weight.1 h.weight.2
theorem width_ac (i : Fin m) : L.localAC fun t => f t i := by
  have hc := (h.widths i).2.2.1.neg
  have hm : MonotoneOn (-(fun t => f t i)) L.axis :=
    fun x hx y hy hxy => neg_le_neg ((h.widths i).2.2.2 hx hy hxy)
  simpa only [neg_neg] using (convex_ac hc hm).neg

theorem density_ac : L.localAC (axialDensity V f dims) :=
  h.potential_ac.neg.exp.mul (Length.localAC.prod Finset.univ
    (fun i x => (f x i) ^ dims i) (fun i => (h.width_ac i).pow _))

theorem potential_nonneg {x : ℝ} (hx : x ∈ L.axis) : 0 ≤ V x := by
  simpa only [h.origin] using h.weight.2 h.length hx (axis_nonneg hx)

theorem width_mem {x : ℝ} (hx : x ∈ L.axis) (i : Fin m) : 0 < f x i ∧ f x i ≤ 1 :=
  ⟨(h.widths i).2.1 _ hx, ((h.widths i).2.2.2 h.length hx (axis_nonneg hx)).trans_eq
    (h.widths i).1⟩

theorem density_pos {x : ℝ} (hx : x ∈ L.axis) : 0 < axialDensity V f dims x :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => pow_pos (h.width_mem hx i).1 _)

theorem product_le {x : ℝ} (hx : x ∈ L.axis) : (∏ i, (f x i)^dims i) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (pow_pos (h.width_mem hx i).1 _).le)
    (fun i _ => pow_le_one₀ (h.width_mem hx i).1.le (h.width_mem hx i).2)

theorem density_le {x : ℝ} (hx : x ∈ L.axis) :
    axialDensity V f dims x ≤ Real.exp (-V x) :=
  mul_le_of_le_one_right (Real.exp_pos _).le (h.product_le hx)

end Scales
end Fibers
