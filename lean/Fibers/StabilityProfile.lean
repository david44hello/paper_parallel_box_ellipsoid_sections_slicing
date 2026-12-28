-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityLaw

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

variable {ι : Type*} [Fintype ι] {L : ℝ} {V : ℝ → ℝ} {f : ι → ℝ → ℝ}

def density (V : ℝ → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) :=
  Real.exp (-V x) * ∏ i, f i x

/-- Normalized finite-interval profiles. Width values at L are their one-sided
limits. V and the centers are only used on the half-open interval. -/
structure Profile (L : ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) : Prop where
  len : 0 < L
  convex : ConvexOn ℝ (Ico 0 L) V
  mono : MonotoneOn V (Ico 0 L)
  zero : V 0 = 0
  conc : ∀ i, ConcaveOn ℝ (Icc 0 L) (f i)
  cont : ∀ i, ContinuousOn (f i) (Icc 0 L)
  anti : ∀ i, AntitoneOn (f i) (Icc 0 L)
  init : ∀ i, f i 0 = 1
  pos : ∀ i, ∀ x ∈ Ioo 0 L, 0 < f i x
  mass : prim (density V f) L = 1

/-- All factors except the distinguished width. -/
def other [DecidableEq ι] (L : ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) (j : ι) (x : ℝ) :=
  if x < L then Real.exp (-V x) * ∏ i ∈ Finset.univ.erase j, f i x else 0

def base (L : ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) := law L (density V f)

namespace Profile

variable (P : Profile L V f)
include P

theorem nonneg {x : ℝ} (hx : x ∈ Ico 0 L) : 0 ≤ V x := by
  simpa [P.zero] using P.mono ⟨le_rfl, P.len⟩ hx hx.1

theorem range (i : ι) {x : ℝ} (hx : x ∈ Ico 0 L) : 0 < f i x ∧ f i x ≤ 1 := by
  constructor
  · rcases hx.1.eq_or_lt with e | e
    · rw [← e, P.init]; norm_num
    exact P.pos i x ⟨e, hx.2⟩
  simpa [P.init] using P.anti i ⟨le_rfl, P.len.le⟩ (Ico_subset_Icc_self hx) hx.1

theorem width [DecidableEq ι] (j : ι) :
    Width L (density V f) (f j) (other L V f j) := by
  refine ⟨P.len, P.conc j, P.cont j, P.anti j, P.init j, P.pos j, ?_, ?_, ?_, ?_, P.mass⟩
  · intro x hx y hy hxy
    unfold other
    by_cases hy' : y < L
    · have hxy' := hxy.trans_lt hy'
      rw [ite_eq_left hy', ite_eq_left hxy']
      have hs : y ∈ Ico 0 L := ⟨hy.1, hy'⟩
      apply mul_le_mul _ _ (Finset.prod_nonneg fun i _ => (P.range i hs).1.le)
        (Real.exp_pos _).le
      · exact Real.exp_le_exp.mpr (neg_le_neg (P.mono ⟨hx.1, hxy'⟩ hs hxy))
      exact Finset.prod_le_prod₀ (fun i _ => (P.range i hs).1.le) (fun i _ => P.anti i hx hy hxy)
    rw [ite_eq_right hy']
    split_ifs with hxy'
    · exact mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun i _ => (P.range i ⟨hx.1, hxy'⟩).1.le)
    · exact le_rfl
  · simp [other, P.len, P.zero, P.init]
  · intro x hx
    rw [other, ite_eq_left hx.2]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => P.pos i x hx)
  intro x hx
  rw [density, other, ite_eq_left hx.2,
    ← Finset.mul_prod_erase Finset.univ (fun i => f i x) (Finset.mem_univ j)]
  ring

omit P [Fintype ι] in
private theorem convex_shift {s : Set ℝ} {r : ℝ → ℝ} (hr : ConvexOn ℝ s r)
    (h0 : 0 ∈ s) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hxt : x + t ∈ s) :
    r x + r t ≤ r 0 + r (x + t) := by
  have hp : 0 < x + t := by positivity
  have h1 := hr.2 h0 hxt (div_nonneg ht.le hp.le) (div_nonneg hx.le hp.le)
    (by rw [← add_div, add_comm t, div_self hp.ne'])
  have h2 := hr.2 h0 hxt (div_nonneg hx.le hp.le) (div_nonneg ht.le hp.le)
    (by rw [← add_div, div_self hp.ne'])
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hp.ne'] at h1 h2
  linarith only [h1, h2,
    show t / (x + t) * r 0 + x / (x + t) * r 0 = r 0 by field_simp; ring,
    show t / (x + t) * r (x + t) + x / (x + t) * r (x + t) = r (x + t) by field_simp; ring]

theorem submul (x t : ℝ) (hx : 0 < x) (ht : 0 < t) (hxt : x + t < L) :
    density V f (x + t) ≤ density V f x * density V f t := by
  have hs : x + t ∈ Ico 0 L := ⟨by positivity, hxt⟩
  have hu := convex_shift P.convex ⟨le_rfl, P.len⟩ hx ht hs
  rw [P.zero] at hu
  unfold density
  rw [mul_mul_mul_comm (Real.exp (-V x)), ← Real.exp_add, ← Finset.prod_mul_distrib]
  apply mul_le_mul _ _ (Finset.prod_nonneg fun i _ => (P.range i hs).1.le) (Real.exp_pos _).le
  · rw [Real.exp_le_exp]; linarith
  apply Finset.prod_le_prod₀ (fun i _ => (P.range i hs).1.le)
  intro i _
  have hi := convex_shift (neg_convexOn_iff.mpr (P.conc i)) ⟨le_rfl, P.len.le⟩ hx ht
    (Ico_subset_Icc_self hs)
  simp only [Pi.neg_apply, P.init] at hi
  have hm := P.range i (show x ∈ Ico 0 L from ⟨hx.le, by linarith⟩)
  have hn := P.range i (show t ∈ Ico 0 L from ⟨ht.le, by linarith⟩)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hn.2)]

theorem int_V : Integrable V (base L V f) := by
  have hc := P.convex.continuousOn_interior
  rw [interior_Ico] at hc
  have hh : ContinuousOn (density V f) (Ioo 0 L) := by
    unfold density
    exact hc.neg.rexp.mul (continuousOn_finsetProd _ (fun i _ => (P.cont i).mono Ioo_subset_Icc_self))
  unfold base law
  rw [integrable_withDensity_iff_integrable_smul₀'
    (hh.aestronglyMeasurable measurableSet_Ioo).aemeasurable.ennreal_ofReal (by simp)]
  apply (integrableOn_const (μ := volume) (s := Ioo 0 L) (C := (1 : ℝ))
    (by simp)).mono'
      ((hh.aestronglyMeasurable measurableSet_Ioo).aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
        (hc.aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hv := P.nonneg (Ioo_subset_Ico_self hx)
  have hf : 0 < density V f x := mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun i _ => P.pos i x hx)
  change ‖(ENNReal.ofReal (density V f x)).toReal * V x‖ ≤ 1
  rw [ENNReal.toReal_ofReal hf.le, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hf.le hv)]
  have hp : (∏ i, f i x) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (P.pos i x hx).le)
    (fun i _ => (P.range i (Ioo_subset_Ico_self hx)).2)
  unfold density
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le hp) hv).trans
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (V x)]

omit P [Fintype ι] in
private theorem prod_loss (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ s, u i ≤ ∑ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hh := Finset.prod_le_one₀ (s := s) (f := u) (fun i _ => (hu i).1) (fun i _ => (hu i).2)
    linarith only [ih, mul_nonneg (sub_nonneg.mpr (hu i).2) (sub_nonneg.mpr hh)]

variable [DecidableEq ι]

theorem other_point (j : ι) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    1 - other L V f j x ≤ 2 * V x + ∑ i ∈ Finset.univ.erase j, deficit (f i) x := by
  rw [other, ite_eq_left hx.2]
  have hn := P.nonneg (Ioo_subset_Ico_self hx)
  have hf (i : ι) : f i x ∈ Icc (0 : ℝ) 1 := (P.width i).range x hx
  have hp := prod_loss (Finset.univ.erase j) (fun i => f i x) hf
  have ht := Finset.prod_le_one₀ (s := Finset.univ.erase j) (f := fun i => f i x)
    (fun i _ => (hf i).1) (fun i _ => (hf i).2)
  have he : Real.exp (-V x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)
  unfold deficit
  linarith only [hp, hn, Real.add_one_le_exp (-V x),
    mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht)]

theorem other_mean (j : ι) :
    (∫ x, 1 - other L V f j x ∂base L V f) ≤
      2 * (∫ x, V x ∂base L V f) +
        ∑ i ∈ Finset.univ.erase j, delta (base L V f) (f i) := by
  have hprob := (P.width j).prob
  have hj : Integrable (fun x => 1 - other L V f j x) (base L V f) := by
    unfold base law
    rw [integrable_withDensity_iff_integrable_smul₀'
      (P.width j).int_density.aemeasurable.ennreal_ofReal (by simp)]
    have hi := (P.width j).other_int
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.len.le] at hi
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal ((P.width j).density_pos x hx).le, mul_comm]
  have hi (i : ι) : Integrable (deficit (f i)) (base L V f) :=
    (P.width i).mem_deficit.integrable (by norm_num)
  have hs := integrable_finsetSum (Finset.univ.erase j) (fun i _ => hi i)
  have hh := integral_mono_ae hj ((P.int_V.const_mul 2).add hs)
    (show ∀ᵐ x ∂base L V f, 1 - other L V f j x ≤ 2 * V x +
      ∑ i ∈ Finset.univ.erase j, deficit (f i) x from (P.width j).supp.mono (P.other_point j))
  simp only [Pi.add_apply] at hh
  rw [integral_add (P.int_V.const_mul 2) hs, integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i)] at hh
  exact hh.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (P.width i).mean_deficit.1))

end Profile

end Fibers.Stability
