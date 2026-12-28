-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Closed

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace Fibers.Threshold

def width (x : ℝ) : ℝ := 1 - max (x-1) 0 / 2
def f (x : ℝ) : Vec 1 := fun _ => width x
def m (x : ℝ) : Vec 1 := fun _ => (max (x-1) 0 - max (-x-1) 0)/2
def L := Length.finite 3
def Z := weighted (movingSet L f m) 0
def Z₀ := weighted (movingSet L f 0) 0

theorem width_concave : ConcaveOn ℝ L.axis width := by
  refine ⟨convex_Ico _ _,?_⟩
  intro x _ y _ a b ha hb hab
  have h : max (a*x+b*y-1) 0 ≤ a*max (x-1) 0 + b*max (y-1) 0 := by
    refine max_le ?_ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (x-1) (0:ℝ)) ha,
      mul_le_mul_of_nonneg_left (le_max_left (y-1) (0:ℝ)) hb,hab]
  simp only [width,smul_eq_mul]
  linarith

theorem data : BoxData L 0 f := by
  refine ⟨one_pos,by norm_num [L,Length.valid,Length.axis,Length.tail],
    ⟨convexOn_const _ (convex_Ico _ _),fun _ _ _ _ _ => le_rfl⟩,rfl,fun i =>
      ⟨by norm_num [f,width],?_,width_concave,?_⟩,?_⟩
  · intro t ht
    change 0 < 1 - max (t-1) 0 / 2
    have h : t < 3 := ht.2
    rw [sub_pos,div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact max_lt (by linarith) (by norm_num)
  · intro x _ y _ h
    simp only [f,width]
    gcongr
  · change IntegrableOn _ (Ico (0:ℝ) 3)
    exact (ContinuousOn.integrableOn_compact isCompact_Icc (by
      simp only [f,width,Pi.zero_apply,Fin.prod_univ_one]
      fun_prop)).mono_set Ico_subset_Icc_self

theorem edges (x : ℝ) (i : Fin 1) :
    f |x| i + m x i = min 1 (2+x) ∧ f |x| i - m x i = min 1 (2-x) := by
  simp only [f,width,m]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, max_eq_right (by linarith : -x-1 ≤ 0),min_eq_left (by linarith : 1 ≤ 2+x)]
    rcases le_total x 1 with h|h
    · rw [max_eq_right (by linarith : x-1 ≤ 0), min_eq_left (by linarith : 1 ≤ 2-x)]
      constructor <;> ring
    · rw [max_eq_left (by linarith : 0 ≤ x-1), min_eq_right (by linarith : 2-x ≤ 1)]
      constructor <;> ring
  · rw [abs_of_nonpos hx, max_eq_right (by linarith : x-1 ≤ 0),min_eq_left (by linarith : 1 ≤ 2-x)]
    rcases le_total (-x) 1 with h|h
    · rw [max_eq_right (by linarith : -x-1 ≤ 0), min_eq_left (by linarith : 1 ≤ 2+x)]
      constructor <;> ring
    · rw [max_eq_left (by linarith : 0 ≤ -x-1), min_eq_right (by linarith : 2+x ≤ 1)]
      constructor <;> ring

theorem compatible : Compatible L f m := by
  refine ⟨fun x _ => ?_,fun i => ?_⟩
  · funext i
    simp only [m,neg_neg,Pi.neg_apply]
    ring
  · rw [L,MovingLaw.axis_eq]
    constructor
    · refine ⟨convex_Ioo _ _,?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul,(edges _ i).1]
      refine le_min ?_ ?_
      · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2+x)) ha,
          mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2+y)) hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2+x)) ha,
          mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2+y)) hb,hab]
    · refine ⟨convex_Ioo _ _,?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul,(edges _ i).2]
      refine le_min ?_ ?_
      · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2-x)) ha,
          mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2-y)) hb,hab]
      · nlinarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2-x)) ha,
          mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2-y)) hb,hab]

theorem controlled : Controlled 1 L f m := by
  intro i
  let S := L.axis ∩ Ioi 0
  have hc : Convex ℝ S := (convex_Ico _ _).inter (convex_Ioi _)
  have hsub : S ⊆ {x : ℝ | |x| ∈ L.axis} := fun x hx => by
    change |x| ∈ L.axis
    rw [abs_of_pos hx.2]; exact hx.1
  constructor
  · apply ((compatible.2 i).1.subset hsub hc).congr
    exact fun x hx => by simp only [one_mul,abs_of_pos hx.2]
  · apply ((compatible.2 i).2.subset hsub hc).congr
    exact fun x hx => by simp only [one_mul,abs_of_pos hx.2]

def frame : Vec (1+1) ≃ₗ[ℝ] Vec (1+1) where
  toFun z := ![2*z 0+z 1,z 1]
  invFun z := ![(z 0-z 1)/2,z 1]
  map_add' z w := by ext i; fin_cases i <;> simp; ring
  map_smul' a z := by ext i; fin_cases i <;> simp; ring
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp; ring

def P := frame '' cube (1+1)

theorem parallelogram (z : Vec (1+1)) :
    z ∈ P ↔ |z 1| ≤ 1 ∧ |z 0 - z 1| ≤ 2 := by
  change z ∈ frame.toEquiv '' cube (1+1) ↔ _
  rw [Set.mem_image_equiv]
  simp [cube,Fin.forall_fin_two,frame,abs_div,div_le_iff₀,and_comm]

theorem zero : G Z = 0 := by
  have he : movingSet L f m =ᵐ[volume] P := by
    filter_upwards [Parallel.ae_off_ends 1 3] with z hz
    rw [parallelogram]
    change (|head z| ∈ Ico 0 3 ∧ ∀ i : Fin 1, |rest z i - m (head z) i| ≤ f |head z| i) ↔ _
    rw [Fin.forall_fin_one,mem_Ico,and_iff_right (abs_nonneg _),abs_le,abs_le,abs_le]
    change |z 0| ≠ 3 at hz
    simp only [head,rest,Fin.succ_zero_eq_one]
    rw [abs_lt]
    constructor
    · rintro ⟨_,hl,hu⟩
      have h₁ := (edges (z 0) 0).1
      have h₂ := (edges (z 0) 0).2
      constructor <;> constructor <;> linarith [min_le_left (1:ℝ) (2+z 0),
        min_le_right (1:ℝ) (2+z 0),min_le_left (1:ℝ) (2-z 0),min_le_right (1:ℝ) (2-z 0)]
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩
      have hx := (show |z 0| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩).lt_of_ne hz
      have hm := le_min hb (by linarith : z 1 ≤ 2+z 0)
      have hn := le_min (by linarith : -z 1 ≤ 1) (by linarith : -z 1 ≤ 2-z 0)
      rw [← (edges (z 0) 0).1] at hm
      rw [← (edges (z 0) 0).2] at hn
      exact ⟨abs_lt.mp hx,by linarith,by linarith⟩
  have hraw : (movingSet L f m).indicator (fun z => exp (-(0:ℝ→ℝ) |head z|)) =ᵐ[volume]
      P.indicator (fun z => exp (-(0:ℝ→ℝ) |head z|)) := by
    filter_upwards [he] with z hz
    simp only [indicator,hz]
  have hw : Z =ᵐ[volume] weighted P 0 := by
    filter_upwards [hraw] with z hz
    rw [Z,weighted,weighted,Fibers.normalize,Fibers.normalize,hz,integral_congr_ae hraw]
  have hb : IsCompact P := (Sums.cube_compact _).image frame.toContinuousLinearEquiv.continuous
  rw [weighted_zero hb] at hw
  have hfin := (box_stability.choose_spec.choose_spec.2.2 _ _ _ _ _ data compatible).1
  exact (Parallel.finite_congr hfin (fun x => by
    unfold Fibers.uniform; exact indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x)
    hw.symm).2.symm.trans (Sums.G_centeredBox ⟨frame,rfl⟩)

end Fibers.Threshold
