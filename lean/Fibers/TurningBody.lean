-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.TurningMatrix
public import Fibers.Main

@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open scoped Matrix Topology
namespace Fibers.Turning
open Ellipsoid

/-- Intersection of the inequalities for the support functions of the sections. -/
def body : Set (Vec (2+1)) :=
  {z | |head z| ≤ 1 ∧ ∀ u : Vec 2, (u ⬝ᵥ rest z)^2 ≤ q |head z| u}

theorem support_iff (P : Frame 2) (y : Vec 2) :
    y ∈ disk P ↔ ∀ u, (u ⬝ᵥ y)^2 ≤ u ⬝ᵥ (shape P *ᵥ u) := by
  constructor
  · intro hy u
    have hp : u ⬝ᵥ y ≤ supp P u := (support P u).2 ⟨y,hy,rfl⟩
    have hn : u ⬝ᵥ -y ≤ supp P u := (support P u).2 ⟨-y,(neg_disk P y).mpr hy,rfl⟩
    rw [dotProduct_neg] at hn
    rw [← supp_sq]
    exact sq_le_sq.mpr ((abs_le.mpr ⟨neg_le.mp hn,hp⟩).trans (le_abs_self _))
  · intro h
    rw [disk_iff]
    have h' := h ((shape P)⁻¹ *ᵥ y)
    rw [mulVec_mulVec,mul_nonsing_inv _ (shape_pos P).det_pos.ne'.isUnit,one_mulVec,
      dotProduct_comm] at h'
    nlinarith

theorem sections {x : ℝ} (hx : |x| ≤ 1) :
    ∃ P : Frame 2, shape P = M |x| ∧ sectionAt body x = disk P := by
  obtain ⟨P,hp⟩ := frame ⟨abs_nonneg _,hx⟩
  refine ⟨P,hp,?_⟩
  ext y
  change (Fin.cons x y : Vec (2+1)) ∈ body ↔ _
  simp only [body,mem_ofPred_eq,Sums.head_cons,Sums.rest_cons,hx,true_and,support_iff,hp,q]

theorem lower_inclusion (z : Vec (2+1)) (ht : |head z| ≤ 1)
    (hy : rest z ⬝ᵥ rest z ≤ 3/8) : z ∈ body := by
  refine ⟨ht,fun u => ?_⟩
  apply le_trans _ (lower u ⟨abs_nonneg _,ht⟩)
  have hh : (u ⬝ᵥ rest z)^2 ≤ (rest z ⬝ᵥ rest z) * (u ⬝ᵥ u) := by
    simp only [dotProduct,Fin.sum_univ_two]
    nlinarith only [sq_nonneg (u 0 * rest z 1 - u 1 * rest z 0)]
  exact hh.trans (mul_le_mul_of_nonneg_right hy (dot_nn u))

theorem upper_inclusion : body ⊆ cylinder 2 := by
  intro z hz
  rw [cylinder_unit]
  refine ⟨hz.1,(mem_ball _).mpr ?_⟩
  have h := (hz.2 (rest z)).trans (antitone _ (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _))
  change _ ≤ q 0 _ at h
  rw [q,zero,one_mulVec] at h
  nlinarith

theorem closed : IsClosed body := by
  have hp : Continuous (fun z : Vec (2+1) => |head z|) := by unfold head; fun_prop
  have hc (u : Vec 2) : Continuous (fun z : Vec (2+1) => u ⬝ᵥ rest z) := by
    simp only [dotProduct,Fin.sum_univ_two,rest]
    fun_prop
  have hq (u : Vec 2) : Continuous (fun z : Vec (2+1) => q |head z| u) := by
    simp only [form]
    fun_prop
  change IsClosed ({z : Vec (2+1) | |head z| ≤ 1} ∩
    {z | ∀ u : Vec 2, (u ⬝ᵥ rest z)^2 ≤ q |head z| u})
  apply IsClosed.inter (isClosed_le hp continuous_const)
  rw [ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le ((hc u).pow 2) (hq u)

theorem convex : Convex ℝ body := by
  intro x hx y hy a b ha hb hab
  constructor
  · change |a*head x+b*head y| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha hx.1) (mul_le_of_le_one_right hb hy.1)).trans_eq hab
  · intro u
    have hq := (concave u).2 (mem_univ (head x)) (mem_univ (head y)) ha hb hab
    have hs (X Y : ℝ) : (a*X+b*Y)^2 ≤ a*X^2+b*Y^2 := by
      nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X-Y)),
        congrArg (fun c => c*(a*X^2+b*Y^2)) hab]
    change (u ⬝ᵥ (a • rest x + b • rest y))^2 ≤ _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    exact (hs _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left (hx.2 u) ha)
      (mul_le_mul_of_nonneg_left (hy.2 u) hb)).trans hq)

theorem axial : Axial body 1 0 := by
  have hpos : (interior body).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hp : Continuous (fun z : Vec (2+1) => |head z|) := by unfold head; fun_prop
    have hc : Continuous (fun z : Vec (2+1) => rest z ⬝ᵥ rest z) := by
      simp only [dotProduct,Fin.sum_univ_two,rest]
      fun_prop
    filter_upwards [(isOpen_lt hp continuous_const).mem_nhds (show (0 : Vec (2+1)) ∈
      {z | |head z| < 1} by simp [head]),(isOpen_lt hc continuous_const).mem_nhds
      (show (0 : Vec (2+1)) ∈ {z | rest z ⬝ᵥ rest z < 3/8} by norm_num [rest,dotProduct])]
      with z hz hz'
    exact lower_inclusion z (le_of_lt hz) (le_of_lt hz')
  refine axial_of_projection (by decide)
    ⟨(cylinder_axial (by decide : 0 < 2)).body.1.of_isClosed_subset closed upper_inclusion,
      convex,hpos⟩ ?_ ?_
  · intro z
    change _ ↔ |-(head z)| ≤ 1 ∧ ∀ u : Vec 2, (u ⬝ᵥ -(rest z))^2 ≤ q |-(head z)| u
    simp only [abs_neg,dotProduct_neg,neg_sq]
    rfl
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact abs_le.mp hz.1
    · intro hx
      exact ⟨Fin.cons x (0 : Vec 2),lower_inclusion _ (abs_le.mpr hx) (by norm_num),rfl⟩

theorem example_bound : isotropic body ≤ isotropic (unitCylinder 2) := by
  refine (slicing_ellipsoid _ axial.dimension body 1 axial.body axial.symmetric axial.projection
    ⟨0,0,fun x hx => ?_⟩).1
  obtain ⟨P,_,he⟩ := sections (abs_lt.mpr hx).le
  exact ⟨P,by simpa [disk] using he⟩

end Fibers.Turning
