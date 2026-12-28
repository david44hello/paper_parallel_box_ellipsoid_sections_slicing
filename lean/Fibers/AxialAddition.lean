-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Closed

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Fibers.AxialAddition
open Ellipsoid Sums

variable {n : ℕ} {b s : ℝ} {K : Set (Vec (n+1))}

/-- Clipping the argument preserves concavity for decreasing profiles. -/
theorem clipped {r : ℝ → ℝ} (hb : 0 < b) (_hs : 0 ≤ s)
    (hc : ConcaveOn ℝ (Ico 0 b) r) (ha : AntitoneOn r (Ico 0 b)) :
    ConcaveOn ℝ (Ico 0 (b+s)) (fun x => r (max (x-s) 0)) ∧
      AntitoneOn (fun x => r (max (x-s) 0)) (Ico 0 (b+s)) := by
  have hmem (x) (hx : x ∈ Ico 0 (b+s)) : max (x-s) 0 ∈ Ico 0 b :=
    ⟨le_max_right _ _,max_lt (by linarith [hx.2]) hb⟩
  refine ⟨⟨convex_Ico _ _,?_⟩,fun _ hx _ hy hxy =>
    ha (hmem _ hx) (hmem _ hy) (max_le_max (sub_le_sub hxy (le_refl s)) le_rfl)⟩
  intro x hx y hy a d h₁ h₂ h
  refine (hc.2 (hmem _ hx) (hmem _ hy) h₁ h₂ h).trans
    (ha (hmem _ (convex_Ico _ _ hx hy h₁ h₂ h))
      (hc.1 (hmem _ hx) (hmem _ hy) h₁ h₂ h) ?_)
  simp only [smul_eq_mul]
  refine max_le ?_ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (x-s) (0:ℝ)) h₁,
    mul_le_mul_of_nonneg_left (le_max_left (y-s) (0:ℝ)) h₂,congrArg (fun t => t*s) h]

/-- An interior description suffices even if a chord reaches an end face. -/
theorem nested {A : ℝ → Frame n} (hk : Axial K b 0) (h : Sliced K b A)
    {x t : ℝ} {y : Vec n} (hy : y ∈ sectionAt K t) (hx : |x| ≤ |t|) :
    y ∈ sectionAt K x := by
  have hreflect : ∀ z ∈ K, (Fin.cons (-head z) (rest z) : Vec (n+1)) ∈ K := by
    let R := fun z : Vec (n+1) => (Fin.cons (-head z) (rest z) : Vec (n+1))
    have hr : Continuous R := by
      apply continuous_pi
      intro i
      cases i using Fin.cases <;> simp [R,head,rest] <;> fun_prop
    have hz : (0 : Vec (n+1)) ∈ K := by
      have h0 : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩
      have hmem : (0 : Vec n) ∈ sectionAt K 0 := by
        rw [h 0 h0,in_disk,map_zero]
        simp [mem_ball]
      rw [← cons_head_rest (0 : Vec (n+1))]
      exact hmem
    have hs : K ⊆ R ⁻¹' K := by
      refine Parallel.slab_subset hk.pos hk.body.2.1 hz (hk.body.1.isClosed.preimage hr)
        (fun _ => Parallel.head_bound hk) ?_
      intro z hz' hmem
      change rest z ∈ sectionAt K (-head z)
      have ht : rest z ∈ sectionAt K (head z) := by
        change (Fin.cons (head z) (rest z) : Vec (n+1)) ∈ K
        rwa [cons_head_rest]
      rw [h _ (abs_lt.mp hz')] at ht
      rwa [h _ (abs_lt.mp (by rwa [abs_neg])),abs_neg]
    exact fun _ hz' => hs hz'
  have hh : y ∈ sectionAt K (-t) := by
    change (Fin.cons (-t) y : Vec (n+1)) ∈ K
    simpa only [head_cons,rest_cons] using hreflect (Fin.cons t y) hy
  have hseg : ∀ u v : ℝ, y ∈ sectionAt K u → y ∈ sectionAt K v →
      x ∈ segment ℝ u v → y ∈ sectionAt K x := by
    rintro u v hu hv ⟨a,d,ha,hd,had,rfl⟩
    have hz := hk.body.2.1 (show (Fin.cons u y : Vec (n+1)) ∈ K from hu)
      (show (Fin.cons v y : Vec (n+1)) ∈ K from hv) ha hd had
    have he : (Fin.cons (a • u + d • v) y : Vec (n+1)) =
        a • Fin.cons u y + d • Fin.cons v y := by
      funext i
      cases i using Fin.cases <;> simp [← add_mul,had]
    change Fin.cons _ _ ∈ K
    rwa [he]
  rcases le_total 0 t with ht | ht
  · refine hseg _ _ hh hy ?_
    rwa [segment_eq_Icc (by linarith : -t ≤ t),mem_Icc,← abs_le,← abs_of_nonneg ht]
  · refine hseg _ _ hy hh ?_
    rw [abs_of_nonpos ht] at hx
    simpa [segment_eq_Icc (by linarith : t ≤ -t),abs_le] using hx

theorem choose_axis (x : ℝ) (hs : 0 ≤ s) :
    ∃ t : ℝ, |x-t| ≤ s ∧ |t| = max (|x|-s) 0 := by
  by_cases h : |x| ≤ s
  · exact ⟨0,by simpa using h,by rw [abs_zero,max_eq_right (sub_nonpos.mpr h)]⟩
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    exact ⟨x-s,by rw [sub_sub_cancel,abs_of_nonneg hs],abs_of_nonneg (by linarith)⟩
  · rw [abs_of_nonpos hx] at h ⊢
    exact ⟨x+s,by simp [abs_of_nonneg hs],by rw [abs_of_nonpos (by linarith : x+s ≤ 0)]; ring⟩

theorem enlarged {A : ℝ → Frame n} (hk : Axial K b 0) (h : Sliced K b A) (hs : 0 ≤ s) :
    Axial (segmentAdd K (axialUnit n) s) (b+s) 0 ∧
      Sliced (segmentAdd K (axialUnit n) s) (b+s) (fun u => A (max (u-s) 0)) := by
  have hb := hk.pos
  have hp : head '' segmentAdd K (axialUnit n) s = Icc (-(b+s)) (b+s) := by
    ext x
    rw [mem_Icc,← abs_le]
    constructor
    · rintro ⟨_,⟨w,hw,t,ht,rfl⟩,rfl⟩
      rw [shift_cons,head_cons]
      exact (abs_add_le _ _).trans (add_le_add (Parallel.head_bound hk hw) ht)
    · intro hx
      obtain ⟨t,hxt,ht⟩ := choose_axis x hs
      have hi : t ∈ head '' K := by
        rw [hk.projection,mem_Icc,← abs_le,ht]
        exact max_le (by linarith) hb.le
      obtain ⟨z,hz,rfl⟩ := hi
      exact ⟨_,⟨z,hz,x-head z,hxt,rfl⟩,by rw [shift_cons,head_cons,add_sub_cancel]⟩
  refine ⟨axial_of_projection hk.dimension (segmentAdd_body hk.body _ hs)
    (segmentAdd_symm hk.symmetric _ _) hp,?_⟩
  intro x hx
  obtain ⟨t,hxt,ht⟩ := choose_axis x hs
  have hi : |t| < b := by rw [ht]; exact max_lt (by linarith [abs_lt.mpr hx]) hb
  dsimp only
  rw [← ht,← h _ (abs_lt.mp hi)]
  ext y
  change (Fin.cons x y : Vec (n+1)) ∈ segmentAdd K (axialUnit n) s ↔ _
  rw [show segmentAdd K (axialUnit n) s = Fibers.enlarge K s from Set.ext fun _ => mem_enlarge.symm]
  constructor
  · rintro ⟨w,hw,hr,hxw⟩
    rw [head_cons] at hxw
    rw [rest_cons] at hr
    rw [hr]
    refine nested hk h (t := head w) ?_ ?_
    · change Fin.cons _ _ ∈ K
      rwa [cons_head_rest]
    · rw [ht]
      exact max_le (by linarith [abs_sub_abs_le_abs_sub x (head w)]) (abs_nonneg _)
  · intro hy
    exact ⟨Fin.cons t y,hy,by simp,by simpa using hxt⟩

theorem ready {A : ℝ → Frame n} (hk : Axial K b 0) (h : Sliced K b A) :
    TreeSum.Ready {axialUnit n} K := by
  refine ⟨hk.body,hk.symmetric,fun L hL => ?_⟩
  have he : ∃ b : ℝ, ∃ A : ℝ → Frame n, Axial L b 0 ∧ Sliced L b A := by
    induction hL with
    | start => exact ⟨_,_,hk,h⟩
    | next _ hu ht ih =>
      obtain ⟨_,_,hb,ha⟩ := ih
      rw [mem_singleton_iff.mp hu]
      exact ⟨_,_,enlarged hb ha ht⟩
  obtain ⟨c,P,hc,hP⟩ := he
  have hz : ∀ x ∈ Ioo (-c) c, TranslateOf (ball n) (sectionAt L x) (0 + x • (0 : Vec n)) := by
    intro x hx
    exact ⟨P |x|,by simpa [disk] using hP x hx⟩
  by_cases hn : n = 1
  · subst n
    have hbox := parallel_sections 1 L c 0 hc
      ⟨0,0,ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ball_one ▸ hz x hx⟩
    simpa only [Sharp,weighted_zero hc.body.1,Pi.zero_apply,implies_true,forall_const,true_and]
      using hbox.2
  have hp := Ellipsoid.prop44 n L c 0 hc 0 0 hz
  have hpos := (hp.2.2.1 (by have := hc.dimension; omega)).trans_le hp.2.1
  rw [weighted_zero hc.body.1] at hpos
  exact ⟨hpos.le,fun hzero => (hpos.ne' hzero).elim,G_centeredBox⟩

end Fibers.AxialAddition
