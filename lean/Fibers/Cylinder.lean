-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Isotropic

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

theorem cylinder_unit (d : ℕ) : cylinder d = unitCylinder d := by
  ext x
  simp only [cylinder_mem,unitCylinder,mem_ofPred_eq,mem_Icc,abs_le]

theorem ball_one : ball 1 = cube 1 := by
  ext x
  simp only [ball,cube,mem_ofPred_eq,Fin.sum_univ_one,Fin.forall_fin_one]
  constructor
  · intro h
    nlinarith [sq_abs (x 0)]
  · intro h
    nlinarith [sq_abs (x 0),abs_nonneg (x 0)]

theorem cylinder_one : cylinder 1 = cube (1+1) := by
  ext x
  rw [cylinder_unit,unitCylinder,mem_ofPred_eq,ball_one]
  constructor
  · rintro ⟨h,g⟩ i
    cases i using Fin.cases
    · exact h
    · exact g _
  · exact fun h => ⟨h 0,fun i => h i.succ⟩

theorem isotropic_equal {D : Set (Vec (n+1))} (h : Body K) (h' : Body D) :
    isotropic K = isotropic D ↔ G (uniform K) = G (uniform D) := by
  obtain ⟨hp,hi⟩ := isotropic_gap h
  obtain ⟨hq,hj⟩ := isotropic_gap h'
  rw [hi,hj,mul_right_inj' (by simp; positivity : -2 * ((n+1 : ℕ) : ℝ) ≠ 0)]
  have hr : 0 < sqrt 12 := by positivity
  rw [Real.log_injOn_pos.eq_iff (show sqrt 12 * isotropic K ∈ Ioi (0:ℝ) from mul_pos hr hp)
    (show sqrt 12 * isotropic D ∈ Ioi (0:ℝ) from mul_pos hr hq),mul_right_inj' hr.ne']

theorem cylinder_strict (hn : 2 ≤ n) : isotropic (cylinder n) < 1 / sqrt 12 := by
  have hn' : 0 < n := by omega
  obtain ⟨hp,hi⟩ := isotropic_gap (cylinder_axial hn').body
  have hg := Ball.ballGap_pos hn
  rw [← Ellipsoid.ball_gap hn',← cylinder_gap hn',hi] at hg
  have hr : 0 < sqrt 12 := by positivity
  have ha : -2 * ((n+1 : ℕ) : ℝ) < 0 := by simp; positivity
  have hl : log (sqrt 12 * isotropic (cylinder n)) < 0 := neg_of_mul_pos_right hg ha.le
  exact (lt_div_iff₀' hr).mpr ((Real.log_neg_iff (mul_pos hr hp)).mp hl)

theorem cylinder_form (hk : Axial K b V) {v : Vec n}
    (A : Ellipsoid.Frame n) (hA : sectionAt K 0 = A '' ball n)
    (h : ∀ x ∈ Ioo (-b) b, sectionAt K x = (fun y => x • v + y) '' sectionAt K 0) :
    ∃ T : Ellipsoid.Frame (n+1), K = T '' cylinder n := by
  let B := LinearEquiv.smulOfNeZero ℝ ℝ b hk.pos.ne'
  let T := ((Parallel.pack n).symm.trans ((B.prodCongr A).trans (Parallel.pack n))).trans
    (Ellipsoid.shear v)
  have ht (z : Vec (n+1)) : T z =
      Fin.cons (b * head z) ((b * head z) • v + A (rest z)) := by
    change Ellipsoid.shear v (Fin.cons (b * head z) (A (rest z))) = _
    rw [Ellipsoid.shear_cons]
  have ht' (z : Vec (n+1)) : head (T z) = b * head z := by simp [ht,head]
  let D := T ⁻¹' K
  have hD : Convex ℝ D := hk.body.2.1.linear_preimage T.toLinearMap
  have hc : IsClosed D := hk.body.1.isClosed.preimage T.toContinuousLinearEquiv.continuous
  have hslab (z) (hz : z ∈ D) : |head z| ≤ 1 := by
    have hg := Parallel.head_bound hk (show T z ∈ K from hz)
    rw [ht',abs_mul,abs_of_pos hk.pos] at hg
    exact (mul_le_mul_iff_right₀ hk.pos).mp (by rwa [mul_one])
  have hcyl := cylinder_axial hk.dimension
  have hmem (z) (hz : |head z| < 1) : z ∈ D ↔ z ∈ cylinder n := by
    have hx : b * head z ∈ Ioo (-b) b := by
      rw [mem_Ioo,← abs_lt,abs_mul, abs_of_pos hk.pos]
      exact mul_lt_of_lt_one_right hk.pos hz
    rw [show D = T ⁻¹' K from rfl,mem_preimage,ht,cylinder_mem,
        and_iff_right (show head z ∈ Icc (-1:ℝ) 1 from abs_le.mp hz.le)]
    change ((b * head z) • v + A (rest z)) ∈ sectionAt K (b * head z) ↔ _
    rw [h _ hx,hA]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
      rwa [← A.injective (add_left_cancel he)]
    · exact fun hy => ⟨_,⟨_,hy,rfl⟩,rfl⟩
  have hz : (0 : Vec (n+1)) ∈ cylinder n := by simp [cylinder_unit,unitCylinder,head,rest,ball]
  have h0 := (hmem 0 (by simp [head])).mpr hz
  have he : D = cylinder n := Set.Subset.antisymm
    (Parallel.slab_subset one_pos hD h0 hcyl.body.1.isClosed hslab (fun z hz => (hmem z hz).mp))
    (Parallel.slab_subset one_pos hcyl.body.2.1 hz hc (fun _ => Parallel.head_bound hcyl)
      (fun z hz => (hmem z hz).mpr))
  exact ⟨T,by rw [← he,show D = T ⁻¹' K from rfl,image_preimage_eq _ T.surjective]⟩

theorem ellipsoid_rigidity (hk : Axial K b V) {c v : Vec n}
    (hs : ∀ x ∈ Ioo (-b) b, TranslateOf (ball n) (sectionAt K x) (c + x • v)) :
    isotropic K = isotropic (cylinder n) ↔
      ∃ T : Ellipsoid.Frame (n+1), K = T '' cylinder n := by
  have hcyl := cylinder_axial hk.dimension
  rw [isotropic_equal hk.body hcyl.body]
  constructor
  · intro he
    by_cases hn : n = 1
    · subst n
      rw [cylinder_one] at he ⊢
      have hb : ∃ c v : Vec 1, ∀ᵐ x ∂volume.restrict (Ioo (-b) b),
          TranslateOf (cube 1) (sectionAt K x) (c + x • v) :=
        ⟨c,v,ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ball_one ▸ hs x hx⟩
      have hg := (parallel_sections _ _ _ _ hk.zero_weight hb).2.2
      rw [weighted_zero hk.body.1] at hg
      have hz := Parallel.centered_zero (cylinder_axial (n:=1) one_pos) (fun _ _ => rfl)
        (by rw [cylinder_one]; exact ⟨LinearEquiv.refl ℝ _,Set.image_id _ |>.symm⟩)
      rw [weighted_zero hcyl.body.1,cylinder_one] at hz
      exact (hg.mp (he.trans hz)).2
    have hg := (Ellipsoid.prop44 _ _ _ _ hk.zero_weight c v hs).2.2.2
    rw [weighted_zero hk.body.1,← cylinder_gap hk.dimension] at hg
    have hf := (hg.mp he).2.resolve_right fun hh => hn hh.1
    have h0 := hs 0 ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩
    rw [zero_smul,add_zero] at h0
    obtain rfl := Ellipsoid.center_zero hk.symmetric c h0
    obtain ⟨A,hA⟩ := h0
    exact cylinder_form hk A (by simpa using hA) hf
  · rintro ⟨T,rfl⟩
    exact Sums.G_image T hcyl.body.1 (Sums.body_volume_pos hcyl.body) hcyl.symmetric

end Fibers
