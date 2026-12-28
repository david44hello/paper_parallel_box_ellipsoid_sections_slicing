-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Results
public import Fibers.VolumeLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open LogConcaveEntropy278 (Affine.cov isotropicConstant gap_uniform)
namespace Fibers

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

theorem isotropic_gap (h : Body K) :
    0 < isotropic K ∧ G (uniform K) =
      -2 * ((n+1 : ℕ) : ℝ) * log (sqrt 12 * isotropic K) := by
  have hd := (Volume.uniform_finite h).2.2.det_pos
  have hv := Sums.body_volume_pos h
  refine ⟨Real.rpow_pos_of_pos (div_pos hd (sq_pos_of_pos hv)) _,?_⟩
  have hg := gap_uniform h.1.measurableSet hv hd
  rw [Fintype.card_fin] at hg
  exact hg

theorem weighted_zero (h : IsCompact K) : weighted K 0 = uniform K := by
  have hI : (∫ x, K.indicator (fun _ => (1:ℝ)) x) = volume.real K := by
    rw [integral_indicator_const _ h.measurableSet,smul_eq_mul,mul_one]
  funext x
  simp only [weighted,Fibers.normalize,Pi.zero_apply,neg_zero,exp_zero,hI,uniform]
  by_cases hx : x ∈ K <;> simp [hx]

theorem Axial.zero_weight (h : Axial K b V) : Axial K b 0 :=
  ⟨h.dimension,h.pos,h.body,h.symmetric,h.projection,
    convexOn_const _ (convex_Ico _ _),fun _ _ _ _ _ => le_rfl⟩

/-- Uniform-law form of Corollary 4.3. -/
theorem isotropic_box (hk : Axial K b V) (hs : ∃ c v : Vec n,
    ∀ᵐ x ∂volume.restrict (Ioo (-b) b),
      TranslateOf (cube n) (sectionAt K x) (c + x • v)) :
    isotropic K ≤ 1 / sqrt 12 ∧ (isotropic K = 1 / sqrt 12 ↔ CenteredBox K) := by
  obtain ⟨_,hg,he⟩ := parallel_sections _ _ _ _ hk.zero_weight hs
  obtain ⟨hp,hi⟩ := isotropic_gap hk.body
  rw [weighted_zero hk.body.1,hi] at hg he
  have hr : 0 < sqrt 12 := by positivity
  have ha : -2 * ((n+1 : ℕ) : ℝ) < 0 := by simp; positivity
  have hl : log (sqrt 12 * isotropic K) ≤ 0 := nonpos_of_mul_nonneg_right hg ha
  have ht : sqrt 12 * isotropic K ≤ 1 := (log_nonpos_iff (mul_pos hr hp).le).mp hl
  refine ⟨(le_div_iff₀' hr).mpr ht,?_⟩
  rw [eq_div_iff_mul_eq hr.ne',mul_comm,← Real.log_injOn_pos.eq_iff
    (show sqrt 12 * isotropic K ∈ Ioi (0:ℝ) from mul_pos hr hp)
    (show (1:ℝ) ∈ Ioi (0:ℝ) from zero_lt_one),Real.log_one]
  simpa only [mul_eq_zero,ha.ne, false_or, Pi.zero_apply,forall_const,implies_true,true_and] using he

def cylinder (d : ℕ) : Set (Vec (d+1)) :=
  Parallel.pack d '' (Icc (-1:ℝ) 1 ×ˢ ball d)

theorem cylinder_mem (x : Vec (n+1)) :
    x ∈ cylinder n ↔ head x ∈ Icc (-1:ℝ) 1 ∧ rest x ∈ ball n := by
  change x ∈ (Parallel.pack n) '' (Icc (-1:ℝ) 1 ×ˢ ball n) ↔ (Parallel.pack n).symm x ∈ Icc (-1:ℝ) 1 ×ˢ ball n
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [LinearEquiv.symm_apply_apply]
  · exact fun h => ⟨_,h,LinearEquiv.apply_symm_apply _ _⟩

theorem cylinder_axial (hn : 0 < n) : Axial (cylinder n) 1 0 := by
  have hb : Convex ℝ (ball n) := by
    rw [Ellipsoid.ball_eq]
    exact (convex_closedBall _ _).linear_preimage
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toLinearEquiv.toLinearMap
  have hz : (0 : Vec n) ∈ interior (ball n) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hc : Continuous (fun x : Vec n => ∑ i, x i ^ 2) := by fun_prop
    exact Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
      (show (0 : Vec n) ∈ {x : Vec n | ∑ i, x i ^ 2 < 1} by simp)) fun _ h => le_of_lt h
  have hi : (interior (Icc (-1:ℝ) 1 ×ˢ ball n)).Nonempty := by
    rw [interior_prod_eq,interior_Icc]
    exact ⟨(0,0),by exact ⟨by norm_num,hz⟩⟩
  refine ⟨hn,one_pos,⟨(isCompact_Icc.prod (Ellipsoid.compact_ball n)).image
    (Parallel.pack n).toContinuousLinearEquiv.continuous, ((convex_Icc _ _).prod hb).linear_image
      (Parallel.pack n).toLinearMap, (hi.image _).mono
      ((Parallel.pack n).toContinuousLinearEquiv.toHomeomorph.isOpenMap.image_interior_subset _)⟩,?_,?_,
    convexOn_const _ (convex_Ico _ _),fun _ _ _ _ _ => le_rfl⟩
  · intro x
    simp only [cylinder_mem,head,rest,Pi.neg_apply,ball,mem_ofPred_eq,neg_sq,mem_Icc]
    constructor <;> rintro ⟨⟨ha,hb'⟩,hc⟩ <;> exact ⟨⟨by linarith,by linarith⟩,hc⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ((cylinder_mem y).mp hy).1
    · intro hx
      refine ⟨Fin.cons x (0 : Vec n),(cylinder_mem _).mpr ?_,by simp [head]⟩
      simpa [head,rest] using And.intro hx (interior_subset hz)

theorem cylinder_gap (hn : 0 < n) :
    G (uniform (cylinder n)) = G (uniform (ball n)) := by
  have hk := cylinder_axial hn
  have hs (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : sectionAt (cylinder n) x = ball n := by
    ext y
    change (Fin.cons x y : Vec (n+1)) ∈ cylinder n ↔ _
    simp [cylinder_mem,head,hx.1.le,hx.2.le]
  rw [← weighted_zero hk.body.1]
  refine (Ellipsoid.prop44 n _ 1 _ hk 0 0 (fun x hx => ?_)).2.2.2.mpr
    ⟨fun _ _ => rfl, Or.inl fun x hx => ?_⟩
  · exact ⟨LinearEquiv.refl ℝ _,by simp [hs x hx]⟩
  · simp [hs x hx,hs 0 (by norm_num)]

/-- The ball reference in Proposition 4.4 gives a comparison in the
same ambient dimension with the cylinder over the unit ball. -/
theorem isotropic_ellipsoid (hk : Axial K b V) {c v : Vec n}
    (hs : ∀ x ∈ Ioo (-b) b, TranslateOf (ball n) (sectionAt K x) (c + x • v)) :
    isotropic K ≤ isotropic (cylinder n) := by
  obtain ⟨hp,hi⟩ := isotropic_gap hk.body
  obtain ⟨hq,hj⟩ := isotropic_gap (cylinder_axial hk.dimension).body
  have hg := (Ellipsoid.prop44 n K b 0 hk.zero_weight c v hs).2.1
  rw [weighted_zero hk.body.1,← cylinder_gap hk.dimension,hi,hj] at hg
  have hr : 0 < sqrt 12 := by positivity
  have hneg : -2 * ((n+1 : ℕ) : ℝ) < 0 := by simp; positivity
  exact (mul_le_mul_iff_right₀ hr).mp ((Real.log_le_log_iff (mul_pos hr hp) (mul_pos hr hq)).mp
    (le_of_not_gt fun h => (mul_lt_mul_of_neg_left h hneg).not_ge hg))

end Fibers
