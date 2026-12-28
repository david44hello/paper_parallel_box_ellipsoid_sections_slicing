-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeGeometry
public import Fibers.EllipsoidProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock

def profile (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) : Profile n where
  L := .finite b
  h := fun t => Real.exp (-V t) * width K t ^ n
  V := V
  M := fun t => (width K t)^2 • (1 : Mat n)

def meanSquare (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) :=
  (profile K b V).avg 0 (fun t => width K t ^ 2)

/-- The determinant comparison in the volume application. -/
def Bound (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) : Prop :=
  ((12:ℝ) • meanC (profile K b V) (rho K)).det ≤ meanSquare K b V ^ n

theorem wp (hk : Axial K b V) {t : ℝ} (ht : t ∈ Ico 0 b) : 0 < width K t :=
  width_pos hk (Ellipsoid.half ht)

theorem width_ac (bm : BrunnMinkowski n) (hk : Axial K b V) :
    (Length.finite b).localAC (width K) := by
  have hc := (width_concave bm hk).subset (fun _ ht => Ellipsoid.half ht) (convex_Ico 0 b)
  have hm : MonotoneOn (-width K) (Ico 0 b) :=
    fun _ hs _ ht hst => neg_le_neg (decreasing bm hk hs ht hst)
  simpa only [neg_neg] using (convex_ac (L := .finite b) hc.neg hm).neg

theorem h_ac (bm : BrunnMinkowski n) (hk : Axial K b V) :
    (Length.finite b).localAC (profile K b V).h :=
  (convex_ac hk.weight.1 hk.weight.2).neg.exp.mul ((width_ac bm hk).pow n)

theorem h_pos (hk : Axial K b V) {x : ℝ} (hx : x ∈ Ico 0 b) :
    0 < (profile K b V).h x := mul_pos (Real.exp_pos _) (pow_pos (wp hk hx) _)

theorem h_le (bm : BrunnMinkowski n) (hk : Axial K b V) {t : ℝ} (ht : t ∈ Ico 0 b) :
    (profile K b V).h t ≤ (profile K b V).h 0 := by
  have ho : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl,hk.pos⟩
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hk.weight.2 ho ht ht.1)))
    (pow_le_pow_left₀ (wp hk ht).le (decreasing bm hk ho ht ht.1) _)
    (pow_pos (wp hk ht) _).le (Real.exp_pos _).le

theorem trace_scalar (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    ((profile K b V).M t).trace = width K t ^ 2 * n := by
  simp [profile, Matrix.trace_smul]

theorem regular (bm : BrunnMinkowski n) (hk : Axial K b V) : (profile K b V).Regular := by
  have hv := convex_ac hk.weight.1 hk.weight.2
  have hf := width_ac bm hk
  have hh := h_ac bm hk
  have hm (i j : Fin n) : (Length.finite b).localAC (fun t => (profile K b V).M t i j) :=
    (hf.pow 2).mul (Length.localAC.const ((1 : Mat n) i j))
  refine ⟨hk.dimension,⟨le_rfl,hk.pos⟩,fun _ ht => h_pos hk ht,
    fun _ ht => PosDef.one.smul (pow_pos (wp hk ht) _),hh,hv,hm,?_⟩
  have htr : ContinuousOn (fun x => ((profile K b V).M x).trace) (Ico 0 b) :=
    continuousOn_finsetSum _ fun i _ => (hm i i).continuousOn
  let C := width K 0 ^ n * (Real.exp (-V 0) * (2 + |V 0| + width K 0 ^ 2 * n))
  have hi : IntegrableOn (fun _ => C) (Ico 0 b) := integrableOn_const (by finiteness)
  refine hi.mono' ((hh.continuousOn.mul
    ((continuousOn_const.add hv.continuousOn.abs).add htr)).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have ho : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl,hk.pos⟩
  have hp := wp hk hx
  have hl := decreasing bm hk ho hx hx.1
  rw [trace_scalar]
  change ‖Real.exp (-V x) * width K x ^ n * (1 + |V x| + width K x ^ 2 * n)‖ ≤ C
  rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp _), mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hp.le hl _)
    (Ellipsoid.cost_le (hk.weight.2 ho hx hx.1) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hl 2) (by positivity)))
    (by positivity) (pow_pos (wp hk ho) _).le

theorem radius (hk : Axial K b V) (u : Vec n) {t : ℝ} (ht : t ∈ Ico 0 b) :
    (profile K b V).radius u t = width K t * (Real.sqrt (u ⬝ᵥ u))⁻¹ := by
  have hp := wp hk ht
  let : Invertible (width K t ^ 2) := invertibleOfNonzero (pow_ne_zero _ hp.ne')
  change (Real.sqrt (u ⬝ᵥ (((width K t)^2 • (1 : Mat n))⁻¹ *ᵥ u)))⁻¹ = _
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, show (1 : Mat n)⁻¹ = 1 by simp, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv,
    Real.sqrt_sq hp.le, mul_inv, inv_inv]

theorem radial (bm : BrunnMinkowski n) (hk : Axial K b V) : (profile K b V).Radial := by
  refine ⟨?_,hk.weight.1,hk.weight.2,?_,?_⟩
  · intro x hx
    have hp := wp hk hx
    simp only [profile, det_smul, Fintype.card_fin, det_one, mul_one]
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_pos hp n).le]
  · intro u _
    refine ⟨convex_Ico _ _, ?_⟩
    intro s hs t ht a d ha hd had
    rw [radius hk u hs, radius hk u ht, radius hk u (convex_Ico _ _ hs ht ha hd had)]
    simp only [smul_eq_mul, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right ((width_concave bm hk).2
      (Ellipsoid.half hs) (Ellipsoid.half ht) ha hd had) (by positivity)
  · intro u _ s hs t ht hst
    rw [radius hk u hs, radius hk u ht]
    exact mul_le_mul_of_nonneg_right (decreasing bm hk hs ht hst) (by positivity)

theorem avg_det (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) :
    ((profile K b V).A 0).det = meanSquare K b V ^ n := by
  have he : (profile K b V).A 0 = meanSquare K b V • (1 : Mat n) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Profile.A, meanSquare, profile]
    · simp [Profile.A, Profile.avg, profile, h]
  rw [he, det_smul, Fintype.card_fin, det_one, mul_one]

theorem square_pos (bm : BrunnMinkowski n) (hk : Axial K b V) :
    0 < meanSquare K b V := by
  have hr := regular bm hk
  apply Clock.avg_pos hr hr.interval (fun _ ht => pow_pos (wp hk ht) _)
  let i : Fin n := ⟨0,hk.dimension⟩
  simpa only [profile, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    using integrableOn_h_mul_entry hr i i

/-- A single exceptional taper cannot rescale every direction when n is at least two. -/
theorem rigid_width (hn : 2 ≤ n) (hk : Axial K b V)
    (hr : (profile K b V).Rigid) :
    (∀ t ∈ Ico 0 b, V t = V 0) ∧ (∀ t ∈ Ico 0 b, width K t = width K 0) := by
  obtain ⟨a,_,hv,_,hm⟩ := hr
  refine ⟨hv,fun t ht => ?_⟩
  have ho : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,hk.pos⟩
  suffices width K t ^ 2 = width K 0 ^ 2 by nlinarith [wp hk ht,wp hk ho]
  rcases hm with hm | ⟨C,i,_,hC⟩
  · let i : Fin n := ⟨0,hk.dimension⟩
    simpa [profile] using congrArg (fun M : Mat n => M i i) (hm t ht)
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    have he (s : ℝ) (hs : s ∈ Ico 0 b) : width K s ^ 2 * (Cᵀ*C) j j = 1 := by
      simpa [profile, Matrix.mul_smul, Matrix.smul_mul, hj] using
        congrArg (fun M : Mat n => M j j) (hC s hs)
    have hne : (Cᵀ*C) j j ≠ 0 := by
      intro hz
      have hh := he 0 ho
      rw [hz,mul_zero] at hh
      exact zero_ne_one hh
    exact mul_right_cancel₀ hne ((he t ht).trans (he 0 ho).symm)

theorem rigid_const (bm : BrunnMinkowski n) (hk : Axial K b V)
    (hv : ∀ t ∈ Ico 0 b, V t = V 0) (hf : ∀ t ∈ Ico 0 b, width K t = width K 0) :
    (profile K b V).Rigid := by
  refine ⟨b,rfl,hv,fun _ ht => Profile.D_eq_zero _ (regular bm hk) (radial bm hk) ht,
    Or.inl (fun t ht => ?_)⟩
  simp only [profile, hf t ht]

end Fibers.Volume
