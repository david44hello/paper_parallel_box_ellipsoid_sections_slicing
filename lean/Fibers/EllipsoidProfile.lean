-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidBall
public import Fibers.Widths

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

variable {A : ℝ → Frame n}

def profile (A : ℝ → Frame n) (b : ℝ) (V : ℝ → ℝ) : Profile n where
  L := .finite b
  h := fun t => Real.exp (-V t) * Real.sqrt (shape (A t)).det
  V := V
  M := fun t => shape (A t)

theorem mix (hK : Convex ℝ K) (h : Sliced K b A)
    {s t a d : ℝ} (hs : s ∈ Ioo (-b) b) (ht : t ∈ Ioo (-b) b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = 1) {y z : Vec n}
    (hy : y ∈ disk (A |s|)) (hz : z ∈ disk (A |t|)) :
    a • y + d • z ∈ disk (A |a * s + d * t|) := by
  rw [← h (a*s+d*t) (convex_Ioo (-b) b hs ht ha hd had)]
  rw [← h s hs] at hy
  rw [← h t ht] at hz
  have he : Fin.cons (a * s + d * t) (a • y + d • z) =
      a • (Fin.cons s y : Vec (n+1)) + d • Fin.cons t z := by
    funext i
    cases i using Fin.cases <;> simp
  change Fin.cons _ _ ∈ K
  rw [he]
  exact hK hy hz ha hd had

theorem nested (hK : Convex ℝ K) (h : Sliced K b A) {s t : ℝ}
    (hs : s ∈ Ico 0 b) (ht : t ∈ Ico 0 b) (hst : s ≤ t) : disk (A t) ⊆ disk (A s) := by
  intro y hy
  have hm : s ∈ segment ℝ (-t) t := by
    rw [segment_eq_Icc (by linarith [ht.1] : -t ≤ t)]
    exact ⟨by linarith [hs.1,ht.1], hst⟩
  obtain ⟨a,d,ha,hd,had,he⟩ := hm
  have h₁ : -t ∈ Ioo (-b) b := ⟨by linarith [ht.2], by linarith [ht.1,ht.2]⟩
  have h₂ : t ∈ Ioo (-b) b := ⟨by linarith [ht.1,ht.2], ht.2⟩
  have e := mix hK h h₁ h₂ ha hd had (y := y) (z := y)
    (by rwa [abs_neg, abs_of_nonneg ht.1]) (by rwa [abs_of_nonneg ht.1])
  simp only [smul_eq_mul] at he
  rwa [he, abs_of_nonneg hs.1, ← add_smul, had, one_smul] at e

theorem half {s : ℝ} (hs : s ∈ Ico 0 b) : s ∈ Ioo (-b) b :=
  ⟨by linarith [hs.1, hs.2], hs.2⟩

theorem mix_pos (hK : Convex ℝ K) (h : Sliced K b A)
    {s t a d : ℝ} (hs : s ∈ Ico 0 b) (ht : t ∈ Ico 0 b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = 1) {y z : Vec n}
    (hy : y ∈ disk (A s)) (hz : z ∈ disk (A t)) :
    a • y + d • z ∈ disk (A (a * s + d * t)) := by
  simpa only [abs_of_nonneg (add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hd ht.1))]
    using mix hK h (half hs) (half ht) ha hd had (y := y) (z := z)
      (by rwa [abs_of_nonneg hs.1]) (by rwa [abs_of_nonneg ht.1])

theorem support_concave (hK : Convex ℝ K) (h : Sliced K b A) (u : Vec n) :
    ConcaveOn ℝ (Ico 0 b) (fun t => supp (A t) u) := by
  refine ⟨convex_Ico _ _, ?_⟩
  intro s hs t ht a d ha hd had
  obtain ⟨y,hy,ey⟩ := (support (A s) u).1
  obtain ⟨z,hz,ez⟩ := (support (A t) u).1
  apply (support _ u).2
  exact ⟨_, mix_pos hK h hs ht ha hd had hy hz,
    by simp only [dotProduct_add, dotProduct_smul, ey, ez]⟩

theorem support_anti (hK : Convex ℝ K) (h : Sliced K b A) (u : Vec n) :
    AntitoneOn (fun t => supp (A t) u) (Ico 0 b) := by
  intro s hs t ht hst
  exact (support _ u).2 (image_mono (nested hK h hs ht hst) (support (A t) u).1)

def rad (A : Frame n) (u : Vec n) := (Real.sqrt (u ⬝ᵥ ((shape A)⁻¹ *ᵥ u)))⁻¹

theorem radius_iff (A : Frame n) {u : Vec n} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    r • u ∈ disk A ↔ r ≤ rad A u := by
  have hp : 0 < u ⬝ᵥ ((shape A)⁻¹ *ᵥ u) := by
    simpa using (shape_pos A).inv.dotProduct_mulVec_pos hu
  rw [disk_iff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    rad, ← one_div (Real.sqrt _), le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  have hn := mul_nonneg hr (Real.sqrt_nonneg (u ⬝ᵥ ((shape A)⁻¹ *ᵥ u)))
  have he := mul_pow r (Real.sqrt (u ⬝ᵥ ((shape A)⁻¹ *ᵥ u))) 2
  rw [Real.sq_sqrt hp.le] at he
  constructor <;> intro hh <;> nlinarith only [he, hn, hh]

theorem radial (hK : Convex ℝ K) (h : Sliced K b A) (hw : Weight (.finite b) V) :
    (profile A b V).Radial := by
  refine ⟨fun _ _ => rfl, hw.1, hw.2, ?_, ?_⟩
  · intro u hu
    refine ⟨convex_Ico _ _, ?_⟩
    intro s hs t ht a d ha hd had
    have hp (x : ℝ) : 0 ≤ rad (A x) u := inv_nonneg.mpr (Real.sqrt_nonneg _)
    apply (radius_iff (A (a*s+d*t)) hu (add_nonneg (mul_nonneg ha (hp s)) (mul_nonneg hd (hp t)))).mp
    rw [add_smul, ← smul_smul, ← smul_smul]
    exact mix_pos hK h hs ht ha hd had ((radius_iff _ hu (hp _)).mpr le_rfl)
      ((radius_iff _ hu (hp _)).mpr le_rfl)
  · intro u hu s hs t ht hst
    have hp : 0 ≤ rad (A t) u := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact (radius_iff _ hu hp).mp (nested hK h hs ht hst ((radius_iff _ hu hp).mpr le_rfl))

def axisVec (i : Fin n) : Vec n := Pi.single i 1

theorem diagonal (A : Frame n) (i : Fin n) : supp A (axisVec i)^2 = shape A i i := by
  simp [supp_sq, axisVec, single_dotProduct]

theorem polarization (A : Frame n) (i j : Fin n) : shape A i j =
    (supp A (axisVec i + axisVec j)^2 - supp A (axisVec i)^2 - supp A (axisVec j)^2) *
      (2 : ℝ)⁻¹ := by
  have he : shape A j i = shape A i j := (shape_pos A).isHermitian.apply i j
  simp only [supp_sq, axisVec, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    mulVec_single_one, col_apply, he]
  ring

/-- Polarize squares of support functions to get entrywise regularity
without differentiating the frames. -/
theorem matrix_ac (hK : Convex ℝ K) (h : Sliced K b A) (i j : Fin n) :
    (Length.finite b).localAC (fun t => shape (A t) i j) := by
  have hac (u : Vec n) : (Length.finite b).localAC (fun t => supp (A t) u ^ 2) := by
    have hc := (support_concave hK h u).neg
    have hm : MonotoneOn (-(fun t => supp (A t) u)) (Ico 0 b) :=
      fun _ hs _ ht hst => neg_le_neg (support_anti hK h u hs ht hst)
    simpa only [neg_neg] using (convex_ac (L := .finite b) hc hm).neg.pow 2
  simp_rw [polarization]
  intro x hx
  exact ((((hac _ x hx).sub (hac _ x hx)).sub (hac _ x hx))).mul (Length.localAC.const
    (L := .finite b) _ x hx)

theorem det_ac (hK : Convex ℝ K) (h : Sliced K b A) :
    (Length.finite b).localAC (fun t => (shape (A t)).det) := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
      (hf : ∀ i, (Length.finite b).localAC (f i)) :
      (Length.finite b).localAC (fun t => ∑ i ∈ s, f i t) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact fun t ht => (hf i t ht).add (ih t ht)
  simp only [Matrix.det_apply']
  refine hsum Finset.univ (fun (σ : Equiv.Perm (Fin n)) (t : ℝ) =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, shape (A t) (σ i) i) ?_
  intro σ
  exact (Length.localAC.const _).mul (Length.localAC.prod _
    (fun i t => shape (A t) (σ i) i) (fun _ => matrix_ac hK h _ _))

theorem sqrt_ac (hK : Convex ℝ K) (h : Sliced K b A) :
    (Length.finite b).localAC (fun t => Real.sqrt (shape (A t)).det) := by
  intro x hx
  let f (t : ℝ) := (shape (A t)).det
  have hf : AbsolutelyContinuousOnInterval f 0 x := det_ac hK h _ hx
  obtain ⟨u,_,hmin⟩ := isCompact_Icc.exists_isMinOn nonempty_uIcc hf.continuousOn
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn nonempty_uIcc hf.continuousOn
  have hd : ContDiffOn ℝ 1 Real.sqrt (Icc (f u) (f v)) :=
    contDiffOn_id.sqrt fun _ ht => ((shape_pos (A u)).det_pos.trans_le ht.1).ne'
  obtain ⟨_,hl⟩ := hd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hl.comp_absolutelyContinuousOnInterval (fun _ ht => ⟨hmin ht, hmax ht⟩) hf

theorem trace_le (hK : Convex ℝ K) (h : Sliced K b A) {x : ℝ} (hx : x ∈ Ico 0 b) :
    (shape (A x)).trace ≤ (shape (A 0)).trace := by
  refine Finset.sum_le_sum fun i _ => ?_
  change shape (A x) i i ≤ shape (A 0) i i
  rw [← diagonal, ← diagonal]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (support_anti hK h _ ⟨le_rfl,hx.1.trans_lt hx.2⟩
    hx hx.1) _

theorem det_le (hn : 0 < n) (hK : Convex ℝ K) (h : Sliced K b A) {x : ℝ}
    (hx : x ∈ Ico 0 b) : Real.sqrt (shape (A x)).det ≤ Real.sqrt (shape (A 0)).det := by
  apply le_of_mul_le_mul_right _ (vol_pos hn)
  rw [← vol_disk, ← vol_disk]
  exact measureReal_mono (nested hK h ⟨le_rfl,hx.1.trans_lt hx.2⟩ hx hx.1)
    ((compact_ball n).image (A 0).toContinuousLinearEquiv.continuous).measure_lt_top.ne

/-- The exponential weight controls the potential even when it diverges
at the finite endpoint. Here s and S denote the central potential and trace. -/
theorem cost_le {t s T S : ℝ} (ht : s ≤ t) (hT : 0 ≤ T) (hTS : T ≤ S) :
    Real.exp (-t) * (1 + |t| + T) ≤ Real.exp (-s) * (2 + |s| + S) := by
  have ha : |t| ≤ |s| + (t-s) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self s, neg_le_abs s]
  have h1 : Real.exp (-t) * (t-s) ≤ Real.exp (-s) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-s)) (Real.exp_pos (-t)).le
    rw [← Real.exp_add, show -t + (t-s) = -s by ring] at hh
    linarith [Real.exp_pos (-t)]
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht))
    (show 0 ≤ 1 + |s| + S by linarith [abs_nonneg s])
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (show 1 + |t| + T ≤
    1 + |s| + S + (t-s) by linarith) (Real.exp_pos (-t)).le]

theorem regular (hn : 0 < n) (hb : 0 < b) (hK : Convex ℝ K) (h : Sliced K b A)
    (hw : Weight (.finite b) V) : (profile A b V).Regular := by
  have hv := convex_ac hw.1 hw.2
  have hd := sqrt_ac hK h
  have hc : (Length.finite b).localAC (profile A b V).h := hv.neg.exp.mul hd
  refine ⟨hn, ⟨le_rfl, hb⟩, fun x _ =>
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (shape_pos (A x)).det_pos),
    fun _ _ => shape_pos _, hc, hv, matrix_ac hK h, ?_⟩
  have htr : ContinuousOn (fun x => (shape (A x)).trace) (Ico 0 b) :=
    continuousOn_finsetSum _ fun i _ => (matrix_ac hK h i i).continuousOn
  let C := Real.sqrt (shape (A 0)).det * (Real.exp (-V 0) * (2 + |V 0| + (shape (A 0)).trace))
  have hi : IntegrableOn (fun _ => C) (Ico 0 b) := integrableOn_const (by finiteness)
  refine hi.mono' ((hc.continuousOn.mul
    ((continuousOn_const.add hv.continuousOn.abs).add htr)).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  change ‖Real.exp (-V x) * Real.sqrt (shape (A x)).det * (1 + |V x| + (shape (A x)).trace)‖ ≤ C
  have ht : 0 ≤ (shape (A x)).trace := (shape_pos _).posSemidef.trace_nonneg
  rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp _), mul_assoc]
  exact mul_le_mul (det_le hn hK h hx)
    (cost_le (hw.2 ⟨le_rfl,hb⟩ hx hx.1) ht (trace_le hK h hx))
    (by positivity) (Real.sqrt_nonneg _)

end Fibers.Ellipsoid
