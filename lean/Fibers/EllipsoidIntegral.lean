-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

variable {A : ℝ → Frame n}

theorem disk_transform (P : Frame n) :
    Fibers.uniform (disk P) = Affine.transform P 0 (Fibers.uniform (ball n)) := by
  funext y
  rw [Affine.transform, sub_zero, Fibers.uniform, Fibers.uniform, vol_disk, sqrt_det]
  by_cases hy : y ∈ disk P
  · rw [indicator_of_mem hy, indicator_of_mem ((in_disk P y).mp hy), mul_inv,
      div_eq_mul_inv, mul_comm]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt (in_disk P y).mpr hy), zero_div]

theorem disk_law (hn : 0 < n) (P : Frame n) : Law volume (Fibers.uniform (disk P)) := by
  rw [disk_transform]
  exact Affine.law_transform P 0 (ball_law hn).1

theorem disk_mean (hn : 0 < n) (P : Frame n) : Affine.mean (Fibers.uniform (disk P)) = 0 := by
  rw [disk_transform, Affine.mean_transform P 0 (ball_law hn).1 (ball_law hn).2.1,
    ball_mean, map_zero, add_zero]

theorem disk_second (hn : 0 < n) (P : Frame n) (i j : Fin n) :
    (∫ y, y i * y j * Fibers.uniform (disk P) y) = ((n:ℝ)+2)⁻¹ * shape P i j := by
  have hc : Affine.cov (Fibers.uniform (disk P)) = ((n : ℝ) + 2)⁻¹ • shape P := by
    rw [disk_transform, Affine.cov_transform P 0 (ball_law hn).1 (ball_law hn).2.1,
      ball_cov, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, shape]
  have he := congrArg (fun M : Mat n => M i j) hc
  simpa only [Affine.cov, Matrix.of_apply, disk_mean hn, sub_zero, Matrix.smul_apply,
    smul_eq_mul] using he

/-- Discard the endpoint hyperplanes before integrating. -/
def strip (K : Set (Vec (n+1))) (b : ℝ) := {z ∈ K | |head z| < b}

def potential (V : ℝ → ℝ) (z : Vec (n+1)) := V |head z|

def raw (K : Set (Vec (n+1))) (b : ℝ) (V : ℝ → ℝ) :=
  (strip K b).indicator (fun z => Real.exp (-potential V z))

theorem ms_strip (hk : IsCompact K) (b : ℝ) : MeasurableSet (strip K b) :=
  hk.measurableSet.inter (measurableSet_lt (measurable_pi_apply 0).abs measurable_const)

theorem strip_int (hk : IsCompact K) {g : Vec (n+1) → ℝ}
    (hc : ContinuousOn g (strip K b)) {C : ℝ} (h : ∀ z ∈ strip K b, ‖g z‖ ≤ C) :
    IntegrableOn g (strip K b) := by
  have hi : IntegrableOn (fun _ => C) K := integrableOn_const hk.measure_lt_top.ne
  exact (hi.mono_set (show strip K b ⊆ K from fun _ hz => hz.1)).mono'
    (hc.aestronglyMeasurable (ms_strip hk b))
    (ae_restrict_of_forall_mem (ms_strip hk b) h)

theorem potential_cont (K : Set (Vec (n+1))) (hw : Weight (.finite b) V) :
    ContinuousOn (potential V) (strip K b) :=
  (convex_ac hw.1 hw.2).continuousOn.comp
    ((continuous_apply (0 : Fin (n+1)) : Continuous (fun x : Vec (n+1) => x 0)).abs.continuousOn)
    (fun _ hz => ⟨abs_nonneg _,hz.2⟩)

theorem raw_int (hk : IsCompact K) (hb : 0 < b) (hw : Weight (.finite b) V) :
    IntegrableOn (fun z => Real.exp (-potential V z)) (strip K b) := by
  apply strip_int hk (Real.continuous_exp.comp_continuousOn (potential_cont K hw).neg) (C := Real.exp (-V 0))
  intro z hz
  rw [Function.comp_apply, Pi.neg_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (neg_le_neg (hw.2 ⟨le_rfl,hb⟩ ⟨abs_nonneg _,hz.2⟩ (abs_nonneg _)))

theorem int_mul (hk : IsCompact K) (hb : 0 < b) (hw : Weight (.finite b) V)
    {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    Integrable (fun z => f z * raw K b V z) := by
  unfold raw
  simp_rw [← Set.indicator_mul_right]
  exact (integrable_indicator_iff (ms_strip hk b)).mpr
    (IntegrableOn.continuousOn_mul_of_subset hf.continuousOn (raw_int hk hb hw)
      hk (ms_strip hk b) (fun _ hz => hz.1))

theorem int_cost (hk : IsCompact K) (hb : 0 < b) (hw : Weight (.finite b) V) :
    Integrable (fun z => potential V z * raw K b V z) := by
  unfold raw
  simp_rw [← Set.indicator_mul_right]
  apply (integrable_indicator_iff (ms_strip hk b)).mpr
  have hc := potential_cont K hw
  apply strip_int hk (hc.mul (Real.continuous_exp.comp_continuousOn hc.neg)) (C := Real.exp (-V 0) * (2 + |V 0| + 0))
  intro z hz
  have hm : V 0 ≤ potential V z := hw.2 ⟨le_rfl,hb⟩ ⟨abs_nonneg _,hz.2⟩ (abs_nonneg _)
  rw [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_left (by linarith : |potential V z| ≤ 1 + |potential V z| + 0)
    (Real.exp_pos _).le).trans (cost_le hm le_rfl le_rfl)

theorem integrate_head {f : Vec (n+1) → ℝ} (hf : Integrable f) :
    Integrable (fun x : ℝ => ∫ y : Vec n, f (Fin.cons x y)) ∧
    (∫ z, f z) = ∫ x : ℝ, ∫ y : Vec n, f (Fin.cons x y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm _
  have hg := (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  have heq : (fun x : ℝ => ∫ y : Vec n, f (Fin.cons x y)) =
      (fun x : ℝ => ∫ y : Vec n, (f ∘ e) (x,y)) := by
    funext x
    change _ = ∫ y : Vec n, f (insert 0 x y)
    simp only [insert, Fin.insertNth_zero']
  rw [heq]
  exact ⟨hg.integral_prod_left, (he.integral_comp' f).symm.trans (integral_prod _ hg)⟩

theorem integral_even {f g : ℝ → ℝ} (hf : Integrable f)
    (hi : ∀ x : ℝ, |x| < b → f x = g |x|)
    (ho : ∀ x : ℝ, ¬ |x| < b → f x = 0) :
    (∫ x, f x) = 2 * ∫ t in Ico 0 b, g t := by
  have h₁ : (∫ x in Ici 0, f x) = ∫ t in Ico 0 b, g t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0 ≤ x
    · by_cases hx : x < b
      · simp [h, hx, hi x (by rwa [abs_of_nonneg h]), abs_of_nonneg h]
      · simp [h, hx, ho x (by rwa [abs_of_nonneg h])]
    · simp [h]
  have h₂ : (∫ x in (Ici (0:ℝ))ᶜ, f x) = ∫ x in Ici 0, f x := by
    rw [← integral_indicator measurableSet_Ici.compl, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Ici (0:ℝ))ᶜ.indicator f) volume]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    have he : f (-x) = f x := by
      by_cases hb : |x| < b
      · rw [hi _ (by rwa [abs_neg]), abs_neg, hi _ hb]
      · rw [ho _ (by rwa [abs_neg]), ho _ hb]
    rcases hx.lt_or_gt with h | h
    · simp [Set.indicator, h.not_ge, h.not_gt]
    · simp [Set.indicator, h.le, h, he]
  rw [← integral_add_compl measurableSet_Ici hf, h₂, h₁, two_mul]

theorem raw_slice (h : Sliced K b A) (V : ℝ → ℝ) {x : ℝ} (hx : |x| < b)
    (f : Vec (n+1) → ℝ) :
    (∫ y : Vec n, f (Fin.cons x y) * raw K b V (Fin.cons x y)) =
      (∫ y in disk (A |x|), f (Fin.cons x y)) * Real.exp (-V |x|) := by
  have hm : MeasurableSet (disk (A |x|)) :=
    ((compact_ball n).image (A |x|).toContinuousLinearEquiv.continuous).measurableSet
  rw [← integral_mul_const, ← integral_indicator hm]
  have he (y : Vec n) : Fin.cons x y ∈ strip K b ↔ y ∈ disk (A |x|) := by
    rw [← h x (abs_lt.mp hx)]
    simp [strip, sectionAt, head, hx]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ disk (A |x|) <;> simp [raw, he, hy, potential, head]

/-- Integrate a test function whose section averages agree at opposite heights.
Fubini applies to the original integrand, so no measurability of the frame
selection is required. -/
theorem raw_formula (hn : 0 < n) (h : Sliced K b A)
    {f : Vec (n+1) → ℝ} {g : ℝ → ℝ}
    (hf : Integrable (fun z => f z * raw K b V z))
    (hg : ∀ x : ℝ, |x| < b →
      (∫ y, f (Fin.cons x y) * Fibers.uniform (disk (A |x|)) y) = g |x|) :
    (∫ z, f z * raw K b V z) =
      2 * volume.real (ball n) * ∫ t in Ico 0 b, (profile A b V).h t * g t := by
  obtain ⟨hi,he⟩ := integrate_head hf
  rw [he, integral_even (g := fun t => volume.real (ball n) * ((profile A b V).h t * g t)) hi,
    integral_const_mul, mul_assoc]
  · intro x hx
    have hm := ((compact_ball n).image (A |x|).toContinuousLinearEquiv.continuous).measurableSet
    have he := hg x hx
    rw [unif_integral (B := disk (A |x|)) hm (fun y => f (Fin.cons x y)),
      ← div_eq_mul_inv, div_eq_iff (vol_disk_pos hn _).ne', vol_disk] at he
    rw [raw_slice h V hx f, he]
    simp only [profile]
    ring
  · intro x hx
    have hno (y : Vec n) : Fin.cons x y ∉ strip K b := fun hz => hx hz.2
    simp [raw, hno]

end Fibers.Ellipsoid
