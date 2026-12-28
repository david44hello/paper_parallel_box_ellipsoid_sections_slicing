-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Transport
public import Fibers.MovingLawSupport

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers.Stability
open Clock
variable {n : ℕ} {b r θ : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

def halfMass (b : ℝ) (V : ℝ → ℝ) (f : ℝ → Vec n) :=
  ∫ t in Ico 0 b, density V (fun i x => f x i) t

theorem halfMass_pos (h : BoxData (.finite b) V f) : 0 < halfMass b V f := by
  have hb : 0 < b := h.length.2
  have hp (t) (ht : t ∈ Ico 0 b) : 0 < density V (fun i x => f x i) t :=
    mul_pos (exp_pos _) (Finset.prod_pos fun i _ => (h.widths i).2.1 t ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ h.mass).mpr
  · have he : 0 < volume (Ico 0 b) := by simp [Real.volume_Ico,hb]
    exact he.trans_le (measure_mono fun t ht => ⟨(hp t ht).ne',ht⟩)
  · filter_upwards [ae_restrict_mem (measurableSet_axis _)] with x hx using (hp x hx).le

private theorem concave_precomp {s t : Set ℝ} {g : ℝ → ℝ}
    (hc : Convex ℝ t) (hm : MapsTo (fun x => r*x) t s) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ t (rescale r g) := by
  refine ⟨hc,?_⟩
  intro x hx y hy a c ha hc' hac
  have he := hg.2 (hm hx) (hm hy) ha hc' hac
  simpa only [rescale,smul_eq_mul,mul_add,mul_left_comm r a x,mul_left_comm r c y] using he

theorem half_rescale (h : BoxData (.finite b) V f) (hr : 0 < r)
    (he : r = halfMass b V f) :
    HalfProfile (b/r) (rescale r V) (fun i x => f (r*x) i) := by
  have hb : 0 < b := h.length.2
  have hm : MapsTo (fun x => r*x) (Ico 0 (b/r)) (Ico 0 b) :=
    fun x hx => (Length.mem_scale hr (.finite b) x).mp hx
  refine ⟨div_pos hb hr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hl := concave_precomp (convex_Ico _ _) hm h.weight.1.neg
    exact neg_concaveOn_iff.mp hl
  · exact fun x hx y hy hxy => h.weight.2 (hm hx) (hm hy) (mul_le_mul_of_nonneg_left hxy hr.le)
  · simp [rescale,h.origin]
  · exact fun i => concave_precomp (convex_Ico _ _) hm (h.widths i).2.2.1
  · exact fun i x hx y hy hxy =>
      (h.widths i).2.2.2 (hm hx) (hm hy) (mul_le_mul_of_nonneg_left hxy hr.le)
  · exact fun i => by simpa using (h.widths i).1
  · exact fun i x hx => (h.widths i).2.1 _ (hm hx)
  · change (∫ x in (0:ℝ)..b/r, density V (fun i t => f t i) (r*x)) = 1
    rw [intervalIntegral.integral_comp_mul_left _ hr.ne', mul_zero, mul_div_cancel₀ _ hr.ne',
      intervalIntegral.integral_of_le hb.le, ← integral_Ico_eq_integral_Ioc, smul_eq_mul]
    exact (congrArg (fun y => r⁻¹*y) he.symm).trans (inv_mul_cancel₀ hr.ne')

theorem compatible_rescale (hr : 0 < r) (h : Compatible (.finite b) f m) :
    Compatible (.finite (b/r)) (rescale r f) (rescale r m) := by
  have hm : MapsTo (fun x => r*x) {x : ℝ | |x| ∈ (Length.finite (b/r)).axis}
      {x : ℝ | |x| ∈ (Length.finite b).axis} := by
    intro x hx
    change |r*x| ∈ (Length.finite b).axis
    rw [abs_mul,abs_of_pos hr]
    exact (Length.mem_scale hr (.finite b) _).mp hx
  have hc : Convex ℝ {x : ℝ | |x| ∈ (Length.finite (b/r)).axis} := by
    rw [MovingLaw.axis_eq]; exact convex_Ioo _ _
  refine ⟨fun x hx => ?_,fun i => ?_⟩
  · simp only [rescale,mul_neg,h.1 _ (hm hx)]
  · constructor
    · refine (concave_precomp hc hm (h.2 i).1).congr ?_
      intro x _
      simp only [rescale,abs_mul,abs_of_pos hr]
    · refine (concave_precomp hc hm (h.2 i).2).congr ?_
      intro x _
      simp only [rescale,abs_mul,abs_of_pos hr]

theorem controlled_rescale (hr : 0 < r) (h : Controlled θ (.finite b) f m) :
    Controlled θ (.finite (b/r)) (rescale r f) (rescale r m) := by
  have hm : MapsTo (fun x => r*x) ((Length.finite (b/r)).axis ∩ Ioi 0)
      ((Length.finite b).axis ∩ Ioi 0) :=
    fun x hx => ⟨(Length.mem_scale hr (.finite b) _).mp hx.1,mul_pos hr hx.2⟩
  have hc : Convex ℝ ((Length.finite (b/r)).axis ∩ Ioi 0) :=
    (convex_Ico _ _).inter (convex_Ioi _)
  exact fun i => ⟨concave_precomp hc hm (h i).1,concave_precomp hc hm (h i).2⟩

theorem transport_scale (hr : 0 < r) :
    let Z := movingDensity (.finite b) V f m
    let W := movingDensity (.finite (b/r)) (rescale r V) (rescale r f) (rescale r m)
    distance Z = distance W ∧ (FiniteLaw W → FiniteLaw Z ∧ G Z = G W) := by
  have he : sheared r (0 : Vec n) m = rescale r m := by ext; simp [sheared,rescale]
  simpa only [he, Length.scale] using moving_change hr 0 (.finite b) V f m

end Fibers.Stability
