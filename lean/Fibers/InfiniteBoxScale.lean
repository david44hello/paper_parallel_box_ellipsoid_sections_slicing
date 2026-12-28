-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Transport
public import Fibers.StabilityInfinite

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.InfiniteBox
open MeasureTheory Real
variable {n : ℕ}

variable {V : ℝ → ℝ} {f m : ℝ → Vec n}

theorem flat (h : BoxData .infinite V f) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : f t i = 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := h.widths i
  exact Stability.flat_ray hc hd hb ha t ht

theorem linear (h : BoxData .infinite V f) (hm : Compatible .infinite f m) (x : ℝ) :
    m x = x • m 1 := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : m t = t • m 1 := by
    ext i
    have h0 : m 0 i = 0 := by
      have he := congrFun (hm.1 0 (abs_nonneg _)) i
      simp only [neg_zero, Pi.neg_apply] at he
      linarith
    have aux (g : ℝ → ℝ)
        (hg : ConcaveOn ℝ {z : ℝ | |z| ∈ Length.infinite.axis} g) :
        ConvexOn ℝ (Ici 0) (fun z => 1-g z) := by
      refine ⟨convex_Ici _, ?_⟩
      intro a _ b _ u v hu hv huv
      have he := hg.2 (show a ∈ {z : ℝ | |z| ∈ Length.infinite.axis} from abs_nonneg _)
        (show b ∈ {z : ℝ | |z| ∈ Length.infinite.axis} from abs_nonneg _) hu hv huv
      simp only [smul_eq_mul] at he ⊢
      linarith only [he,huv]
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    apply Stability.linear_ray (θ := 1) (f := fun z => f z i) (m := fun z => m z i)
      (fun _ hz => flat h hz i) h0 _ _ t ht
    · apply (aux _ (hm.2 i).2).congr
      intro z hz
      dsimp only
      rw [abs_of_nonneg (show 0 ≤ z from hz)]
      unfold Stability.deficit
      ring
    · apply (aux _ (hm.2 i).1).congr
      intro z hz
      dsimp only
      rw [abs_of_nonneg (show 0 ≤ z from hz)]
      unfold Stability.deficit
      ring
  rcases le_total 0 x with hx|hx
  · exact hpos x hx
  have he := hpos (-x) (neg_nonneg.mpr hx)
  rw [hm.1 x (abs_nonneg _), neg_smul, neg_inj] at he
  exact he

def mass (V : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), exp (-V t)

theorem mass_pos (h : BoxData .infinite V f) : 0 < mass V := by
  have hi : IntegrableOn (fun t => exp (-V t)) (Ioi (0:ℝ)) := by
    apply (h.mass.mono_set (show Ioi (0:ℝ) ⊆ Length.infinite.axis from Ioi_subset_Ici_self)).congr_fun
    · intro t ht
      simp [flat h (le_of_lt ht)]
    exact measurableSet_Ioi
  unfold mass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi]
  · simp [Function.support, (exp_pos _).ne']
  exact ae_of_all _ fun _ => (exp_pos _).le

structure UnitRay (V : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) V
  mono : MonotoneOn V (Ici 0)
  zero : V 0 = 0
  norm : (∫ t in Ioi (0:ℝ), exp (-V t)) = 1

theorem normalize_ray (h : BoxData .infinite V f) : UnitRay (rescale (mass V) V) := by
  have hp := mass_pos h
  let r := mass V
  refine ⟨⟨convex_Ici _, ?_⟩, ?_, by simp [rescale, h.origin], ?_⟩
  · intro x hx y hy a b ha hb hab
    have he := h.weight.1.2 (show r*x ∈ Length.infinite.axis from mul_nonneg hp.le hx)
      (show r*y ∈ Length.infinite.axis from mul_nonneg hp.le hy) ha hb hab
    unfold rescale
    rw [show mass V * (a • x + b • y) = a • (r*x) + b • (r*y) by
      simp only [smul_eq_mul, r]; ring]
    exact he
  · intro x hx y hy hxy
    exact h.weight.2 (show r*x ∈ Length.infinite.axis from mul_nonneg hp.le hx)
      (show r*y ∈ Length.infinite.axis from mul_nonneg hp.le hy)
      (mul_le_mul_of_nonneg_left hxy hp.le)
  · have he := integral_comp_mul_left_Ioi (fun t => exp (-V t)) 0 hp
    rw [mul_zero, smul_eq_mul] at he
    exact he.trans (inv_mul_cancel₀ hp.ne')

def straight (n : ℕ) (V : ℝ → ℝ) : Vec (n+1) → ℝ := movingDensity .infinite V (fun _ => 1) 0

theorem transport (h : BoxData .infinite V f) (hm : Compatible .infinite f m) :
    let Z := movingDensity .infinite V f m
    let W := straight n (rescale (mass V) V)
    distance Z = distance W ∧ (FiniteLaw W → FiniteLaw Z ∧ G Z = G W) := by
  have hp := mass_pos h
  let v := mass V • m 1
  have hs : sheared (mass V) v m = 0 := by
    funext x
    change m (mass V*x) - x • v = 0
    rw [linear h hm, mul_comm (mass V) x, mul_smul]
    exact sub_self _
  have he : movingSet .infinite (rescale (mass V) f) 0 =
      movingSet .infinite (fun _ => (1 : Vec n)) 0 := by
    ext z
    simp only [movingSet, Set.mem_ofPred_eq, rescale, flat h (mul_nonneg hp.le (abs_nonneg _)),
      Pi.one_apply]
  have ht := moving_change hp v .infinite V f m
  simp only [hs, Length.scale, movingDensity, he] at ht
  exact ht

end Fibers.InfiniteBox
