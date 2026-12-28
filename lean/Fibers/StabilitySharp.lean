-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityCost

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! The unsquared dominant-width estimate. -/

variable {L : ℝ} {h a b r : ℝ → ℝ}

/-- Apply weighted AM-GM with strictly positive weights, then take the limit
to allow either of the two L² bounds to vanish. -/
private theorem triangle {A B : ℝ} (hL : 0 < L) (hp : ∀ x ∈ Ioo 0 L, 0 < h x)
    (ia : IntervalIntegrable (fun x => a x ^ 2 * h x) volume 0 L)
    (ib : IntervalIntegrable (fun x => b x ^ 2 * h x) volume 0 L)
    (ir : IntervalIntegrable (fun x => r x ^ 2 * h x) volume 0 L)
    (hr : ∀ x, -2 * r x = a x + b x)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : prim (fun x => a x ^ 2 * h x) L ≤ (2 * A) ^ 2)
    (hv : prim (fun x => b x ^ 2 * h x) L ≤ (2 * B) ^ 2) :
    Real.sqrt (prim (fun x => r x ^ 2 * h x) L) ≤ A + B := by
  have hh (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      prim (fun x => r x ^ 2 * h x) L ≤ (A + t + (B + t)) ^ 2 := by
    have ht' : 0 < t := ht
    let u := A + t
    let w := B + t
    have h1 : 0 < u := add_pos_of_nonneg_of_pos ha ht'
    have h2 : 0 < w := add_pos_of_nonneg_of_pos hb ht'
    have hu' : prim (fun x => a x ^ 2 * h x) L ≤ (2 * u) ^ 2 := by
      apply hu.trans
      unfold u
      gcongr
      exact le_add_of_nonneg_right ht'.le
    have hv' : prim (fun x => b x ^ 2 * h x) L ≤ (2 * w) ^ 2 := by
      apply hv.trans
      unfold w
      gcongr
      exact le_add_of_nonneg_right ht'.le
    have e := intervalIntegral.integral_mono_on_of_le_Ioo hL.le (ir.const_mul (4 * u * w))
      ((ia.const_mul ((u + w) * w)).add (ib.const_mul ((u + w) * u))) (fun x hx => by
        have hn := mul_nonneg (sq_nonneg (w * a x - u * b x)) (hp x hx).le
        have he := congrArg (fun z : ℝ => z ^ 2 * (u * w * h x)) (hr x)
        linarith only [hn, he])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (ia.const_mul _) (ib.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at e
    apply le_of_mul_le_mul_left _ (show 0 < 4 * u * w by positivity)
    change 4 * u * w * _ ≤ 4 * u * w * (u + w) ^ 2
    unfold prim at hu' hv' ⊢
    linarith only [e, mul_le_mul_of_nonneg_left hu' (show 0 ≤ (u + w) * w by positivity),
      mul_le_mul_of_nonneg_left hv' (show 0 ≤ (u + w) * u by positivity)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg ha hb, ?_⟩
  have hi := le_on_closure hh continuousOn_const (by fun_prop)
    (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) by simp)
  simpa using hi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℝ → ℝ} {f : ι → ℝ → ℝ}

/-- In the notation of the paper the right side is ε + √Δ. -/
theorem Profile.dominant_norm (P : Profile L V f) (j : ι) :
    Real.sqrt (∫ x, (1 - f j x - x / 2) ^ 2 ∂base L V f) ≤
      (1 - delta (base L V f) (f j)) + Real.sqrt (xi (base L V f) V f - delta (base L V f) (f j)) := by
  have W := P.width j
  have he := Width.sq_eq (base L V f) (f j)
  unfold square base at he
  rw [W.expectation] at he
  obtain ⟨hu, hv⟩ := W.parts W.delta_bounds he P.submul
  have hd := P.other_mean j
  unfold base at hd ⊢
  rw [W.expectation (fun x => 1 - other L V f j x)] at hd
  rw [W.expectation]
  have hf : ContinuousOn (f j) (uIcc 0 L) := by rw [uIcc_of_le P.len.le]; exact P.cont j
  have hh := (Flow.integral W.intH).ac.continuousOn
  refine triangle P.len W.density_pos (a := fun x => 2 * (f j x - 1) + prim (other L V f j) x)
    (b := fun x => x - prim (other L V f j) x) ?_ ?_ ?_ (fun x => by ring)
    (sub_nonneg.mpr W.delta_bounds.2) (Real.sqrt_nonneg _) hu ?_
  · exact W.int.continuousOn_mul (((hf.sub continuousOn_const).const_mul 2 |>.add hh).pow 2)
  · exact W.int.continuousOn_mul ((continuousOn_id.sub hh).pow 2)
  · exact W.int.continuousOn_mul (((continuousOn_const.sub hf).sub
      (continuousOn_id.div_const 2)).pow 2)
  refine hv.trans ?_
  rw [mul_pow]
  have hsqrt (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
    rcases le_total x 0 with h | h
    · exact h.trans (sq_nonneg _)
    exact (Real.sq_sqrt h).symm.le
  have hs := hsqrt (xi (law L (density V f)) V f - delta (law L (density V f)) (f j))
  unfold xi at hs ⊢
  rw [← Finset.add_sum_erase Finset.univ (fun i => delta (law L (density V f)) (f i))
    (Finset.mem_univ j)] at hs ⊢
  linarith only [hs, hd]

end Fibers.Stability
