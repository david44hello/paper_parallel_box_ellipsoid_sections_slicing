-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityEndpoint
public import Fibers.StabilityEquality
public import Fibers.StabilityInfinite
public import Fibers.StabilitySharp

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! Section 5, loss from moving centers. All statements below take the original
real functions on [0,L). In particular, none of the endpoint, quantile, integrability,
least-squares or matrix estimates is part of the input. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L θ K : ℝ}
  {V : ℝ → ℝ} {f m : ι → ℝ → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Convert the two concavity conditions on the positive half of the support
to the equivalent convexity conditions on deficits used by least squares. -/
theorem Curvature.of_concavity (h0 : ∀ i, m i 0 = 0)
    (hp : ∀ i, ConcaveOn ℝ (Ico 0 L) (fun x => θ * f i x + m i x))
    (hn : ∀ i, ConcaveOn ℝ (Ico 0 L) (fun x => θ * f i x - m i x)) :
    Curvature L θ f m := by
  have aux {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ico 0 L) g) :
      ConvexOn ℝ (Ico 0 L) (fun x => θ - g x) := by
    refine ⟨hg.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hi := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hi ⊢
    linarith only [hi, congrArg (fun t => t * θ) hab]
  refine ⟨h0, fun i => (aux (hn i)).congr ?_, fun i => (aux (hp i)).congr ?_⟩ <;>
    intro x _ <;> unfold deficit <;> ring

namespace HalfProfile

variable (P : HalfProfile L V f)

omit [DecidableEq ι] [Fintype ι] in
theorem curvature (C : Curvature L θ f m) : Curvature L θ (completed L f) m := by
  refine ⟨C.zero, fun i => (C.plus i).congr ?_, fun i => (C.minus i).congr ?_⟩ <;>
    intro x hx <;> simp only [deficit, completed_eq i hx]

include P

theorem xi_eq : xi (base L V f) V (completed L f) = xi (base L V f) V f := by
  simp only [xi, P.delta_eq]

theorem centered_eq :
    centeredGap (base L V f) V (completed L f) = centeredGap (base L V f) V f := by
  simp only [centeredGap, v, P.delta_eq]

theorem gap_eq : gap (base L V f) V (completed L f) m = gap (base L V f) V f m := by
  have he : v (base L V f) (completed L f) = v (base L V f) f := by
    funext i
    rw [v, v, P.delta_eq]
  rw [gap, gap, he]

theorem supp (i : ι) : ∀ᵐ x ∂base L V f, x ∈ Ioo 0 L := by
  rw [← base_eq]
  exact (P.profile.width i).supp

theorem mem_id (i : ι) : MemLp id 2 (base L V f) := by
  rw [← base_eq]
  exact (P.profile.width i).mem_id

theorem square_id (i : ι) : 0 < square (base L V f) id := by
  rw [← base_eq]
  exact (P.profile.width i).square_id

theorem mem_deficit (i : ι) : MemLp (deficit (f i)) 2 (base L V f) := by
  have hi : MemLp (deficit (completed L f i)) 2 (base L V (completed L f)) :=
    (P.profile.width i).mem_deficit
  rw [base_eq] at hi
  apply hi.ae_eq
  filter_upwards [P.supp i] with x hx
  simp only [deficit, completed_eq i (Ioo_subset_Ico_self hx)]

theorem loss_eq (i : ι) : loss (base L V f) (deficit (completed L f i)) =
    loss (base L V f) (deficit (f i)) := by
  have hi : MemLp (deficit (completed L f i)) 2 (base L V (completed L f)) :=
    (P.profile.width i).mem_deficit
  rw [base_eq] at hi
  rw [loss_eq_inf (P.mem_id i) (P.square_id i) hi,
    loss_eq_inf (P.mem_id i) (P.square_id i) (P.mem_deficit i)]
  congr 1
  funext c
  apply integral_congr_ae
  filter_upwards [P.supp i] with x hx
  simp only [deficit, completed_eq i (Ioo_subset_Ico_self hx)]

/-- The dominant-width bound with coefficient one on the square root of Δ. -/
theorem dominant_norm (j : ι) :
    Real.sqrt (∫ x, (1 - f j x - x / 2) ^ 2 ∂base L V f) ≤
      (1 - delta (base L V f) (f j)) + Real.sqrt (xi (base L V f) V f - delta (base L V f) (f j)) := by
  have he := P.profile.dominant_norm j
  rw [base_eq, P.xi_eq, P.delta_eq] at he
  apply le_trans _ he
  apply Real.sqrt_le_sqrt
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [P.supp j] with x hx
  rw [completed_eq j (Ioo_subset_Ico_self hx)]

theorem width_losses (j : ι) :
    ∑ i, loss (base L V f) (deficit (f i)) ≤
      3 * initial (xi (base L V f) V f) (delta (base L V f) (f j)) := by
  simpa only [base_eq, P.loss_eq, P.xi_eq, P.delta_eq] using P.profile.width_losses j

/-- The estimate (stabres) with C₁ = 3K for the constant K in (stabinitial). -/
theorem stabres (j : ι)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f) :
    ∑ i, (⨅ c : ℝ, ∫ x, (1 - f i x - c * x) ^ 2 ∂base L V f) ≤
      3 * K * centeredGap (base L V f) V f := by
  have he (i : ι) : loss (base L V f) (deficit (f i)) =
      ⨅ c : ℝ, ∫ x, (1 - f i x - c * x) ^ 2 ∂base L V f :=
    loss_eq_inf (P.mem_id i) (P.square_id i) (P.mem_deficit i)
  simp_rw [← he]
  linarith only [P.width_losses j, hs]

variable (C : Curvature L θ f m)
include C

theorem center_loss (i : ι) :
    (⨅ c : ℝ, ∫ x, (m i x - c * x) ^ 2 ∂base L V f) ≤
      θ ^ 2 * (⨅ c : ℝ, ∫ x, (1 - f i x - c * x) ^ 2 ∂base L V f) := by
  have hm := P.profile.center_mem (curvature C) i
  rw [base_eq] at hm
  have h := P.profile.center_loss (curvature C) i
  rw [base_eq, P.loss_eq, loss_eq_inf (P.mem_id i) (P.square_id i) hm,
    loss_eq_inf (P.mem_id i) (P.square_id i) (P.mem_deficit i)] at h
  exact h

/-- Trace estimate with the exact weighted infima. -/
theorem trace_bound (j : ι) :
    centeredGap (base L V f) V f - gap (base L V f) V f m ∈
      Icc 0 (3 * ∑ i, v (base L V f) f i *
        (⨅ c : ℝ, ∫ x, (m i x - c * x) ^ 2 ∂base L V f)) := by
  have hm (i : ι) : MemLp (m i) 2 (base L V f) := by
    have hm := P.profile.center_mem (curvature C) i
    rwa [base_eq] at hm
  have he : v (base L V f) (completed L f) = v (base L V f) f := by
    funext i
    rw [v, v, P.delta_eq]
  have hv (i : ι) : 0 < v (base L V f) f i := by
    have hi := P.profile.v_pos i
    rwa [base_eq, he] at hi
  have hd := P.profile.gap_difference (curvature C) j
  rw [base_eq, P.centered_eq, P.gap_eq, he] at hd
  have hi (i : ι) : loss (base L V f) (m i) =
      ⨅ c : ℝ, ∫ x, (m i x - c * x) ^ 2 ∂base L V f :=
    loss_eq_inf (P.mem_id i) (P.square_id i) (hm i)
  simp_rw [hd, ← hi]
  exact cost_bound (P.mem_id j) (P.square_id j) hm hv

theorem center_cost (j : ι) :
    centeredGap (base L V f) V f - gap (base L V f) V f m ∈
      Icc 0 (18 * θ ^ 2 * initial (xi (base L V f) V f) (delta (base L V f) (f j))) := by
  simpa only [base_eq, P.centered_eq, P.gap_eq, P.xi_eq, P.delta_eq] using
    P.profile.center_cost (curvature C) j

theorem comparison (j : ι)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f) :
    centeredGap (base L V f) V f - gap (base L V f) V f m ∈
      Icc 0 (6 * (3 * K) * θ ^ 2 * centeredGap (base L V f) V f) := by
  have hc := P.center_cost C j
  exact ⟨hc.1, hc.2.trans (by linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg θ)])⟩

theorem half_gap (j : ι) (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) :
    0 ≤ centeredGap (base L V f) V f ∧
      centeredGap (base L V f) V f / 2 ≤ gap (base L V f) V f m := by
  have hh := P.profile.half_gap (curvature C) j hk
  simp only [base_eq, P.centered_eq, P.gap_eq, P.xi_eq, P.delta_eq] at hh
  exact hh hs ht

theorem gap_eq_zero_iff (j : ι) (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) :
    gap (base L V f) V f m = 0 ↔ Extremal L V f m := by
  have hh := P.profile.gap_eq_zero_iff (curvature C) j hk
  simp only [base_eq, P.centered_eq, P.gap_eq, P.xi_eq, P.delta_eq] at hh
  rw [hh hs ht]
  simp (config := {contextual := true}) only [Extremal, completed_eq]

end HalfProfile

end Fibers.Stability
