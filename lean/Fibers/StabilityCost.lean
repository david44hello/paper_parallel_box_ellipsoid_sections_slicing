-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityProfile
public import Fibers.StabilityMatrix

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

variable {ι : Type*} [Fintype ι] {L θ : ℝ} {V : ℝ → ℝ} {f m : ι → ℝ → ℝ}

/-- The quantity ξ(0). -/
def xi (μ : Measure ℝ) (V : ℝ → ℝ) (f : ι → ℝ → ℝ) :=
  2 * (∫ x, V x ∂μ) + ∑ i, delta μ (f i)

/-- Right-hand side in the initial slack estimate, with d the largest ordinary deficit.
The estimates below actually work with any chosen index. -/
def initial (ξ d : ℝ) := if d < 3 / 4 then ξ else ξ - d + (1 - d) ^ 2

/-- The positive-half version of the curvature condition. -/
structure Curvature (L θ : ℝ) (f m : ι → ℝ → ℝ) : Prop where
  zero : ∀ i, m i 0 = 0
  plus : ∀ i, ConvexOn ℝ (Ico 0 L) (fun x => θ * deficit (f i) x + m i x)
  minus : ∀ i, ConvexOn ℝ (Ico 0 L) (fun x => θ * deficit (f i) x - m i x)

namespace Profile

variable (P : Profile L V f) [DecidableEq ι]

include P

theorem V_nonneg (j : ι) : 0 ≤ ∫ x, V x ∂base L V f := by
  apply integral_nonneg_of_ae
  filter_upwards [(P.width j).supp] with x hx
  exact P.nonneg (Ioo_subset_Ico_self hx)

theorem dominant_loss (j : ι) :
    loss (base L V f) (deficit (f j)) ≤ 2 * (1 - delta (base L V f) (f j)) ^ 2 +
      2 * (xi (base L V f) V f - delta (base L V f) (f j)) := by
  have W := P.width j
  have he := Width.sq_eq (base L V f) (f j)
  unfold square at he
  rw [show base L V f = law L (density V f) from rfl, W.expectation] at he
  have hi := W.dominant W.delta_bounds he P.submul
  have hl := loss_le W.mem_id W.square_id W.mem_deficit (1 / 2)
  rw [square, W.expectation] at hl
  have hd := P.other_mean j
  unfold base at hd ⊢
  rw [W.expectation (fun x => 1 - other L V f j x)] at hd
  apply (hl.trans hi).trans
  unfold xi
  rw [← Finset.add_sum_erase Finset.univ (fun i => delta (law L (density V f)) (f i))
    (Finset.mem_univ j)]
  linarith only [hd]

/-- Section 5, the sum of fitted width losses. -/
theorem width_losses (j : ι) :
    ∑ i, loss (base L V f) (deficit (f i)) ≤
      3 * initial (xi (base L V f) V f) (delta (base L V f) (f j)) := by
  have hv := P.V_nonneg j
  have ho (i : ι) : loss (base L V f) (deficit (f i)) ≤ delta (base L V f) (f i) :=
    (P.width i).ordinary
  have hn (i : ι) : 0 ≤ delta (base L V f) (f i) := (P.width i).delta_bounds.1
  unfold initial
  split
  · have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ho i)
    have hd := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
    unfold xi
    linarith only [ht, hd, hv]
  have hd := P.dominant_loss j
  have hs := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => ho i)
  have hk := Finset.sum_nonneg (s := Finset.univ.erase j) (fun i _ => hn i)
  unfold xi at *
  rw [← Finset.add_sum_erase Finset.univ (fun i => delta (base L V f) (f i))
    (Finset.mem_univ j)] at hd ⊢
  rw [← Finset.add_sum_erase Finset.univ (fun i => loss (base L V f) (deficit (f i)))
    (Finset.mem_univ j)]
  linarith only [hv, hd, hs, hk, sq_nonneg (1 - delta (base L V f) (f j))]

variable (C : Curvature L θ f m)
include C

omit [DecidableEq ι] in
theorem center_cont (i : ι) : ContinuousOn (m i) (Ioo 0 L) := by
  have hi := (C.plus i).continuousOn_interior
  rw [interior_Ico] at hi
  have hg : ContinuousOn (fun x => θ * deficit (f i) x) (Ioo 0 L) :=
    continuousOn_const.mul (continuousOn_const.sub ((P.cont i).mono Ioo_subset_Icc_self))
  apply (hi.sub hg).congr
  intro x _
  simp

theorem center_mem (i : ι) : MemLp (m i) 2 (base L V f) := by
  let b := L / 2
  have hb : b ∈ Ioo 0 L := ⟨half_pos P.len, half_lt_self P.len⟩
  have h0 : (0 : ℝ) ∈ Ico 0 L := ⟨le_rfl, P.len⟩
  have hdef (x : ℝ) (hx : x ∈ Ioo 0 L) : deficit (f i) x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((P.width i).range x hx).2, sub_le_self _ (P.pos i x hx).le⟩
  apply (P.width i).mem (P.center_cont C i) (C := (|θ| * L + |m i b| * L) / b)
  intro x hx
  have hcross := cross_sq_le (g := deficit (f i)) (m := m i) h0
    (by simp [deficit, P.init]) (C.zero i) (C.plus i) (C.minus i)
    (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hb) hx.1.le hb.1.le
  rw [← mul_pow, sq_le_sq, abs_mul θ] at hcross
  have hg : |b * deficit (f i) x - deficit (f i) b * x| ≤ L := by
    have h1 := mul_le_of_le_one_right hb.1.le (hdef x hx).2
    have h2 := mul_le_of_le_one_left hx.1.le (hdef b hb).2
    have h3 := mul_nonneg hb.1.le (hdef x hx).1
    have h4 := mul_nonneg (hdef b hb).1 hx.1.le
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4, hx.2, hb.2]
  rw [le_div_iff₀ hb.1, mul_comm]
  calc
    _ = |b * m i x| := by rw [abs_mul, abs_of_pos hb.1]
    _ ≤ |b * m i x - m i b * x| + |m i b * x| := by
      simpa only [sub_add_cancel] using abs_add_le (b * m i x - m i b * x) (m i b * x)
    _ ≤ _ := add_le_add (hcross.trans (mul_le_mul_of_nonneg_left hg (abs_nonneg _))) (by
      rw [abs_mul, abs_of_pos hx.1]
      exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _))

theorem center_loss (i : ι) :
    loss (base L V f) (m i) ≤ θ ^ 2 * loss (base L V f) (deficit (f i)) := by
  have W := P.width i
  apply center_loss_le (s := Ico 0 L) ⟨le_rfl, P.len⟩ _ W.mem_id W.square_id
    W.mem_deficit (P.center_mem C i) (by simp [deficit, P.init]) (C.zero i) (C.plus i) (C.minus i)
  filter_upwards [W.supp] with x hx
  exact ⟨Ioo_subset_Ico_self hx, hx.1.le⟩

theorem center_losses :
    ∑ i, loss (base L V f) (m i) ≤ θ ^ 2 * ∑ i, loss (base L V f) (deficit (f i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => P.center_loss C i

theorem curvature_cost (j : ι) :
    cost (base L V f) (fun i => 1 + delta (base L V f) (f i)) m ∈
      Icc 0 (18 * θ ^ 2 * initial (xi (base L V f) V f) (delta (base L V f) (f j))) := by
  have hpos (i : ι) : 0 < 1 + delta (base L V f) (f i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (P.width i).delta_bounds.1
  have hc := cost_bound (P.width j).mem_id (P.width j).square_id (P.center_mem C) hpos
  refine ⟨hc.1, hc.2.trans ?_⟩
  have hv : ∑ i, (1 + delta (base L V f) (f i)) * loss (base L V f) (m i) ≤
      2 * ∑ i, loss (base L V f) (m i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by linarith [(show delta (base L V f) (f i) ≤ 1 from (P.width i).delta_bounds.2)])
      (loss_nonneg _ _)
  have hs := P.center_losses C
  have hw := mul_le_mul_of_nonneg_left (P.width_losses j) (sq_nonneg θ)
  unfold base at hv hs hw ⊢
  linarith only [hv, hs, hw]

end Profile

end Fibers.Stability
