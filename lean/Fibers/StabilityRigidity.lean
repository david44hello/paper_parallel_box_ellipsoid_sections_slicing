-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityGap

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L θ K : ℝ} {V : ℝ → ℝ} {f m : ι → ℝ → ℝ}

/-- Equality profiles on the positive half in the original coordinates. -/
def Extremal (L : ℝ) (V : ℝ → ℝ) (f m : ι → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ico 0 L, V x = 0) ∧ (∀ i, ∃ c : ℝ, ∀ x ∈ Ico 0 L, m i x = c * x) ∧
  ((∀ i, ∀ x ∈ Ico 0 L, f i x = 1) ∨
    ∃ j, (∀ x ∈ Ico 0 L, f j x = 1 - x / L) ∧ (∀ i, i ≠ j → ∀ x ∈ Ico 0 L, f i x = 1))

namespace Profile

variable (P : Profile L V f)
include P

theorem vanishes (j : ι) {g : ℝ → ℝ} (hi : Integrable g (base L V f))
    (hc : ContinuousOn g (Ioo 0 L)) (hn : ∀ x ∈ Ioo 0 L, 0 ≤ g x)
    (h0 : g 0 = 0) (he : (∫ x, g x ∂base L V f) ≤ 0) :
    ∀ x ∈ Ico 0 L, g x = 0 := by
  have hnn : 0 ≤ᵐ[base L V f] g := (P.width j).supp.mono hn
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm he (integral_nonneg_of_ae hnn))
  have hv : g =ᵐ[volume.restrict (Ioo 0 L)] 0 := (P.width j).ae_iff.mp ha
  have hpoint := Measure.eqOn_open_of_ae_eq hv isOpen_Ioo hc continuousOn_const
  intro x hx
  rcases hx.1.eq_or_lt with e | e
  · exact e ▸ h0
  exact hpoint ⟨e, hx.2⟩

theorem flat (i : ι) (hz : delta (base L V f) (f i) ≤ 0) :
    ∀ x ∈ Ico 0 L, f i x = 1 := by
  have W := P.width i
  have := W.prob
  have hh := P.vanishes i (g := deficit (f i)) (W.mem_deficit.integrable (by norm_num))
    (continuousOn_const.sub ((P.cont i).mono Ioo_subset_Icc_self))
    (fun x hx => sub_nonneg.mpr (W.range x hx).2) (by simp [deficit, P.init])
    (W.mean_deficit.1.trans hz)
  exact fun x hx => (sub_eq_zero.mp (hh x hx)).symm

theorem affine (i : ι) (hd : delta (base L V f) (f i) = 1)
    (hl : loss (base L V f) (deficit (f i)) = 0) :
    ∀ x ∈ Ico 0 L, f i x = 1 - x / L := by
  have W := P.width i
  have he := Width.sq_eq (base L V f) (f i)
  rw [hd] at he
  unfold square base at he
  rw [W.expectation] at he
  obtain ⟨d, h1, h2, h3⟩ := W.derivative
  have Q := W.quantile h1 h2 h3
  have hi := Q.peak ⟨P.len.le, le_rfl⟩
  rw [W.mean, he, Width.excess, P.mass] at hi
  have hf : f i L = 0 := by nlinarith [sq_nonneg (f i L)]
  let μ := base L V f
  let c := fit μ (deficit (f i))
  have hx : MemLp id 2 μ := W.mem_id
  have hh := residual_mem hx (g := deficit (f i)) W.mem_deficit
  have hr : ContinuousOn (fun x => (deficit (f i) x - c * x) ^ 2) (Icc 0 L) :=
    ((continuousOn_const.sub (P.cont i)).sub (continuousOn_const.mul continuousOn_id)).pow 2
  have hv := P.vanishes i (g := fun x => (deficit (f i) x - c * x) ^ 2)
    hh.integrable_sq (hr.mono Ioo_subset_Icc_self) (fun _ _ => sq_nonneg _)
    (by simp [deficit, P.init]) hl.le
  have hc : EqOn (fun x => (deficit (f i) x - c * x) ^ 2) (fun _ => 0) (Icc 0 L) :=
    EqOn.of_subset_closure (fun {x} hx => hv x hx) hr continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico P.len.ne])
  have ht : (deficit (f i) L - c * L) ^ 2 = 0 := hc ⟨P.len.le, le_rfl⟩
  rw [sq_eq_zero_iff, deficit, hf] at ht
  intro x hx'
  have hu := hv x hx'
  rw [sq_eq_zero_iff, deficit] at hu
  have hcx : x / L = c * x := by
    rw [div_eq_iff P.len.ne']
    linear_combination x * ht
  linarith

theorem rigidity (C : Curvature L θ f m) (j : ι) (hk : 0 < K)
    (hs : initial (xi (base L V f) V f) (delta (base L V f) (f j)) ≤
      K * centeredGap (base L V f) V f)
    (ht : 6 * (3 * K) * θ ^ 2 ≤ 1 / 2) (hz : gap (base L V f) V f m = 0) :
    Extremal L V f m := by
  obtain ⟨h0, hc⟩ := P.zero_gap C j hk hs ht hz
  rw [h0, mul_zero] at hs
  have hsum : ∑ i, loss (base L V f) (deficit (f i)) ≤ 0 := by
    linarith only [hs, P.width_losses j]
  have hj : loss (base L V f) (deficit (f j)) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun i _ => loss_nonneg (base L V f) (deficit (f i)))
      (Finset.mem_univ j)).trans hsum) (loss_nonneg _ _)
  have hv := P.V_nonneg j
  have hn (i : ι) : 0 ≤ delta (base L V f) (f i) := (P.width i).delta_bounds.1
  have ho := Finset.sum_nonneg (s := Finset.univ.erase j) (fun i _ => hn i)
  have hd := hn j
  have he := sq_nonneg (1 - delta (base L V f) (f j))
  unfold initial xi at hs
  rw [← Finset.add_sum_erase Finset.univ (fun i => delta (base L V f) (f i))
    (Finset.mem_univ j)] at hs
  have hw := P.convex.continuousOn_interior
  rw [interior_Ico] at hw
  have hV := P.vanishes j P.int_V hw (fun _ hx => P.nonneg (Ioo_subset_Ico_self hx))
    P.zero (by split at hs <;> linarith only [ho, hd, he, hs])
  have hrest (i : ι) (hi : i ≠ j) := P.flat i (by
    have hh := Finset.single_le_sum (s := Finset.univ.erase j) (fun k _ => hn k)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    split at hs <;> linarith only [hh, hd, he, hs, hv])
  refine ⟨hV, hc, ?_⟩
  split at hs
  · left
    intro i
    by_cases hi : i = j
    · subst i; exact P.flat j (by linarith only [hs, hv, ho])
    exact hrest i hi
  right
  have hx : (1 - delta (base L V f) (f j)) ^ 2 = 0 := by linarith only [hv, he, hs, ho]
  exact ⟨j, P.affine j (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)).symm hj, hrest⟩

end Profile

end Fibers.Stability
