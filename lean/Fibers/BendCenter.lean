-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterGeometry
public import Fibers.BendCenterBoxGap

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

/-!
# Maximization over common-bend centers

`Data` carries t, b, and their range conditions. Its set `K m` is definitionally
`Fibers.commonBend d.t d.b m`. The conclusions below use `Fibers.G`, `uniform`, and
`Sharp` from Geometry.

* `form_exists` derives the two linear pieces from convexity. The admissible
  odd extensions with zero initial shear are `center η`.
* `volume_eq` and `covariance` compute the integrals using Fubini. The blocks
  retain the linear shear, which cancels in `complement`. The determinant formula
  is `det_blocks`.
* `maximum` gives the attained maximum of exp(-G). `R_eq_iff` characterizes equality.
  `bendexplicit` gives the unnormalized formula. `R_omit` removes a constant width.
* `one_sharp` handles the one-dimensional fiber. `last_sharp` uses the two integer
  coefficient certificates when all remaining slopes except one equal one.
* `bendClaim_of_remaining` isolates the two remaining scalar estimates.
-/

namespace Data
variable (d : Data n) {m : ℝ → Vec n}

theorem gap_nonneg_of_bound (ho : d.Odd m) (hk : Body (d.K m)) (hs : Symmetric (d.K m))
    (h : d.R d.b ≤ 1) : 0 ≤ G (uniform (d.K m)) := by
  simpa using Real.exp_le_one_iff.mp ((d.bendmax ho hk hs).trans h)

theorem maximizing_form (ho : d.Odd m) (hk : Body (d.K m)) (hs : Symmetric (d.K m))
    (h : d.R d.b ≤ 1) (hg : G (uniform (d.K m)) = 0) :
    d.R d.b = 1 ∧ ∃ a η, d.Form m a η ∧ (∀ i, |η i| ≤ d.b i) ∧
      (d.t = 0 ∨ ∀ i, |η i| = d.b i) := by
  obtain ⟨a,η,hf,hη⟩ := d.form_exists hk.2.1 ho
  have hr := d.exp_eq hk.1 hs hf
  rw [hg, neg_zero, Real.exp_zero] at hr
  have e := le_antisymm h (hr.le.trans (d.R_le η hη))
  exact ⟨e, a,η,hf,hη,(d.R_eq_iff hη).mp (hr.symm.trans e.symm)⟩

theorem flat_sharp (ho : d.Odd m) (hc : Convex ℝ (d.K m)) (hb : ∀ i, d.b i = 0) :
    Sharp (d.K m) := by
  have h := d.flat_box ho hc hb
  exact ⟨(centered_gap h).ge, fun _ => h, centered_gap⟩

theorem last_sharp (hn : 2 ≤ n) (i : Fin n) (hi : d.b i ∈ Ioo (0:ℝ) 1)
    (hh : ∀ j, j ≠ i → d.b j = 1) (ho : d.Odd m) (hk : Body (d.K m))
    (hs : Symmetric (d.K m)) : Sharp (d.K m) := by
  have h := d.gap_pos_last hn i hi hh ho hk hs
  exact ⟨h.le, fun he => (h.ne' he).elim, centered_gap⟩

def single (j : Fin n) : Data 1 := ⟨d.t, fun _ => d.b j, d.ht, fun _ => d.hb j⟩

theorem R_single (j : Fin n) (hz : ∀ i, i ≠ j → d.b i = 0) :
    d.R d.b = (d.single j).R (d.single j).b := by
  have hh : d.h₀ = (d.single j).h₀ := by
    ext v
    rw [h₀, Finset.prod_eq_single j]
    · simp [h₀, single]
    · intro i _ hi
      simp [hz i hi]
    · simp
  have hr : d.raw = (d.single j).raw := by unfold raw h; rw [hh]; rfl
  have hp : d.p = (d.single j).p := by rw [p, hr]; rfl
  have ha : d.avg = (d.single j).avg := by unfold avg; rw [hp,hr]
  have hA : d.A j = (d.single j).A 0 := by rw [A, ha]; rfl
  have hB : d.B d.b = (d.single j).B (d.single j).b := by
    rw [B, Finset.sum_eq_single j, hA]
    · simp [B, single]
    · intro i _ hi
      simp [hz i hi]
    · simp
  have hprod : (∏ i, d.A i) = ∏ i, (d.single j).A i := by
    rw [Finset.prod_eq_single j, Fintype.prod_unique]
    · exact hA
    · intro i _ hi
      simp [A_eq, hz i hi]
    · simp
  rw [R, hB, hprod]
  unfold r Q T U
  rw [ha, hp]
  rfl

/-- The one-slope result with any number of additional constant-width coordinates. -/
theorem single_sharp (j : Fin n) (hz : ∀ i, i ≠ j → d.b i = 0)
    (ho : d.Odd m) (hk : Body (d.K m)) (hs : Symmetric (d.K m)) : Sharp (d.K m) := by
  have hle := (d.R_single j hz).le.trans (d.single j).one_le.1
  refine ⟨d.gap_nonneg_of_bound ho hk hs hle, ?_, centered_gap⟩
  intro hg
  obtain ⟨hR, a, η, hf, hη, he⟩ := d.maximizing_form ho hk hs hle hg
  rw [d.R_single j hz] at hR
  have hbj : d.b j = 0 ∨ d.b j = 1 := (d.single j).one_le.2.mp hR
  rcases hbj with hb|hb
  · apply d.flat_box ho hk.2.1
    intro i
    by_cases hi : i = j
    · rwa [hi]
    exact hz i hi
  rcases he with ht|h
  · obtain ⟨v,hv⟩ := d.linear_at_zero ho hk.2.1 ht
    let a' := fun i => if i = j then v i-1 else v i
    apply d.strip_box j 1 (by simp) a' hb hz
    · intro x hx
      have hZ : d.z x - d.z (-x) = x := by unfold z; rw [ht]; grind
      simp [hv x hx, a', hZ]
      ring
    · intro x hx i hi
      simp [hv x hx, a',hi,mul_comm]
  · apply d.strip_box j (η j) ((h j).trans hb) a hb hz
    · exact fun _ hx => d.full_form ho hf hx _
    · intro x hx i hi
      have h0 : η i = 0 := abs_nonpos_iff.mp ((hη i).trans_eq (hz i hi))
      simp [d.full_form ho hf hx, h0]

theorem one_sharp (D : Data 1) {M : ℝ → Vec 1}
    (ho : D.Odd M) (hk : Body (D.K M)) (hs : Symmetric (D.K M)) : Sharp (D.K M) :=
  D.single_sharp 0 (by intro i h; exact (h (Subsingleton.elim ..)).elim) ho hk hs

end Data

/-- The remaining scalar cases after eliminating the centers, zero slopes,
one-dimensional fibers and the single interior slope. This is the input to
the reduction below, separate from the unconditional center theorems. -/
def RemainingSlopes : Prop :=
  ∀ {k : ℕ} (d : Data k), 2 ≤ k → (∀ i, 0 < d.b i) →
    ((∀ i, d.b i = 1) ∨ ∃ i j, i ≠ j ∧ d.b i < 1 ∧ d.b j < 1) → d.R d.b < 1

private theorem reduce_widths (hr : RemainingSlopes) (d : Data n) :
    d.R d.b < 1 ∨ (∀ i, d.b i = 0) ∨ ∃ j, ∀ i, i ≠ j → d.b i = 0 := by
  induction n with
  | zero => exact Or.inr (Or.inl (fun i => Fin.elim0 i))
  | succ k ih =>
    by_cases h0 : ∃ i, d.b i = 0
    · obtain ⟨i,hi⟩ := h0
      rcases ih (d.dropWidth i) with h|h|⟨j,h⟩
      · exact Or.inl ((d.R_omit i hi).trans_lt h)
      · right; left
        intro l
        by_cases hl : l = i
        · rwa [hl]
        obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hl
        exact h z
      · refine Or.inr (Or.inr ⟨i.succAbove j, ?_⟩)
        intro l hl
        by_cases hli : l = i
        · rwa [hli]
        obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hli
        exact h z (fun e => hl (congrArg _ e))
    have hp (i) : 0 < d.b i :=
      lt_of_le_of_ne (d.hb i).1 (fun h => h0 ⟨i,h.symm⟩)
    cases k with
    | zero =>
      exact Or.inr (Or.inr ⟨0,fun i h => (h (by omega : i = 0)).elim⟩)
    | succ k =>
      left
      have hn : 2 ≤ k+1+1 := by omega
      by_cases h : ∀ i, d.b i = 1
      · exact hr d hn hp (.inl h)
      obtain ⟨i,hi⟩ := not_forall.mp h
      have hbi := lt_of_le_of_ne (d.hb i).2 hi
      by_cases h' : ∀ j, j ≠ i → d.b j = 1
      · exact d.last_case hn i ⟨hp i,hbi⟩ h'
      push Not at h'
      obtain ⟨j,hji,hj⟩ := h'
      exact hr d hn hp (.inr ⟨j,i,hji,lt_of_le_of_ne (d.hb j).2 hj,hbi⟩)

/-- Reduction of the supplied geometric claim to exactly the remaining slope estimates. -/
theorem bendClaim_of_remaining : RemainingSlopes → Fibers.BendClaim := by
  intro hr k _ t ht b hb m ho hk hs
  let d : Data k := ⟨t,b,ht,hb⟩
  rcases reduce_widths hr d with h|h|⟨i,h⟩
  · have hpos : 0 < G (uniform (d.K m)) := by
      simpa using Real.exp_lt_one_iff.mp ((d.bendmax (m := m) ho hk hs).trans_lt h)
    exact ⟨hpos.le, fun he => (hpos.ne' he).elim, centered_gap⟩
  · exact d.flat_sharp (m := m) ho hk.2.1 h
  · exact d.single_sharp (m := m) i h ho hk hs

end Fibers.BendCenter
