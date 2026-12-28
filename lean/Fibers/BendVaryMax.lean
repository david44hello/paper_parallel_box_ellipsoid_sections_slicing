-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenter
public import Fibers.BendVaryCompact
public import Fibers.BendVaryUnit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

structure Extremal (d : Data n) : Prop where
  dim : 2 ≤ n
  pos : ∀ i, 0 < d.b i
  large : 1 ≤ d.R d.b
  maximum : Maximizes d

/-- At a strict counterexample a zero-width-slope face may contain every maximizer.
Pass to a smaller dimension in that case. -/
theorem extremal_of_gt (d : Data n) (hn : 1 ≤ n) (h : 1 < d.R d.b) :
    ∃ k ≤ n, ∃ e : Data k, Extremal e := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact (h.not_ge d.one_le.1).elim
    obtain ⟨e, he, hm⟩ := exists_max_of_gt d hn h
    by_cases hz : ∃ i, e.b i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [e.R_omit i hi] at hm
      obtain ⟨k, hk, ha⟩ := ih (e.dropWidth i) (by omega) hm
      exact ⟨k, by omega, ha⟩
    exact ⟨n+1, le_rfl, e, by omega,
      fun i => lt_of_le_of_ne (e.hb i).1 (fun h => hz ⟨i,h.symm⟩), hm.le, he⟩

/-- In the equality case we keep the given vector unless a strictly larger
value occurs. This avoids losing positive slopes at infinity or on a face. -/
theorem extremal_of_ge (d : Data n) (hn : 2 ≤ n) (hb : ∀ i, 0 < d.b i)
    (h : 1 ≤ d.R d.b) : ∃ k ≤ n, ∃ e : Data k, Extremal e := by
  by_cases hm : Maximizes d
  · exact ⟨n, le_rfl, d, hn, hb, h, hm⟩
  obtain ⟨e, he⟩ := not_forall.mp hm
  exact extremal_of_gt e (by omega) (h.trans_lt (lt_of_not_ge he))

def Interior (d : Data n) (i : Fin n) : Prop := d.b i ∈ Ioo (0:ℝ) 1

def TwoInterior (d : Data n) : Prop := ∃ i j, i ≠ j ∧ Interior d i ∧ Interior d j

/-- The unit calculation and the one-exception certificate leave at least two
distinct indices, whose slopes may coincide. -/
theorem Extremal.two_interior {d : Data n} (h : Extremal d) : TwoInterior d := by
  by_cases hu : ∀ i, d.b i = 1
  · exact ((unit_R_lt d h.dim hu).not_ge h.large).elim
  obtain ⟨i, hi⟩ := not_forall.mp hu
  have hi' : Interior d i := ⟨h.pos i, lt_of_le_of_ne (d.hb i).2 hi⟩
  by_cases hs : ∀ j, j ≠ i → d.b j = 1
  · exact ((d.last_case h.dim i hi' hs).not_ge h.large).elim
  push Not at hs
  obtain ⟨j, hj, hj'⟩ := hs
  exact ⟨i, j, hj.symm, hi', h.pos j, lt_of_le_of_ne (d.hb j).2 hj'⟩

theorem remaining_iff_no_extremal :
    RemainingSlopes ↔ ∀ {n : ℕ} (d : Data n), ¬ Extremal d := by
  constructor
  · intro hr n d h
    obtain ⟨i,j,hij,hi,hj⟩ := h.two_interior
    exact (hr d h.dim h.pos (.inr ⟨i,j,hij,hi.2,hj.2⟩)).not_ge h.large
  intro hex n d hn hb _
  by_contra! h
  obtain ⟨k, _, e, he⟩ := extremal_of_ge d hn hb h
  exact hex e he

end Fibers.BendVary
