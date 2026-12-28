-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Widths

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Fibers.Profile
open Clock
variable {n : ℕ} {p : Profile n}

theorem determinant_ac (hm : ∀ i j, p.L.localAC (fun t => p.M t i j)) :
    p.L.localAC (fun t => (p.M t).det) := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
      (hf : ∀ i, p.L.localAC (f i)) :
      p.L.localAC (fun t => ∑ i ∈ s, f i t) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact fun t ht => (hf i t ht).add (ih t ht)
  simp only [Matrix.det_apply']
  refine hsum Finset.univ (fun (σ : Equiv.Perm (Fin n)) (t : ℝ) =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, p.M t (σ i) i) ?_
  intro σ
  exact (Length.localAC.const _).mul (Length.localAC.prod _
    (fun i t => p.M t (σ i) i) (fun _ => hm _ _))

theorem radial_ac (hv : p.L.localAC p.V)
    (hp : ∀ x ∈ p.L.axis, (p.M x).PosDef)
    (hm : ∀ i j, p.L.localAC (fun t => p.M t i j)) (hr : p.Radial) : p.L.localAC p.h := by
  have hs : p.L.localAC (fun t => sqrt (p.M t).det) := by
    intro x hx
    let f (t : ℝ) := (p.M t).det
    have hf : AbsolutelyContinuousOnInterval f 0 x := determinant_ac hm _ hx
    obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn nonempty_uIcc hf.continuousOn
    obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn nonempty_uIcc hf.continuousOn
    have hu' : u ∈ p.L.axis := Length.initial hx (by simpa [min_eq_left (axis_nonneg hx),max_eq_right (axis_nonneg hx)] using hu)
    have hd : ContDiffOn ℝ 1 Real.sqrt (Icc (f u) (f v)) :=
      contDiffOn_id.sqrt fun _ ht => ((hp u hu').det_pos.trans_le ht.1).ne'
    obtain ⟨_,hl⟩ := hd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
    exact hl.comp_absolutelyContinuousOnInterval (fun _ ht => ⟨hmin ht, hmax ht⟩) hf
  intro x hx
  apply ((hv.neg.exp.mul hs) x hx).congr
  rw [uIcc_of_le (axis_nonneg hx)]
  exact fun t ht => (hr.density t (Length.initial hx ht)).symm

/-- Proposition 3.1. The density and its regularity are derived from
the potential and the positive definite matrix on every compact initial interval. -/
theorem radial_comparison (hn : 0 < n) (hl : p.L.valid)
    (hp : ∀ x ∈ p.L.axis, (p.M x).PosDef)
    (hv : p.L.localAC p.V) (hm : ∀ i j, p.L.localAC (fun t => p.M t i j))
    (hi : IntegrableOn (fun t => p.h t * (1 + |p.V t| + (p.M t).trace)) p.L.axis)
    (hr : p.Radial) : p.Conditions ∧ p.Comparison := by
  have hpos (t) (ht : t ∈ p.L.axis) : 0 < p.h t := by
    rw [hr.density t ht]
    exact mul_pos (exp_pos _) (sqrt_pos.mpr (hp t ht).det_pos)
  exact concave_radii _ p ⟨hn,hl,hpos,hp,radial_ac hv hp hm hr,hv,hm,hi⟩ hr

end Fibers.Profile
