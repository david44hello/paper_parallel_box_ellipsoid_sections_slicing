-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterBox
public import Fibers.BendCenterShape

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

namespace Data
variable (d : Data n) {m : ℝ → Vec n}

theorem boxVol_eq (x : ℝ) : boxVol (fun i => d.w i x) = 2^n * d.h x := by
  simp [boxVol, Finset.prod_mul_distrib, h, h₀, w]

/-- Even integrands can be recovered from the boxes over the positive half-axis. -/
theorem slicing (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    (g : Vec (n+1) → ℝ) (hg : Continuous g) (he : ∀ v, g (-v) = g v)
    (F : ℝ → ℝ) (hF : ∀ x ∈ Icc 0 (d.t+1),
      boxInt (m x) (fun i => d.w i x) (fun y => g (Fin.cons x y)) =
        boxVol (fun i => d.w i x) * F x) :
    (∫ v, (d.K m).indicator g v) = 2^(n+1) * d.raw F := by
  let f := (d.K m).indicator g
  have hi : Integrable f := (hg.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet
  let G : ℝ × Vec n → ℝ := fun p => f (Fin.cons p.1 p.2)
  let H := fun x : ℝ => ∫ y : Vec n, G (x,y)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have eq : G = f ∘ e.symm := by
    ext p
    simp only [G, Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero']
  have hG : Integrable G ((volume : Measure ℝ).prod (volume : Measure (Vec n))) := by
    rw [eq]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hH : Integrable H := hG.integral_prod_left
  have hfull : (∫ v, f v) = ∫ x, H x := by
    rw [← hmp.integral_comp' f]
    change (∫ p, (f ∘ e.symm) p) = _
    rw [← eq]
    exact integral_prod G hG
  have ev (v) : f (-v) = f v := by
    by_cases h : v ∈ d.K m
    · simp [f, h, (hs v).mp h, he]
    simp [f, h, mt (hs v).mpr h]
  have hh (x : ℝ) : H (-x) = H x := by
    unfold H
    rw [← integral_neg_eq_self (fun y : Vec n => G (-x,y)) volume]
    apply integral_congr_ae
    filter_upwards with y
    have hh' : (Fin.cons (-x) (-y) : Vec (n+1)) = -Fin.cons x y := by
      ext k
      cases k using Fin.cases <;> simp
    exact (congrArg f hh').trans (ev _)
  have hb : (Icc (-(d.t+1)) (d.t+1)).indicator H = H := by
    ext x
    by_cases hx : x ∈ Icc (-(d.t+1)) (d.t+1)
    · rw [indicator_of_mem hx]
    have hn : ¬ |x| ≤ d.t+1 := mt abs_le.mp hx
    rw [indicator_of_notMem hx]
    simp [H, G, f, d.mem_cons, hn]
  have hl : (∫ x in -(d.t+1)..0, H x) = ∫ x in (0:ℝ)..d.t+1, H x := by
    simpa only [hh, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := d.t+1) H).symm
  have hp : (∫ x in (0:ℝ)..d.t+1, H x) = 2^n * d.raw F := by
    unfold raw
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.end_pos.le]
    intro x hx
    have hh' : H x = boxInt (m x) (fun i => d.w i x) (fun y => g (Fin.cons x y)) := by
      unfold H boxInt
      apply integral_congr_ae
      filter_upwards with y
      have hy : Fin.cons x y ∈ d.K m ↔ y ∈ box (m x) (fun i => d.w i x) := by
        rw [d.mem_cons, abs_of_nonneg hx.1, and_iff_right hx.2]
        rfl
      by_cases h : y ∈ box (m x) (fun i => d.w i x)
      · exact (indicator_of_mem (hy.mpr h) g).trans (indicator_of_mem h (fun u => g (Fin.cons x u))).symm
      · exact (indicator_of_notMem (mt hy.mp h) g).trans (indicator_of_notMem h _).symm
    rw [hh', hF x hx, boxVol_eq]
    ring
  change (∫ v, f v) = _
  rw [hfull]
  calc
    _ = ∫ x in -(d.t+1)..d.t+1, H x := by
      rw [intervalIntegral.integral_of_le (by linarith [d.end_pos]), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, hb]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 0) hH.intervalIntegrable hH.intervalIntegrable, hl, hp, pow_succ]
      ring

theorem volume_eq (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m)) :
    volume.real (d.K m) = 2^(n+1)*d.p := by
  rw [← integral_indicator_one hk.measurableSet]
  exact d.slicing hk hs (fun _ => 1) continuous_const (fun _ => rfl) (fun _ => 1)
    (fun _ hx => by rw [box_one _ _ (fun i => d.w_nonneg i hx.2), mul_one])

end Data

end Fibers.BendCenter
