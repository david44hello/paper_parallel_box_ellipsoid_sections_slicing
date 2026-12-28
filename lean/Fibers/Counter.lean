-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.CounterOne
public import Fibers.CounterTwo

@[expose] public section
noncomputable section
open Real MeasureTheory Set Matrix
open scoped Matrix

namespace Fibers.Counter

/-! The two counterexamples in the closing remark of Section 2.
Each slope equality holds on the whole half-open interval. -/

open First in
/-- Removing the matrix comparison permits a violation even with both defects zero. -/
theorem without_matrix_comparison :
    let p := exampleM
    p.Regular ∧
    (∀ x ∈ p.L.axis, 0 ≤ p.D x) ∧
    (∀ x ∈ p.L.axis, 0 ≤ p.Dstar x) ∧
    (∀ᵐ x ∂volume.restrict p.L.axis, p.slopeSq x ≤ p.a x * (1 - p.a x)) ∧
    (∀ x ∈ p.L.axis, ¬ (p.M x - p.A x).PosSemidef) ∧
    (∀ x ∈ p.L.axis,
      p.mass x = s x ^ 2 ∧ p.z x = s x ∧ (p.M x).det = s x ^ 2 ∧
      p.A x = diagonal (fun i => if i = 0 then 2 / s x else 2/3 * s x) ∧
      p.avg x p.V = 0 ∧ p.D x = 0 ∧ p.Dstar x = 0 ∧ p.a x = 1/2 ∧
      (frame p x)ᵀ * p.M x * frame p x = 1 ∧
      Tangent.B p x (frame p x) = diagonal slopes ∧
      p.slopeSq x = 1/4 ∧ p.slopeSq x = p.a x * (1 - p.a x)) ∧
    IntegrableOn (fun t => p.h t * t ^ 2) p.L.axis ∧
    3 * p.avg 0 (fun t => t ^ 2) = 2 ∧ (p.A 0).det = 16/27 ∧
    p.lhs = 32/27 ∧ p.rhs = 1 ∧ p.rhs < p.lhs ∧ ¬ p.Conditions ∧ ¬ p.Comparison := by
  have eq (x : ℝ) (hx : x ∈ exampleM.L.axis) :
      exampleM.slopeSq x = exampleM.a x * (1 - exampleM.a x) := by
    rw [(slope hx.2).2.2, rate hx.2]
    norm_num
  have lt : exampleM.rhs < exampleM.lhs := by rw [values.1, values.2]; norm_num
  refine ⟨regular, fun _ hx => (defects hx.2).1.ge, fun _ hx => (defects hx.2).2.ge,
    slope_ae eq, fun _ hx => no_comparison hx.2, ?_, ?_, second, det_average,
    values.1, values.2, lt, fun hc => no_comparison regular.interval.2
      (hc.comparison 0 regular.interval), fun hc => lt.not_ge hc.2.1⟩
  · intro x hx
    obtain ⟨hn,hB,hs⟩ := slope hx.2
    exact ⟨mass hx.2, speed hx.2, First.det hx.2, tail_matrix hx.2, zero_V x,
      (defects hx.2).1, (defects hx.2).2, rate hx.2, hn, hB, hs, eq x hx⟩
  · exact (show Continuous (fun t => s t * t ^ 2) by
      unfold s; fun_prop).integrableOn_Icc.mono_set Ico_subset_Icc_self

open Second in
/-- Removing nonnegativity of the averaged defect permits a scalar violation. -/
theorem without_averaged_defect :
    let p := exampleV
    p.Regular ∧
    (∀ x ∈ p.L.axis, (p.M x - p.A x).PosSemidef) ∧
    (∀ x ∈ p.L.axis, 0 ≤ p.D x) ∧
    (∀ᵐ x ∂volume.restrict p.L.axis, p.slopeSq x ≤ p.a x * (1 - p.a x)) ∧
    (∀ x ∈ p.L.axis, p.Dstar x < 0) ∧
    (∀ x ∈ p.L.axis,
      p.mass x = 4/5 * h x * u x ∧ p.z x = 4/5 * u x ∧ (p.M x).det = u x ∧
      p.A x = diagonal (fun _ => 5/9 * u x) ∧ p.avg x p.V = V x - 1/5 ∧
      p.D x = 0 ∧ p.Dstar x = -2/5 ∧ p.a x = 1/5 ∧
      (frame p x)ᵀ * p.M x * frame p x = 1 ∧
      Tangent.B p x (frame p x) = diagonal (fun _ => 2/5) ∧
      p.slopeSq x = 4/25 ∧ p.slopeSq x = p.a x * (1 - p.a x)) ∧
    IntegrableOn (fun t => p.h t * t ^ 2) p.L.axis ∧
    p.avg 0 (fun t => t ^ 2) = 32/117 ∧ (p.A 0).det = 5/9 ∧
    p.lhs = 160/351 ∧ p.rhs = (16/25) * exp (-2/5) ∧ p.rhs < p.lhs ∧
    ¬ p.Conditions ∧ ¬ p.Comparison := by
  have eq (x : ℝ) (hx : x ∈ exampleV.L.axis) :
      exampleV.slopeSq x = exampleV.a x * (1 - exampleV.a x) := by
    rw [(slope hx.2).2.2, rate hx.2]
    norm_num
  have neg (x : ℝ) (hx : x ∈ exampleV.L.axis) : exampleV.Dstar x < 0 := by
    rw [(defects hx.2).2]
    norm_num
  refine ⟨regular, fun _ hx => comparison hx.2, fun _ hx => (defects hx.2).1.ge,
    slope_ae eq, neg, ?_, ?_, second, det_average, values.1, values.2, strict,
    fun hc => (neg 0 regular.interval).not_ge (hc.averaged 0 regular.interval),
    fun hc => strict.not_ge hc.2.1⟩
  · intro x hx
    obtain ⟨hn,hB,hs⟩ := slope hx.2
    have hd : (exampleV.M x).det = u x := by simp [exampleV]
    exact ⟨mass hx.2, speed hx.2, hd, tail_matrix hx.2, average_V hx.2,
      (defects hx.2).1, (defects hx.2).2, rate hx.2, hn, hB, hs, eq x hx⟩
  · exact (cont_h.mul (continuous_id'.pow 2)).integrableOn_Icc.mono_set Ico_subset_Icc_self

end Fibers.Counter
