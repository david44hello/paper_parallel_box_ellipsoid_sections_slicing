-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientIntegral

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

variable (d : Data n) {i j : Fin n}

private theorem feasible (hi : Interior d i) (hj : Interior d j) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ k, splitVec d i j x k ∈ Icc (0:ℝ) 1 := by
  have hp : ∀ᶠ x : ℝ in 𝓝 0, d.b i+x ∈ Icc (0:ℝ) 1 :=
    (show ContinuousAt (fun x => d.b i+x) 0 by fun_prop).eventually
      (Icc_mem_nhds (by simpa using hi.1) (by simpa using hi.2))
  have hn : ∀ᶠ x : ℝ in 𝓝 0, d.b j-x ∈ Icc (0:ℝ) 1 :=
    (show ContinuousAt (fun x => d.b j-x) 0 by fun_prop).eventually
      (Icc_mem_nhds (by simpa using hj.1) (by simpa using hj.2))
  filter_upwards [hp,hn] with x hx hy
  intro k
  by_cases hki : k = i
  · simpa [splitVec,hki] using hx
  by_cases hkj : k = j
  · subst k
    simpa [splitVec,hki] using hy
  simpa [splitVec,hki,hkj] using d.hb k

private theorem family (hi : Interior d i) (hj : Interior d j) :
    ∃ e : ℝ → Data n, e 0 = d ∧ SmoothAt e 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), (e x).t = d.t ∧ (e x).b = splitVec d i j x := by
  let e : ℝ → Data n := fun x =>
    if hx : ∀ k, splitVec d i j x k ∈ Icc (0:ℝ) 1 then
      ⟨d.t, splitVec d i j x, d.ht, hx⟩ else d
  have he : ∀ᶠ x in 𝓝 (0:ℝ), (e x).t = d.t ∧ (e x).b = splitVec d i j x := by
    filter_upwards [feasible d hi hj] with x hx
    simp only [e, dite_eq_left hx, and_self]
  refine ⟨e, ?_, ⟨?_,?_⟩, he⟩
  · have hz := (feasible d hi hj).self_of_nhds
    simp only [e, dite_eq_left hz]
    congr 1
    exact split_zero d i j
  · exact (contDiffAt_const (c := d.t)).congr_of_eventuallyEq (he.mono fun _ h => h.1)
  · have hc : ContDiffAt ℝ 2 (splitVec d i j) 0 := by
      apply contDiffAt_pi.mpr
      intro k
      unfold splitVec
      split_ifs <;> fun_prop
    exact hc.congr_of_eventuallyEq (he.mono fun _ h => h.2)

theorem F_diff_at_slope (hi : Interior d i) : DifferentiableAt ℝ (F d) (d.b i) := by
  have hs : SmoothAt (fun _ => d) 0 := ⟨contDiffAt_const, contDiffAt_const⟩
  have hd := F_diff hs hi (by rw [A_slope]; exact (d.A_pos i).ne')
  have hh := hd.comp (d.b i) (show DifferentiableAt ℝ (fun v => ((0:ℝ),v)) (d.b i) by fun_prop)
  exact hh

/-- The common data in the two partial derivatives are the actual moments
of the perturbed law. Their contribution cancels in the difference. -/
theorem representation (hij : i ≠ j) (hi : Interior d i) (hj : Interior d j) :
    SplitRepresentation d i j (F d) := by
  obtain ⟨e, he, hs, hp⟩ := family d hi hj
  let g := fun p : ℝ × ℝ => -F (e p.1) p.2 / A (e p.1) p.2
  have ha : A (e 0) (d.b i) ≠ 0 := by rw [he, A_slope]; exact (d.A_pos i).ne'
  have hg : DifferentiableAt ℝ g (0,d.b i) := by
    have hf := F_diff hs hi ha
    have hA := A_diff hs (d.b i)
    unfold g
    fun_prop (disch := exact ha)
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hp] with x hx
    have hk (k) : partialSlope d.t (splitVec d i j x) k = g (x,splitVec d i j x k) := by
      unfold g
      rw [← hx.1, ← hx.2, partialSlope_eq, first_identity, A_slope]
    constructor
    · simpa [splitVec] using hk i
    · simpa [splitVec,hij.symm] using hk j
  · exact Eventually.of_forall fun v => by simp [g, he]

theorem formulas (hc : Conditions d) : Formulas d (F d) := by
  refine ⟨first_identity d, ?_⟩
  intro i j hij hi hj he
  have hz := first_identity d i
  rw [(hc.stationary i hi).deriv, eq_div_iff (d.A_pos i).ne', zero_mul] at hz
  exact split_formula hij he (neg_eq_zero.mp hz.symm) (F_diff_at_slope d hi)
    (representation d hij hi hj)

end Fibers.BendVary.Gradient
