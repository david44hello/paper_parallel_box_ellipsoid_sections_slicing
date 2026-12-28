-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendVarySign

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

/-- Single-coordinate derivative on the ambient vector space. -/
def partialSlope (t : ℝ) (b : Vec n) (i : Fin n) :=
  deriv (fun v => objective t (Function.update b i v)) (b i)

theorem partialSlope_eq (d : Data n) (i : Fin n) :
    partialSlope d.t d.b i = deriv (coord d i) (d.b i) := rfl

private theorem partialSlope_fderiv (t : ℝ) (b : Vec n) (i : Fin n)
    (h : DifferentiableAt ℝ (objective t) b) :
    partialSlope t b i = fderiv ℝ (objective t) b (Pi.single i 1) := by
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq (b i)
    (hasDerivAt_update b i (b i)) (by simp)).deriv

theorem splitVec_deriv (d : Data n) {i j : Fin n} (hij : i ≠ j) (x : ℝ) :
    HasDerivAt (splitVec d i j) (Pi.single i 1 - Pi.single j 1) x := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hki : k = i
  · subst k
    simpa [splitVec, Pi.single_eq_of_ne hij] using (hasDerivAt_id' x).const_add (d.b i)
  by_cases hkj : k = j
  · subst k
    simpa [splitVec,hki, Pi.single_eq_of_ne hki] using (hasDerivAt_id' x).const_sub (d.b j)
  simpa [splitVec,hki,hkj, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using
    (hasDerivAt_const x (d.b k))

theorem deriv_split (d : Data n) {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ x in 𝓝 (0:ℝ), deriv (split d i j) x =
      partialSlope d.t (splitVec d i j x) i - partialSlope d.t (splitVec d i j x) j := by
  have hc : ContDiffAt ℝ 2 (objective d.t) d.b :=
    (objective_contDiffAt d).comp d.b
      (show ContDiffAt ℝ 2 (fun b : Vec n => (d.t,b)) d.b by fun_prop)
  have ht : Tendsto (splitVec d i j) (𝓝 0) (𝓝 d.b) := by
    simpa [ContinuousAt] using (splitVec_deriv d hij 0).continuousAt
  filter_upwards [ht.eventually (hc.eventually (by norm_num))] with x hx
  have h := hx.differentiableAt (by norm_num)
  rw [partialSlope_fderiv _ _ _ h, partialSlope_fderiv _ _ _ h, ← map_sub]
  exact (h.hasFDerivAt.comp_hasDerivAt x (splitVec_deriv d hij x)).deriv

/-- Differentiating the difference of the two partials kills the derivative
in the common first argument. -/
theorem cancel_common {g : ℝ × ℝ → ℝ} {v : ℝ}
    (hg : DifferentiableAt ℝ g (0,v)) :
    HasDerivAt (fun x => g (x,v+x) - g (x,v-x))
      (2 * deriv (fun w => g (0,w)) v) 0 := by
  have h₁ := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).const_add v)) (by simp)
  have h₂ := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).const_sub v)) (by simp)
  have h₃ : deriv (fun w => g (0,w)) v = fderiv ℝ g (0,v) (0,1) :=
    (hg.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v (0:ℝ)).prodMk (hasDerivAt_id' v))).deriv
  have he : ((1,1) : ℝ × ℝ) - (1,-1) = (2:ℝ) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
    ring
  have h := h₁.sub h₂
  rw [← map_sub, he, map_smul, smul_eq_mul, ← h₃] at h
  exact h

def A (d : Data n) (v : ℝ) : ℝ := 1 - 2*v*d.S + v^2*d.T

theorem A_slope (d : Data n) (i : Fin n) : A d (d.b i) = d.A i := (d.A_eq i).symm

/-- A common differentiable expression for both partials in a neighbourhood
of the equal slopes. At zero displacement its restriction is -F/A. -/
def SplitRepresentation (d : Data n) (i j : Fin n) (F : ℝ → ℝ) : Prop :=
  ∃ g : ℝ × ℝ → ℝ, DifferentiableAt ℝ g (0,d.b i) ∧
    (∀ᶠ x in 𝓝 (0:ℝ),
      partialSlope d.t (splitVec d i j x) i = g (x,d.b i+x) ∧
      partialSlope d.t (splitVec d i j x) j = g (x,d.b j-x)) ∧
    (∀ᶠ v in 𝓝 (d.b i), g (0,v) = -F v / A d v)

theorem split_formula {d : Data n} {i j : Fin n} {F : ℝ → ℝ}
    (hij : i ≠ j) (he : d.b i = d.b j) (hz : F (d.b i) = 0)
    (hd : DifferentiableAt ℝ F (d.b i)) (hr : SplitRepresentation d i j F) :
    deriv (deriv (split d i j)) 0 = -2 * deriv F (d.b i) / d.A i := by
  obtain ⟨g,hg,hg₁,hg₂⟩ := hr
  have h : HasDerivAt (deriv (split d i j)) (2 * deriv (fun w => g (0,w)) (d.b i)) 0 := by
    apply (cancel_common hg).congr_of_eventuallyEq
    filter_upwards [deriv_split d hij, hg₁] with x hx h₁
    rw [hx, h₁.1, h₁.2, ← he]
  rw [h.deriv, Filter.EventuallyEq.deriv_eq (show
    (fun w => g (0,w)) =ᶠ[𝓝 (d.b i)] (fun w => -F w / A d w) from hg₂)]
  have ha : DifferentiableAt ℝ (A d) (d.b i) := by unfold A; fun_prop
  have hp := d.A_pos i
  change 2 * deriv (-F / A d) (d.b i) = _
  rw [((hd.hasDerivAt.neg).div ha.hasDerivAt (by rw [A_slope]; exact hp.ne')).deriv]
  simp only [Pi.neg_apply, hz, A_slope]
  field_simp
  ring

theorem formulas_of_representation {d : Data n} {F : ℝ → ℝ}
    (hc : Conditions d) (hs : Signs d F)
    (h₁ : ∀ i, deriv (coord d i) (d.b i) = -F (d.b i) / d.A i)
    (hr : ∀ i j, i ≠ j → Interior d i → Interior d j → d.b i = d.b j →
      SplitRepresentation d i j F) : Formulas d F := by
  refine ⟨h₁, ?_⟩
  intro i j hij hi hj he
  have hz := h₁ i
  rw [(hc.stationary i hi).deriv, eq_div_iff (d.A_pos i).ne', zero_mul] at hz
  exact split_formula hij he (neg_eq_zero.mp hz.symm) (hs.diff _ hi) (hr i j hij hi hj he)

end Fibers.BendVary
