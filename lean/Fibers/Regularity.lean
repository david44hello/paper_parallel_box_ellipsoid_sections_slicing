-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Kinematics

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Matrix
namespace Fibers.Global

namespace RayAC

variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : RayAC (fun _ => a) 0 :=
  fun _ _ => (LipschitzWith.const a).lipschitzOnWith.absolutelyContinuousOnInterval

theorem add (hf : RayAC f 0) (hg : RayAC g 0) : RayAC (fun t => f t + g t) 0 :=
  fun t ht => (hf t ht).add (hg t ht)

theorem sub (hf : RayAC f 0) (hg : RayAC g 0) : RayAC (fun t => f t - g t) 0 :=
  fun t ht => (hf t ht).sub (hg t ht)

theorem mul (hf : RayAC f 0) (hg : RayAC g 0) : RayAC (fun t => f t * g t) 0 :=
  fun t ht => (hf t ht).mul (hg t ht)

theorem smooth (hf : RayAC f 0) (hp : ∀ t, 0 ≤ t → 0 < f t)
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) : RayAC (fun t => g (f t)) 0 := by
  intro b hb
  have hc := (hf b hb).continuousOn
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn nonempty_uIcc hc
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn nonempty_uIcc hc
  have h0 : 0 < f u := hp _ ((min_eq_left hb).symm.le.trans hu.1)
  have hd := hg.mono (show Icc (f u) (f v) ⊆ Ioi 0 from fun y hy => h0.trans_le hy.1)
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun _ hx => ⟨hmin hx,hmax hx⟩) (hf b hb)

theorem inv (hf : RayAC f 0) (hp : ∀ t, 0 ≤ t → 0 < f t) : RayAC (fun t => (f t)⁻¹) 0 :=
  hf.smooth (g := fun x => x⁻¹) hp (contDiffOn_id.inv fun _ hx => (mem_Ioi.mp hx).ne')

theorem log (hf : RayAC f 0) (hp : ∀ t, 0 ≤ t → 0 < f t) :
    RayAC (fun t => Real.log (f t)) 0 :=
  hf.smooth (g := Real.log) hp (contDiffOn_id.log fun _ hx => (mem_Ioi.mp hx).ne')

theorem div (hf : RayAC f 0) (hg : RayAC g 0) (hp : ∀ t, 0 ≤ t → 0 < g t) :
    RayAC (fun t => f t / g t) 0 := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hp)

theorem sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ) (h : ∀ i, RayAC (u i) 0) :
    RayAC (fun t => ∑ i ∈ s, u i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem prod {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ) (h : ∀ i, RayAC (u i) 0) :
    RayAC (fun t => ∏ i ∈ s, u i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

end RayAC

variable {d : ℕ} {A B : ℝ → Mat d}

def MatrixAC (A : ℝ → Mat d) : Prop := ∀ i j, RayAC (fun t => A t i j) 0

theorem MatrixAC.det (hA : MatrixAC A) : RayAC (fun t => (A t).det) 0 := by
  simp only [Matrix.det_apply']
  refine RayAC.sum Finset.univ (fun (σ : Equiv.Perm (Fin d)) (t : ℝ) =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A t (σ i) i) ?_
  intro σ
  exact (RayAC.const _).mul (RayAC.prod _ (fun i t => A t (σ i) i) (fun _ => hA _ _))

theorem MatrixAC.mul (hA : MatrixAC A) (hB : MatrixAC B) :
    MatrixAC (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact RayAC.sum _ (fun k t => A t i k * B t k j) (fun k => (hA i k).mul (hB k j))

theorem MatrixAC.trace (hA : MatrixAC A) : RayAC (fun t => (A t).trace) 0 :=
  RayAC.sum _ (fun i t => A t i i) (fun i => hA i i)

theorem MatrixAC.inv (hA : MatrixAC A) (hp : ∀ t, 0 ≤ t → 0 < (A t).det) :
    MatrixAC (fun t => (A t)⁻¹) := by
  intro i j
  have hR : MatrixAC (fun t => (A t).updateRow j (Pi.single i 1)) := by
    intro k l
    by_cases h : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact RayAC.const _
    · simp only [Matrix.updateRow_ne h]
      exact hA _ _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  exact (hA.det.inv hp).mul hR.det

theorem MatrixAC.Xi (hA : MatrixAC A) (hB : MatrixAC B)
    (hp : ∀ t, 0 ≤ t → 0 < (A t).det) (hq : ∀ t, 0 ≤ t → 0 < (B t).det) :
    RayAC (fun t => Det.Xi (A t) (B t)) 0 :=
  (((hA.inv hp).mul hB).trace.sub (RayAC.const _)).sub
    ((hB.det.log hq).sub (hA.det.log hp))

end Fibers.Global
