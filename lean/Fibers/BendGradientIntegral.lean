-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientSmooth

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

variable {e : ℝ → Data n} {v x : ℝ}

private def integrand (e : ℝ → Data n) (p : ℝ × ℝ) (z : ℝ) :=
  tailD (e p.1) z * z / (1-p.2*z) * (e p.1).h₀ z

private abbrev Point := (ℝ × ℝ) × ℝ

private theorem lift₁ (y : Point) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f y.1.1) :
    ContDiffAt ℝ 2 (fun a : Point => f a.1.1) y :=
  hf.comp y (show ContDiffAt ℝ 2 (fun a : Point => a.1.1) y by fun_prop)

private theorem lift₂ (v : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun a : ℝ × ℝ => f a.1) (x,v) :=
  (hf.differentiableAt (by norm_num)).comp (x,v) differentiableAt_fst

private theorem tailD_smooth (y : Point) (h : SmoothAt e y.1.1) :
    ContDiffAt ℝ 2 (fun a : Point => tailD (e a.1.1) a.2) y := by
  have ht : ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).t) y := lift₁ y h.ht
  have hQ : ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).Q) y := lift₁ y h.Q
  have hU : ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).U) y := lift₁ y h.U
  have ha : ContDiffAt ℝ 2 (fun a : Point => alpha (e a.1.1)) y := lift₁ y h.alpha_smooth
  have hq : (e y.1.1).Q ≠ 0 := (e y.1.1).Q_pos.ne'
  have hd : ContDiffAt ℝ 2 (fun a : Point =>
      ∑ i, diagWeight (e a.1.1) i * (1-(e a.1.1).b i*a.2)^2) y := by
    apply ContDiffAt.sum
    intro i _
    have hi : ContDiffAt ℝ 2 (fun a : Point => diagWeight (e a.1.1) i) y :=
      lift₁ y (h.diag i)
    have hb : ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).b i) y := lift₁ y (h.b i)
    fun_prop
  unfold tailD
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.add _ hd
  fun_prop (disch := exact hq)

private theorem integrand_smooth (y : Point) (h : SmoothAt e y.1.1)
    (hv : y.1.2 ∈ Ioo (0:ℝ) 1) (hz : y.2 ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (Function.uncurry (integrand e)) y := by
  have hb : ∀ i, ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).b i) y :=
    fun i => lift₁ y (h.b i)
  have hh : ContDiffAt ℝ 2 (fun a : Point => (e a.1.1).h₀ a.2) y := by
    unfold Data.h₀
    fun_prop
  have hden : 1-y.1.2*y.2 ≠ 0 := (sub_pos.mpr
    ((mul_le_of_le_one_right hv.1.le hz.2).trans_lt hv.2)).ne'
  have hd := tailD_smooth y h
  unfold Function.uncurry integrand
  fun_prop (disch := exact hden)

/-- The integral is taken in z over a fixed compact interval. For test slopes
in the open interval the denominator is nonzero throughout this interval. -/
theorem tailQ_diff (h : SmoothAt e x) (hv : v ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => tailQ (e p.1) p.2) (x,v) := by
  let u : Set (ℝ × ℝ) := {a | SmoothAt e a} ×ˢ Ioo 0 1
  have hu : u ∈ 𝓝 (x,v) := by
    apply prod_mem_nhds _ (isOpen_Ioo.mem_nhds hv)
    filter_upwards [h.ht.eventually (by norm_num), h.hb.eventually (by norm_num)] with a ht hb
    exact ⟨ht,hb⟩
  apply (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := integrand e) (a := 0) (b := 1) hu ?_).differentiableAt
  rw [uIcc_of_le zero_le_one]
  intro y hy
  exact ((integrand_smooth y hy.1.1 hy.1.2 hy.2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt

theorem A_diff (h : SmoothAt e x) (v : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => A (e p.1) p.2) (x,v) := by
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => (e p.1).S) (x,v) :=
    lift₂ v h.S
  have ht : DifferentiableAt ℝ (fun p : ℝ × ℝ => (e p.1).T) (x,v) :=
    lift₂ v h.T
  unfold A
  fun_prop

theorem F_diff (h : SmoothAt e x) (hv : v ∈ Ioo (0:ℝ) 1) (ha : A (e x) v ≠ 0) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => F (e p.1) p.2) (x,v) := by
  have hq := tailQ_diff h hv
  have hA := A_diff h v
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => (e p.1).S) (x,v) :=
    lift₂ v h.S
  have ht : DifferentiableAt ℝ (fun p : ℝ × ℝ => (e p.1).T) (x,v) :=
    lift₂ v h.T
  have hp : DifferentiableAt ℝ (fun p : ℝ × ℝ => (e p.1).p) (x,v) :=
    lift₂ v h.p
  have hb : DifferentiableAt ℝ (fun p : ℝ × ℝ => beta (e p.1)) (x,v) :=
    lift₂ v h.beta_smooth
  have hp' := (e x).p_pos.ne'
  simp_rw [F_tail]
  fun_prop (disch := first | exact ha | exact hp')

end Fibers.BendVary.Gradient
