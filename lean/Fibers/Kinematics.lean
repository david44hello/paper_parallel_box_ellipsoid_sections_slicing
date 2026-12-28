-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Moments
public import Fibers.Det

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace Fibers

/-- Raw conditional moments as functions of survival time. -/
structure Tail (d : ℕ) where
  x : ℝ → ℝ
  z : ℝ → ℝ
  logh : ℝ → ℝ
  V : ℝ → ℝ
  EV : ℝ → ℝ
  Et : ℝ → ℝ
  Et2 : ℝ → ℝ
  M : ℝ → Mat d
  A : ℝ → Mat d
  a : ℝ → ℝ

namespace Tail
variable {d : ℕ} (p : Tail d)

def path (δ α : ℝ → Vec d) : Path d where
  r := fun t => (p.Et t - p.x t) / p.z t
  q := fun t => (p.Et2 t - 2*p.x t*p.Et t + p.x t^2) / p.z t^2
  V := p.V
  EV := p.EV
  a := p.a
  D := fun t => 2*p.logh t + 2*p.V t - Real.log (p.M t).det
  δ := δ
  α := α

def logP (t : ℝ) := 2*p.logh t + 2*p.EV t - Real.log (p.A t).det

structure Frame (t : ℝ) (δ : Vec d) (T : Mat d) : Prop where
  interval : ∀ i, δ i ∈ Icc (0:ℝ) 1
  normM : Tᵀ * p.M t * T = 1
  normA : Tᵀ * p.A t * T = Matrix.diagonal fun i => (1 + δ i)⁻¹

structure Velocity (t : ℝ) (V : Mat d) : Prop where
  positive : 0 < p.z t
  clock : HasDerivAt p.x (p.z t) t
  scale : HasDerivAt p.z ((p.a t - 1)*p.z t) t
  logDensity : HasDerivAt p.logh (-p.a t) t
  first : HasDerivAt p.Et (p.Et t - p.x t) t
  second : HasDerivAt p.Et2 (p.Et2 t - p.x t ^ 2) t
  potential : HasDerivAt p.EV (p.EV t - p.V t) t
  current : HasDerivAt p.M V t
  average : HasDerivAt p.A (p.A t - p.M t) t

variable {p} {δ α : ℝ → Vec d} {t : ℝ} {V T : Mat d}

theorem Frame.eta (h : p.Frame t (δ t) T) :
    Det.eta (p.A t) (p.M t) = ∑ i, δ t i := by
  have hδ : ∀ i, 1 + δ t i ≠ 0 := fun i => by linarith [(h.interval i).1]
  have hinv : (p.A t)⁻¹ = T * Matrix.diagonal (fun i => 1 + δ t i) * Tᵀ :=
    Matrix.inv_eq_left_inv (Det.leftInverse_of_diagonal_congruence T (p.A t)
      (fun i => 1 + δ t i) hδ h.normA)
  unfold Det.eta
  rw [hinv, Det.trace_weight, h.normM, Matrix.mul_one, Matrix.trace_diagonal,
    Finset.sum_add_distrib]
  simp

theorem Frame.logJ (h : p.Frame t (δ t) T) :
    Det.logJ (p.A t) (p.M t) = Real.log (∏ i, (1 + δ t i)) := by
  have hm := congrArg Matrix.det h.normM
  have ha := congrArg Matrix.det h.normA
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_one, Finset.prod_inv_distrib] at hm ha
  have hn : T.det ≠ 0 := by intro he; simp [he] at hm
  have hp : (∏ i, (1 + δ t i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by linarith [(h.interval i).1])
  have hm0 : (p.M t).det ≠ 0 := by intro he; simp [he] at hm
  have he : (p.A t).det = (p.M t).det * (∏ i, (1 + δ t i))⁻¹ := by
    apply mul_left_cancel₀ hn
    apply mul_right_cancel₀ hn
    rw [ha, show T.det * ((p.M t).det * (∏ i, (1 + δ t i))⁻¹) * T.det =
      (T.det * (p.M t).det * T.det) * (∏ i, (1 + δ t i))⁻¹ by ring, hm, one_mul]
  unfold Det.logJ
  rw [he, Real.log_mul hm0 (inv_ne_zero hp), Real.log_inv]
  ring

theorem Frame.Xi (h : p.Frame t (δ t) T) :
    (p.path δ α).Xi t = Det.Xi (p.A t) (p.M t) := by
  unfold Det.Xi
  rw [h.eta, h.logJ]
  rfl

theorem Frame.sum (h : p.Frame t (δ t) T) :
    (p.path δ α).ξ t = (p.path δ α).Xi t + p.logP t := by
  rw [h.Xi]
  unfold Det.Xi logP Det.logJ
  rw [h.eta]
  simp only [Path.ξ, Path.η, Path.Dstar, path]
  ring

theorem Frame.P (h : p.Frame t (δ t) T) :
    (p.path δ α).P t = Real.exp (p.logP t) := by
  rw [Path.P, h.sum, add_sub_cancel_left]

theorem Velocity.moments (h : p.Velocity t V) :
    HasDerivAt (p.path δ α).r ((2-p.a t)*(p.path δ α).r t-1) t ∧
    HasDerivAt (p.path δ α).q ((3-2*p.a t)*(p.path δ α).q t-2*(p.path δ α).r t) t := by
  have hn := h.positive.ne'
  constructor
  · refine ((h.first.sub h.clock).div h.scale hn).congr_deriv ?_
    simp only [Pi.sub_apply, path]
    field_simp
    ring
  · refine (((h.second.sub ((h.clock.const_mul 2).mul h.first)).add
      (h.clock.pow 2)).div (h.scale.pow 2) (pow_ne_zero 2 hn)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, path]
    field_simp
    ring

theorem Velocity.motion (h : p.Velocity t V)
    (fr : ∀ᶠ s in 𝓝 t, ∃ B : Mat d, p.Frame s (δ s) B)
    (hf : p.Frame t (δ t) T) (ha : ∀ i, α t i = -((Tᵀ * V * T) i i) / 2)
    (hs : ∑ i, α t i ^ 2 ≤ p.a t * (1 - p.a t)) :
    (p.path δ α).Motion t := by
  have hδ : ∀ i, 1 + δ t i ≠ 0 := fun i => by linarith [(hf.interval i).1]
  obtain ⟨he, _, _, hXi⟩ := Det.hasDerivAt_motion h.average h.current T (δ t) (α t)
    hδ hf.normM hf.normA ha
  have hXi' : HasDerivAt (p.path δ α).Xi ((p.path δ α).σ t - 2*(p.path δ α).t t) t := by
    apply hXi.congr_of_eventuallyEq
    filter_upwards [fr] with s hs'
    obtain ⟨B,hB⟩ := hs'
    exact hB.Xi
  have hn := Matrix.det_ne_zero_of_left_inverse
    (Det.leftInverse_of_diagonal_congruence _ _ _ hδ hf.normA)
  have hlogP : HasDerivAt p.logP ((p.path δ α).ξ t - 2*p.a t - (p.path δ α).D t) t := by
    refine (((h.logDensity.const_mul 2).add (h.potential.const_mul 2)).sub
      (Det.hasDerivAt_logDet h.average hn)).congr_deriv ?_
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    unfold Det.eta at he
    simp only [Path.ξ, Path.η, Path.Dstar, path]
    linarith
  refine ⟨hs, h.moments.1, h.moments.2, h.potential, hXi', ?_⟩
  refine ((hXi'.add hlogP).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [fr] with s hs'
    obtain ⟨B,hB⟩ := hs'
    exact hB.sum
  · change _ = (p.path δ α).ξ t - 2*p.a t - (p.path δ α).D t +
      (p.path δ α).σ t - 2*(p.path δ α).t t
    ring

end Tail
end Fibers
