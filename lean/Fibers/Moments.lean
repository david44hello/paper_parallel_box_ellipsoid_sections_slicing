-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Global
public import Fibers.Pointwise
public import Fibers.Ratio
public import Fibers.Motion

@[expose] public section
noncomputable section

open Real MeasureTheory Set
namespace Fibers
open Global Fibers.Pointwise

/-- The normalized first and second moments, point and conditional potential,
slope, gap, spectral increments and diagonal entries in survival time. -/
structure Path (d : ℕ) where
  r : ℝ → ℝ
  q : ℝ → ℝ
  V : ℝ → ℝ
  EV : ℝ → ℝ
  a : ℝ → ℝ
  D : ℝ → ℝ
  δ : ℝ → Vec d
  α : ℝ → Vec d

namespace Path

variable {d : ℕ} (p : Path d)

def Dstar (x : ℝ) := p.D x + 2*(p.EV x - p.V x)
def η (x : ℝ) := ∑ i, p.δ x i
def σ (x : ℝ) := ∑ i, p.δ x i ^ 2
def t (x : ℝ) := ∑ i, p.δ x i * p.α x i
def ξ (x : ℝ) := p.η x + p.Dstar x
def Xi (x : ℝ) := p.η x - Real.log (∏ i, (1 + p.δ x i))
def P (x : ℝ) := Real.exp (p.ξ x - p.Xi x)
def U (x : ℝ) := p.P x - 3*p.q x
def W (x : ℝ) := (3-p.ξ x)*p.P x - 6*p.r x
def K (x : ℝ) := slack (p.ξ x) (p.σ x) (p.a x) (p.t x) (p.P x)

structure Motion (x : ℝ) : Prop where
  slope : ∑ i, p.α x i ^ 2 ≤ p.a x * (1 - p.a x)
  first : HasDerivAt p.r ((2-p.a x)*p.r x-1) x
  second : HasDerivAt p.q ((3-2*p.a x)*p.q x-2*p.r x) x
  average : HasDerivAt p.EV (p.EV x - p.V x) x
  defect : HasDerivAt p.Xi (p.σ x - 2*p.t x) x
  total : HasDerivAt p.ξ (p.ξ x - 2*p.a x - p.D x + p.σ x - 2*p.t x) x

/-- Hypotheses of the normalized differential comparison. In applications
the moment and spectral bounds must be established from the conditional law. -/
structure Regular : Prop where
  first : RayAC p.r 0
  second : RayAC p.q 0
  average : RayAC p.EV 0
  defect : RayAC p.Xi 0
  total : RayAC p.ξ 0
  gap : ContinuousOn p.D (Ici 0)
  squares : ContinuousOn p.σ (Ici 0)
  moments : ∀ x, 0 ≤ x → p.r x ≤ 1 ∧ p.q x ≤ 2
  gaps : ∀ x, 0 ≤ x → 0 ≤ p.D x ∧ 0 ≤ p.Dstar x
  increments : ∀ x, 0 ≤ x → ∀ i, p.δ x i ∈ Icc (0:ℝ) 1
  motion : ∀ᵐ x, 0 ≤ x → p.Motion x

variable {p} (h : p.Regular)
include h

theorem bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ p.Xi x ∧ p.Xi x ≤ p.σ x / 2 ∧ p.σ x / 2 ≤ (d:ℝ) :=
  Xi_bounds (fun i => (h.increments x hx i).1) (fun i => (h.increments x hx i).2)

theorem jensen {x : ℝ} (hx : 0 ≤ x) :
    (if p.σ x / p.ξ x = 0 then Real.exp (p.ξ x)
      else (1+p.σ x/p.ξ x) ^ (p.ξ x/(p.σ x/p.ξ x))) ≤ p.P x := by
  refine Fibers.Xi.jensen_F_le_P (p.δ x) (h.increments x hx) (h.gaps x hx).2 rfl rfl rfl ?_
  unfold P ξ Xi
  rw [show p.η x + p.Dstar x - (p.η x - Real.log (∏ i, (1+p.δ x i))) =
    p.Dstar x + Real.log (∏ i, (1+p.δ x i)) by ring, Real.exp_add, Real.exp_log]
  exact Finset.prod_pos fun i _ => by linarith [(h.increments x hx i).1]

theorem forcing_sign {x : ℝ} (hx : 0 ≤ x) (hm : p.Motion x) (hu : p.ξ x ≤ 2) :
    0 ≤ p.K x ∧ (p.K x = 0 → (p.ξ x = 0 ∧ p.σ x = 0) ∨ (p.ξ x = 1 ∧ p.σ x = 1)) := by
  have h0 := fun i => (h.increments x hx i).1
  have h1 := fun i => (h.increments x hx i).2
  have hd := (h.gaps x hx).2
  have he : p.σ x ≤ p.ξ x := (sigma_le_eta h0 h1).trans (le_add_of_nonneg_right hd)
  obtain ⟨ha,hb⟩ := slope_bounds hm.slope
  exact slack_nonneg ((sigma_nonneg (p.δ x)).trans he) hu (sigma_nonneg _) he
    (sigma_le_xi_sq h0 hd) ha hb (cauchy_sq (p.δ x) hm.slope) (jensen h hx)

theorem ratios : ∀ x, 0 ≤ x → 6*p.r x*Real.exp (p.Xi x) ≤ 29/4 ∧
    3*p.q x*Real.exp (p.Xi x) ≤ 29/4 := by
  refine global_bounds_of_pointwise (a := p.a) (σ := p.σ) h.first h.second h.defect
    ⟨d, fun x hx => (bounds h hx).2.1.trans (bounds h hx).2.2⟩
    (fun x hx => ⟨(h.moments x hx).1, (h.moments x hx).2, (bounds h hx).1⟩) ?_ ?_ ?_
  · filter_upwards [h.motion] with x hmx hx
    have hm := hmx hx
    rw [hm.defect.deriv]
    exact ⟨(bounds h hx).2.1, dotXi_ge (sigma_nonneg _) ((sigma_nonneg _).trans hm.slope)
      ((le_abs_self _).trans (cauchy_signed (p.δ x) hm.slope))⟩
  · filter_upwards [h.motion] with x hmx hx
    have hm := hmx hx
    have ht := (le_abs_self _).trans (cauchy_signed (p.δ x) hm.slope)
    have ha := (sigma_nonneg _).trans hm.slope
    have hs := sigma_nonneg (p.δ x)
    rw [hm.defect.deriv]
    exact ⟨hm.first.deriv, hm.second.deriv,
      (first_rate_Xi (bounds h hx).1 (bounds h hx).2.1).trans (first_rate_sigma hs ha ht),
      (second_rate_ge_one hs).trans (second_rate_sigma hs ha ht)⟩
  · intro w hw hu
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    linarith only [ratio_global hw hu]

theorem system : System p.U p.W p.ξ p.P p.D p.K p.a 0 := by
  refine system_of_moments h.first h.second h.total h.defect
    (fun _ _ => ⟨rfl,rfl,rfl⟩) h.moments (ratios h) ?_
  filter_upwards [h.motion] with x hmx hx hu
  have hm := hmx hx
  obtain ⟨ha, hb⟩ := slope_bounds hm.slope
  have hp : HasDerivAt p.P ((p.ξ x - 2*p.a x - p.D x)*p.P x) x := by
    refine (hm.total.sub hm.defect).exp.congr_deriv ?_
    simp only [P, Pi.sub_apply]
    ring
  obtain ⟨hU, hW⟩ := forcing (s := p.σ) (t := p.t) (a := p.a) (D := p.D)
    hp hm.second hm.first hm.total (Real.exp_pos _)
  refine ⟨ha,hb,(h.gaps x hx).1,(forcing_sign h hx hm hu).1,?_,?_⟩
  · unfold U W
    rw [hU.deriv]
    ring
  · unfold W K slack
    rw [hW.deriv]
    ring

theorem comparison : 3*p.q 0 ≤ p.P 0 :=
  sub_nonneg.mp (system h).comparison.1

theorem rigidity (he : 3*p.q 0 = p.P 0) :
    (∀ x, 0 ≤ x → p.D x = 0 ∧ p.Dstar x = 0 ∧ p.V x = p.V 0) ∧
    ((∀ x, 0 ≤ x → ∀ i, p.δ x i = 0) ∨
      (∀ x, 0 ≤ x → ∃ i, p.δ x i = 1 ∧ ∀ j, j ≠ i → p.δ x j = 0)) := by
  have hz : p.U 0 = 0 := sub_eq_zero.mpr he.symm
  have hs : ∀ᵐ x, 0 ≤ x → p.ξ x < 2 → p.K x = 0 →
      (p.ξ x = 0 ∧ p.σ x = 0) ∨ (p.ξ x = 1 ∧ p.σ x = 1) := by
    filter_upwards [h.motion] with x hmx hx hu
    exact (forcing_sign h hx (hmx hx) hu.le).2
  obtain ⟨hd, hc⟩ := (system h).rigidity_cases hz h.gap h.squares hs
  have hv := (system h).rigidity_potential (V := p.V) (Dstar := p.Dstar) hz h.gap h.squares hs
    (by
      intro x hx
      refine ⟨(h.gaps x hx).2, ?_, rfl⟩
      rw [ξ, add_sub_cancel_right]
      exact sigma_le_eta (fun i => (h.increments x hx i).1) (fun i => (h.increments x hx i).2))
    h.average (by filter_upwards [h.motion] with x hmx hx; exact (hmx hx).average.deriv)
  refine ⟨fun x hx => ⟨hd x hx, (hv x hx).1, (hv x hx).2.2⟩, ?_⟩
  rcases hc with h0 | h1
  · exact Or.inl fun x hx => (xi_eq_zero (fun i => (h.increments x hx i).1)
      (h.gaps x hx).2 (h0 x hx).1).2
  · exact Or.inr fun x hx => (unique_active (fun i => (h.increments x hx i).1)
      (fun i => (h.increments x hx i).2) (h.gaps x hx).2 (h1 x hx).2 (h1 x hx).1).2

end Path
end Fibers
