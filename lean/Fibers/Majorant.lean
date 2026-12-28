-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MajorantCov
public import Fibers.MajorantEntropy
public import Fibers.Rigidity

@[expose] public section
/-!
`Fibers.majorant` proves `MajorantClaim`. The entropy comparison comes from
`Majorant.entropy_bound`. The row operations in `Majorant.det_cov` give the
covariance comparison after applying the determinant hypothesis.
`Profile.profile` supplies the final comparison between the two profile values.
-/
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278

namespace Fibers
namespace Majorant
open Clock

variable {d : ℕ} {p : Profile d} {ρ : ℝ → Vec d → ℝ}

/-- Express the denominator of the first logarithm in the proof of
Proposition 4.5 in terms of the positive joint covariance determinant. -/
theorem scaled_det (reg : p.Regular) (hc : Conditional p ρ) :
    3 * p.avg 0 (fun t => t ^ 2) * ((12 : ℝ) • meanC p ρ).det =
      3 * 12 ^ d * (Affine.cov (jointDensity p ρ)).det := by
  rw [Matrix.det_smul, Fintype.card_fin, det_cov reg hc]
  ring

/-- Separate the entropy difference from the two determinant comparisons. -/
theorem gap_eq (reg : p.Regular) (hc : Conditional p ρ) :
    G (jointDensity p ρ) =
      2 * (entropy volume (jointDensity p ρ) - (log (2 * p.mass 0) + p.avg 0 p.V)) +
        (log p.rhs - log (3 * p.avg 0 (fun t => t ^ 2) * ((12 : ℝ) • meanC p ρ).det)) := by
  have hm := mass_pos reg reg.interval
  have hdet := hc.joint.2.2.det_pos
  have h12 : log 12 = log 3 + log 2 + log 2 := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      ← Real.log_mul (by norm_num : (3 : ℝ) * 2 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [G, gap, Fintype.card_fin, Nat.cast_add, Nat.cast_one, scaled_det reg hc,
    Real.log_mul (by positivity : (3 : ℝ) * 12 ^ d ≠ 0) hdet.ne',
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (12 : ℝ) ^ d ≠ 0),
    Real.log_pow, Profile.rhs, Real.log_mul (by positivity : p.mass 0 ^ 2 ≠ 0) (exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm.ne', h12]
  push_cast
  ring

private theorem compare_gap {g e b x y z : ℝ} (he : b ≤ e)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hg : g = 2 * (e - b) + (log z - log x)) :
    0 ≤ g ∧ (g = 0 ↔ b = e ∧ x = y ∧ y = z) := by
  have hl := Real.log_le_log hx (hxy.trans hyz)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have heq : log x = log z := by linarith
    have hxz := Real.log_injOn_pos hx (hx.trans_le (hxy.trans hyz)) heq
    exact ⟨by linarith, hxy.antisymm (hyz.trans_eq hxz.symm),
      hyz.antisymm (hxz.symm.le.trans hxy)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simpa using hg

/-- Equality in the two successive determinant comparisons can be read
separately since the axial second moment is strictly positive. -/
theorem result (reg : p.Regular) (cond : p.Conditions) (hc : Conditional p ρ)
    (hs : ∀ᵐ t ∂volume.restrict p.L.axis, log (p.h t) + p.V t ≤ S ρ t)
    (hd : ((12 : ℝ) • meanC p ρ).det ≤ (p.A 0).det) :
    0 ≤ G (jointDensity p ρ) ∧
      (G (jointDensity p ρ) = 0 ↔
        (∀ᵐ t ∂volume.restrict p.L.axis, log (p.h t) + p.V t = S ρ t) ∧
        ((12 : ℝ) • meanC p ρ).det = (p.A 0).det ∧ p.lhs = p.rhs) := by
  obtain ⟨he, heq⟩ := entropy_bound reg hc hs
  have hp : p.lhs ≤ p.rhs := (Profile.profile d p reg cond).2.1
  have ht : 0 < p.avg 0 (fun t => t ^ 2) := by
    rw [← cov_zero reg hc]
    exact hc.joint.2.2.diag_pos
  have hw : 0 < 3 * p.avg 0 (fun t => t ^ 2) := by positivity
  have hx : 0 < 3 * p.avg 0 (fun t => t ^ 2) * ((12 : ℝ) • meanC p ρ).det := by
    rw [scaled_det reg hc]
    exact mul_pos (by positivity) hc.joint.2.2.det_pos
  have hxy : 3 * p.avg 0 (fun t => t ^ 2) * ((12 : ℝ) • meanC p ρ).det ≤ p.lhs :=
    mul_le_mul_of_nonneg_left hd hw.le
  obtain ⟨h, hiff⟩ := compare_gap he hx hxy hp (gap_eq reg hc)
  rw [heq, Profile.lhs, mul_right_inj' hw.ne'] at hiff
  exact ⟨h, hiff⟩

end Majorant

/-- Proposition 4.5, including the three equality conditions. -/
theorem majorant : MajorantClaim := by
  intro k p ρ reg cond hc hs hd
  exact Majorant.result reg cond hc hs hd

end Fibers
