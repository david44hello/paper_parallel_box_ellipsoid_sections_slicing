-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MovingLawMoments

@[expose] public section
noncomputable section
open MeasureTheory Set LogConcaveEntropy278

namespace Fibers.MovingLaw

/-! From the moving sections of `StabilityClaim` to the two scalar gap formulas
on the normalized positive half of the finite base. -/

variable {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}
variable (p : Stability.HalfProfile b V (fun i t => f t i))
  (h : Compatible (.finite b) f m)

local notation "μ" => Stability.base b V (fun i t => f t i)
local notation "F" => (fun (i : Fin n) (t : ℝ) => f t i)

include p h

theorem G_eq_gap :
    G (weighted (movingSet (.finite b) f m) V) =
      Stability.gap μ V F (fun i t => m t i) := by
  have hl : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [G, gap, entropy_eq p h, det_eq p h, Stability.gap, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, hl]
  ring

theorem finite_centered (hn : 0 < n) :
    FiniteLaw (weighted (movingSet (.finite b) f 0) V) :=
  finite p (compatible_zero h) hn

/-- At zero center motion the Schur complement is just the diagonal noise. -/
theorem det_centered (hn : 0 < n) :
    (Affine.cov (weighted (movingSet (.finite b) f 0) V)).det =
      Stability.square μ id * (Stability.noise (Stability.v μ F)).det := by
  let j : Fin n := ⟨0,hn⟩
  have h0 := compatible_zero h
  rw [det_eq p h0, Stability.covariance_det (p.mem_id j) (p.square_id j) (center_mem p h0)]
  have he : Stability.gram μ (fun _ : Fin n => Stability.residual μ (fun _ => 0)) = 0 := by
    ext i k
    simp [Stability.gram, Stability.residual, Stability.fit, Stability.moment]
  change Stability.square μ id * (Stability.noise (Stability.v μ F) +
    Stability.gram μ (fun _ : Fin n => Stability.residual μ (fun _ => 0))).det = _
  rw [he, add_zero]

theorem G_centered_eq (hn : 0 < n) :
    G (weighted (movingSet (.finite b) f 0) V) = Stability.centeredGap μ V F := by
  let j : Fin n := ⟨0,hn⟩
  have hv : Stability.v μ (Stability.completed b F) = Stability.v μ F := by
    funext i
    rw [Stability.v, Stability.v, p.delta_eq]
  have hc := p.profile.centered_eq j
  rw [Stability.HalfProfile.base_eq, p.centered_eq, hv, Fintype.card_fin] at hc
  rw [G_eq_gap p (compatible_zero h), Stability.gap, Fintype.card_fin, hc,
    ← det_eq p (compatible_zero h), det_centered p h hn]

/-- The finite normalized part of the two law assertions in `StabilityClaim`,
together with both exact gap identities. -/
theorem bridge (hn : 0 < n) :
    let Z := weighted (movingSet (.finite b) f m) V
    let Z₀ := weighted (movingSet (.finite b) f 0) V
    FiniteLaw Z ∧ FiniteLaw Z₀ ∧
      G Z = Stability.gap μ V F (fun i t => m t i) ∧
      G Z₀ = Stability.centeredGap μ V F :=
  ⟨finite p h hn, finite_centered p h hn, G_eq_gap p h, G_centered_eq p h hn⟩

end Fibers.MovingLaw
