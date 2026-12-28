-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MajorantBase

@[expose] public section
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278

namespace Fibers.Majorant

variable {n d : ℕ} {p : Profile d} {ρ : ℝ → Vec d → ℝ}

section Centering

variable {f : Vec n → ℝ}

/-- First centered moments vanish. -/
theorem centered (hf : FiniteLaw f) (j : Fin n) :
    Integrable (fun z => (z j - Affine.mean f j) * f z) ∧
    (∫ z, (z j - Affine.mean f j) * f z) = 0 := by
  have hi := Affine.integrable_coord hf.1 hf.2.1 j
  have hj := hf.1.integrable.const_mul (Affine.mean f j)
  simp_rw [sub_mul]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_const_mul, hf.1.mass, mul_one]
  exact sub_self _

/-- Centering the second factor allows any constant shift in the first. -/
theorem cov_shift (hf : FiniteLaw f) (i j : Fin n) (b : ℝ) :
    Integrable (fun z => (z i - b) * (z j - Affine.mean f j) * f z) ∧
    (∫ z, (z i - b) * (z j - Affine.mean f j) * f z) = Affine.cov f i j := by
  obtain ⟨hj, hz⟩ := centered hf j
  have hi := Affine.integrable_shifted_mul hf.1 hf.2.1 (Affine.mean f) i j
  have he : (fun z => (z i - b) * (z j - Affine.mean f j) * f z) =
      fun z => (z - Affine.mean f) i * (z - Affine.mean f) j * f z +
        (Affine.mean f i - b) * ((z j - Affine.mean f j) * f z) := by
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [he]
  refine ⟨hi.add (hj.const_mul _), ?_⟩
  rw [integral_add hi (hj.const_mul _), integral_const_mul, hz, mul_zero, add_zero]
  rfl

private theorem cov_shift_right (hf : FiniteLaw f) (i j : Fin n) (b : ℝ) :
    (∫ z, (z i - Affine.mean f i) * (z j - b) * f z) = Affine.cov f i j := by
  simp_rw [mul_comm ( _ - Affine.mean f i) (_ - b)]
  exact (cov_shift hf j i b).2.trans (hf.2.2.isHermitian.isSymm.apply i j)

end Centering

/-- Any integrable test depending on the first coordinate alone. -/
theorem head_test (hc : Conditional p ρ) {g : ℝ → ℝ}
    (hi : Integrable (fun z => g (z 0) * jointDensity p ρ z)) :
    Integrable (fun x => BaseDensity p x * g x) ∧
    (∫ z, g (z 0) * jointDensity p ρ z) = ∫ x, BaseDensity p x * g x := by
  refine integrate_joint (F := fun z => g (z 0)) hi ?_
  filter_upwards [hc.fibers] with x hx h
  simp only [Fin.cons_zero, integral_const_mul, (hx h).1.mass, mul_one]

theorem mean_zero (reg : p.Regular) (hc : Conditional p ρ) :
    Affine.mean (jointDensity p ρ) 0 = 0 := by
  obtain ⟨hi, he⟩ := head_test hc (g := fun x => x)
    (Affine.integrable_coord hc.joint.1 hc.joint.2.1 0)
  have ha := (fold_base reg (g := fun _ => 0) hi (fun t _ => by ring)).2
  exact (he.trans ha).trans (by simp [Profile.avg])

theorem cov_zero (reg : p.Regular) (hc : Conditional p ρ) :
    Affine.cov (jointDensity p ρ) 0 0 = p.avg 0 (fun t => t ^ 2) := by
  obtain ⟨hi, he⟩ := head_test hc (g := fun x => x ^ 2) (hc.joint.2.1 0)
  have ha := (fold_base reg (g := fun t => t ^ 2) hi (fun t _ => by ring)).2
  simpa only [Affine.cov, Matrix.of_apply, Pi.sub_apply, mean_zero reg hc, sub_zero, sq]
    using he.trans ha

section Residual

variable {c v : Vec d}

private def residual (f : Vec (d+1) → ℝ) (c v : Vec d) (i : Fin d) (j : Fin (d+1))
    (z : Vec (d+1)) :=
  (z i.succ - (c i + z 0 * v i)) * (z j - Affine.mean f j)

private theorem residual_integral {f : Vec (d+1) → ℝ} (hf : FiniteLaw f)
    (c v : Vec d) (i : Fin d) (j : Fin (d+1)) :
    Integrable (fun z => residual f c v i j z * f z) ∧
    (∫ z, residual f c v i j z * f z) = Affine.cov f i.succ j - v i * Affine.cov f 0 j := by
  obtain ⟨h1, e1⟩ := cov_shift hf i.succ j (c i)
  obtain ⟨h2, e2⟩ := cov_shift hf 0 j 0
  have he : (fun z => residual f c v i j z * f z) =
      fun z => (z i.succ - c i) * (z j - Affine.mean f j) * f z -
        v i * ((z 0 - 0) * (z j - Affine.mean f j) * f z) := by
    funext z
    unfold residual
    ring
  rw [he]
  refine ⟨h1.sub (h2.const_mul _), ?_⟩
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, e1, e2]

/-- Each fiber residual is centered. Its product with the axial coordinate
integrates to zero and its products with the other coordinates give the covariance. -/
private theorem residual_fiber (f : Vec (d+1) → ℝ) (i : Fin d) (j : Fin (d+1))
    {x : ℝ} {q : Vec d → ℝ} (hq : FiniteLaw q) (hm : Affine.mean q = c + x • v) :
    (∫ y : Vec d, residual f c v i j (Fin.cons x y) * q y) =
      Fin.cons (α := fun _ : Fin (d+1) => ℝ) 0 (Affine.cov q i) j := by
  have hmi : c i + x * v i = Affine.mean q i := by rw [hm]; rfl
  cases j using Fin.cases with
  | zero =>
    simp only [residual, Fin.cons_succ, Fin.cons_zero, hmi]
    simp_rw [mul_right_comm (_ - Affine.mean q i) (x - Affine.mean f 0)]
    rw [integral_mul_const, (centered hq i).2, zero_mul]
  | succ j =>
    simp only [residual, Fin.cons_succ, Fin.cons_zero, hmi]
    exact cov_shift_right hq i j _

theorem cov_residual (hc : Conditional p ρ)
    (hm : ∀ᵐ x : ℝ, |x| ∈ p.L.axis → Affine.mean (ρ x) = c + x • v)
    (i : Fin d) (j : Fin (d+1)) :
    Integrable (fun x => BaseDensity p x *
      Fin.cons (α := fun _ : Fin (d+1) => ℝ) 0 (Affine.cov (ρ x) i) j) ∧
    Affine.cov (jointDensity p ρ) i.succ j - v i * Affine.cov (jointDensity p ρ) 0 j =
      ∫ x, BaseDensity p x * Fin.cons (α := fun _ : Fin (d+1) => ℝ) 0 (Affine.cov (ρ x) i) j := by
  obtain ⟨hi, he⟩ := residual_integral hc.joint c v i j
  rw [← he]
  refine integrate_joint (F := residual (jointDensity p ρ) c v i j) hi ?_
  filter_upwards [hc.fibers, hm] with x hx hxm h
  exact residual_fiber _ _ _ (hx h) (hxm h)

end Residual

/-- Subtracting multiples of the axial row leaves the determinant unchanged.
Only the first column needs to vanish below the first entry. -/
theorem det_of_residual {A : Mat (d+1)} {B : Mat d} (v : Vec d)
    (hz : ∀ i : Fin d, A i.succ 0 - v i * A 0 0 = 0)
    (hb : ∀ i j : Fin d, A i.succ j.succ - v i * A 0 j.succ = B i j) :
    A.det = A 0 0 * B.det := by
  let w : Vec (d+1) := Fin.cons 0 (-v)
  let U : Mat (d+1) := Matrix.of fun i j => A i j + w i * A 0 j
  have hd : U.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const w 0 (by simp [w]) fun _ _ => rfl
  have hu (i : Fin d) (j : Fin (d+1)) : U i.succ j = A i.succ j - v i * A 0 j := by
    simp [U, w, sub_eq_add_neg]
  have hm : U.submatrix (0 : Fin (d+1)).succAbove Fin.succ = B := by
    ext i j
    simp [hu, hb]
  have h0 : U 0 0 = A 0 0 := by simp [U, w]
  rw [← hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ, hm, h0]
  simp [hu, hz]

/-- Covariance determinant in Proposition 4.5, from the joint law and
the affine conditional mean, without a measurability premise on C. -/
theorem det_cov (reg : p.Regular) (hc : Conditional p ρ) :
    (Affine.cov (jointDensity p ρ)).det = p.avg 0 (fun t => t ^ 2) * (meanC p ρ).det := by
  obtain ⟨c, v, hm⟩ := hc.mean
  rw [← cov_zero reg hc]
  apply det_of_residual v
  · intro i
    simpa using (cov_residual hc hm i 0).2
  · intro i j
    obtain ⟨hi, he⟩ := cov_residual hc hm i j.succ
    simp only [Fin.cons_succ] at hi he
    rw [he]
    refine (fold_base reg (g := fun t => C ρ t i j) hi ?_).2
    intro t _
    simp only [C, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

end Fibers.Majorant
