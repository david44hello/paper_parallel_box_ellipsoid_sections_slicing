-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Scale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

/-- Squared radial deficit from the vertices. It detects all corners simultaneously
and is unchanged by every orientation of the comparison cube. -/
def depth (x : Space n) : ℝ := n - sqNorm x

def radialConst (n : ℕ) : ℝ := 100 * (n : ℝ) ^ 2

theorem radialConst_pos (hn : 2 ≤ n) : 0 < radialConst n := by
  have : 0 < n := by omega
  unfold radialConst
  positivity

theorem sq_nonneg' (x : Space n) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_sum {x : Space n} (hx : x ∈ cube n) : sqNorm x ≤ ∑ i, |x i| := by
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_abs (x i), mem_cube.mp hx i, abs_nonneg (x i)]

theorem sq_le_n {x : Space n} (hx : x ∈ cube n) : sqNorm x ≤ n :=
  (sq_le_sum hx).trans (sum_cube hx)

theorem depth_cut {x : Space n} (hx : x ∈ cornerCut n ε) : ε ≤ depth x := by
  unfold depth
  linarith [(sq_le_sum hx.1).trans hx.2]

theorem depth_cap {x : Space n} (hx : x ∈ caps n ε) : depth x < 2 * ε := by
  have h : ∑ i, (2 * |x i| - 1) ≤ sqNorm x := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_abs (x i), sq_nonneg (1 - |x i|)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold depth
  linarith [(mem_caps.mp hx).2]

theorem sq_scale (x : Space n) (r : ℝ) :
    sqNorm (r • x) = r ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem sq_diff (u v : Space n) :
    (sqNorm v - sqNorm u) ^ 2 ≤ (2 * sqNorm u + 2 * sqNorm v) * sqNorm (u - v) := by
  have h : sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v := by
    unfold sqNorm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (u i - v i)]
  have heq : sqNorm v - sqNorm u = -∑ i, (u + v) i * (u - v) i := by
    unfold sqNorm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq, neg_sq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u + v) (u - v)).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg' _))

/-- Pointwise comparison on the original coupling. The additive squared error
comes solely from putting the cut in isotropic coordinates. -/
theorem radial_control (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    {O : Frame n} (hO : ortho O) {x y : Space n} (hx : x ∈ cornerCut n ε) (hy : y ∈ cube n) :
    (depth x - depth y) ^ 2 ≤ radialConst n *
      (sqNorm (factor i ε • x - Real.sqrt 3 • O y) + loss n ε ^ 2) := by
  let u := factor i ε • x
  let v := Real.sqrt 3 • O y
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_, _, h₁, h₂, h₃⟩ := factor_spec hn i he hu
  have hx' := sq_le_n hx.1
  have hy' := sq_le_n hy
  have hv : sqNorm v = 3 * sqNorm y := by
    unfold v
    rw [sq_scale, Real.sq_sqrt (by norm_num), hO]
  have hux : sqNorm u = factor i ε ^ 2 * sqNorm x := sq_scale x _
  have hsum : 2 * sqNorm u + 2 * sqNorm v ≤ 18 * n := by
    rw [hv, hux]
    nlinarith [sq_nonneg' x]
  have hdiff := (sq_diff u v).trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg' (u - v)))
  have heq : 3 * (depth x - depth y) = (sqNorm v - sqNorm u) +
      (factor i ε ^ 2 - 3) * sqNorm x := by
    rw [hv, hux, depth, depth]
    ring
  have hshift := pow_le_pow_left₀ (mul_nonneg h₁ (sq_nonneg' x))
    (mul_le_mul h₂ hx' (sq_nonneg' x) (by have := loss_pos n he; positivity)) 2
  have hsq : (3 * (depth x - depth y)) ^ 2 ≤
      2 * (18 * n * sqNorm (u - v)) + 2 * (18 * loss n ε * n) ^ 2 := by
    rw [heq]
    linarith only [hdiff, hshift, sq_nonneg ((sqNorm v - sqNorm u) -
      (factor i ε ^ 2 - 3) * sqNorm x)]
  change _ ≤ radialConst n * (sqNorm (u - v) + _)
  unfold radialConst
  have hnc : (n : ℝ) * sqNorm (u - v) ≤ (n : ℝ) ^ 2 * sqNorm (u - v) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg' _)
  linarith only [hsq, hnc, mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (loss n ε)),
    mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg' (u - v))]

end TransportLower
end CubeLocal
