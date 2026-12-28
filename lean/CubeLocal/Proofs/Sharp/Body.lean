-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

theorem mem_cube {x : Space n} : x ∈ cube n ↔ ∀ i, |x i| ≤ 1 := by
  exact ⟨fun hx i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩,
    fun hx => ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩⟩

theorem sum_cube {x : Space n} (hx : x ∈ cube n) : ∑ i, |x i| ≤ (n : ℝ) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => mem_cube.mp hx i)

theorem cut_closed (n : ℕ) (ε : ℝ) : IsClosed (cornerCut n ε) :=
  (cube_body n).compact.isClosed.inter (isClosed_le
    (show Continuous (fun x : Space n => ∑ i, |x i|) by fun_prop) (continuous_const (y := (n : ℝ) - ε)))

theorem cut_body (hn : 2 ≤ n) (hu : ε < 1 / 4) : Body (cornerCut n ε) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(cube_body n).compact.of_isClosed_subset (cut_closed n ε) (fun _ hx => hx.1),
    ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨(cube_body n).convex hx.1 hy.1 ha hb hab, ?_⟩
    calc
      _ ≤ ∑ i, (a * |x i| + b * |y i|) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
      _ ≤ a * (n - ε) + b * (n - ε) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : Continuous (fun x : Space n => ∑ i, |x i|) := by fun_prop
    have hs : ∑ i, |(0 : Space n) i| < (n : ℝ) - ε := by simp; linarith
    filter_upwards [Metric.ball_mem_nhds (0 : Space n) zero_lt_one,
      h.continuousAt.eventually (gt_mem_nhds hs)] with x hx hsum
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨mem_cube.mpr (fun i => (norm_le_pi_norm x i).trans hx.le), le_of_lt hsum⟩
  · intro x hx
    exact ⟨(cube_body n).symm x hx.1, by simpa using hx.2⟩

theorem inner {x : Space n} (hx : x ∈ cube n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : t * n ≤ (n : ℝ) - ε) : t • x ∈ cornerCut n ε := by
  refine ⟨mem_cube.mpr fun i => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht (mem_cube.mp hx i)).trans ht'
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_cube hx) ht).trans hs

theorem cut_feasible (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    feasible (cornerCut n ε) (n / ((n : ℝ) - ε)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n - ε := by linarith
  have hr : 1 ≤ (n : ℝ) / (n - ε) := (one_le_div hp).mpr (by linarith)
  refine ⟨hr, LinearEquiv.refl ℝ _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, inner hx (by positivity) (inv_le_one_of_one_le₀ hr) ?_, rfl⟩
    rw [inv_div, div_mul_cancel₀ _ (by linarith : (n : ℝ) ≠ 0)]
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1

theorem bm_upper (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    bm (cornerCut n ε) - 1 ≤ ε / ((n : ℝ) - ε) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n - ε := by linarith
  have h : bm (cornerCut n ε) ≤ n / ((n : ℝ) - ε) :=
    csInf_le ⟨1, fun _ hr => hr.1⟩ (cut_feasible hn he hu)
  rw [le_div_iff₀ hp]
  linarith [(le_div_iff₀ hp).mp h]

end Sharp
end CubeLocal
