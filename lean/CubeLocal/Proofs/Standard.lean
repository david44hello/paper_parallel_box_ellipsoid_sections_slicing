-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.RadialGap.Covariance
public import CubeLocal.Proofs.CubeMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open Matrix

theorem stdCube_cov (n : ℕ) : cov (unif (stdCube n)) = 1 := by
  have he : (stdFrame n).toLinearMap.toMatrix' = (Real.sqrt 3) • (1 : Mat n) := by
    ext i j
    change (Real.sqrt 3) * (Pi.single j (1 : ℝ) : Space n) i =
      (Real.sqrt 3) * (1 : Mat n) i j
    simp [Pi.single_apply, Matrix.one_apply]
  rw [stdCube, RadialGap.cov_image (cube_body n) (stdFrame n), he, cov_cube, transpose_smul,
    transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, smul_smul, show Real.sqrt 3 * Real.sqrt 3 * (1/3 : ℝ) = 1 by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num, one_smul]

theorem stdCube_moments (n : ℕ) (i j : Fin n) :
    Integrable (fun x => x i * x j * unif (stdCube n) x) := by
  have hK := stdCube_body n
  have hc : Continuous (fun x : Space n => x i * x j * (vol (stdCube n))⁻¹) := by fun_prop
  have he : (fun x => x i * x j * unif (stdCube n) x) =
      (stdCube n).indicator (fun x => x i * x j * (vol (stdCube n))⁻¹) := by
    ext x
    by_cases hx : x ∈ stdCube n <;> simp [unif, hx]
  rw [he, integrable_indicator_iff hK.compact.measurableSet]
  exact hc.continuousOn.integrableOn_compact hK.compact

end CubeLocal
