-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Converse
public import CubeLocal.Proofs.TvSplit
public import CubeLocal.Proofs.Standard
public import CubeLocal.Proofs.EntropyBound
public import CubeLocal.Proofs.DetTrace
public import CubeLocal.Proofs.BallMoment.Covariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {f : Density n}

theorem EvenLaw.entropy_integrable (hf : EvenLaw f) :
    Integrable (fun x => f x * Real.log (f x)) := by
  refine ((hf.integrable.mul_const (Real.log (f 0))).sub (BallMoment.Vf_integrable hf)).congr ?_
  refine ae_of_all _ fun x => ?_
  simp only [Pi.sub_apply]
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [BallMoment.V, BallMoment.w, Real.log_div hx.ne' (BallMoment.peak_pos hf).ne']
  ring

theorem unif_stdCube_support (x : Space n) (hx : unif (stdCube n) x ≠ 0) :
    sqNorm x ≤ 3 * n := by
  apply stdCube_norm
  by_contra h
  exact hx (by simp [unif, h])

theorem upper_stdCube (hn : 2 ≤ n) (hf : EvenLaw f)
    (hd : tv f (unif (stdCube n)) < 1 / (3 * (n : ℝ)))
    (hmiss : ∃ M : Mat n, M.PosSemidef ∧ (cov f - (1 - M)).PosSemidef ∧
      M.trace ≤ 3 * n * (∫ x, max (unif (stdCube n) x - f x) 0)) :
    gap f ≤ upperFn n (tv f (unif (stdCube n))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht : 3 * n * tv f (unif (stdCube n)) < 1 := by
    have hit := (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * n)).mp hd
    linarith
  obtain ⟨M, hm, ha, hb⟩ := hmiss
  rw [tv_pos_part hf.mass (stdCube_body n).evenLaw.mass] at hb
  have he := entropy_bound hn hf hf.entropy_integrable (stdCube_body n) hd
  have hdet := det_ge_one_sub_trace _ _ hm ha (hb.trans_lt ht)
  exact upper_of_entropy_det (stdCube_logvol n) he
    (le_trans (sub_le_sub_left hb 1) hdet) (sub_pos.mpr ht)

end CubeLocal
