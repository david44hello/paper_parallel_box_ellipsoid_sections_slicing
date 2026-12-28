-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Reference
public import CubeLocal.Proofs.Neighborhood
public import CubeLocal.Proofs.CovCubeMissing
public import CubeLocal.Proofs.FrameCov

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

theorem gap_reframe {n : ℕ} (A : Frame n) {f : Density n} (hf : EvenLaw f) :
    gap (reframe A f) = gap f :=
  linear_gap A f hf hf.entropy_integrable (BallMoment.cov_integrable hf) (BallMoment.det_pos hf)

/-- Theorem 1.3. No hypothesis about a particular optimizing frame is needed. -/
theorem upper : UpperBound := by
  apply upper_of_frame_estimate
  intro n hn f hf A hd
  let B := A.symm.trans (stdFrame n)
  let F := reframe B f
  have hF := reframe_law B hf
  have hU := (stdCube_body n).evenLaw
  have htv : tv F (unif (stdCube n)) = tv f (unif (A '' cube n)) :=
    to_reference_tv f A (stdFrame n)
  have hdiff : Integrable (fun x => max (unif (stdCube n) x - F x) 0) :=
    (hU.integrable.sub hF.integrable).pos_part
  have hM := missing_cov F (unif (stdCube n)) hF.nonneg hU.nonneg
    (BallMoment.cov_integrable hF) (stdCube_moments n) (stdCube_cov n)
    unif_stdCube_support hdiff
  rw [← gap_reframe B hf, ← htv]
  exact upper_stdCube hn hF (htv.trans_lt hd) hM

end CubeLocal
