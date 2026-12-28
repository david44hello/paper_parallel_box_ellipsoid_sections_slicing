-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Max
public import CubeLocal.Proofs.ShellIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- The entropy estimate holds with any uniform reference on a symmetric
convex body. It does not require isotropic position. -/
theorem entropy_bound {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    (hi : Integrable (fun x => f x * Real.log (f x))) {K : Set (Space n)}
    (hK : Body K) (hd : tv f (unif K) < 1 / (3 * (n : ℝ))) :
    entropy f - Real.log (vol K) ≤ 2 * ((n : ℝ) + 1) * tv f (unif K) := by
  have hu := div_pos (inv_pos.mpr hK.vol_pos) (Real.exp_pos 1)
  exact entropy_of_tail hf hi hK.evenLaw hK.vol_pos
    (tail_bound hn hf hu (cut_below_peak hn hf hK hd))

end CubeLocal
