-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.RadialBase
public import Fibers.RadialTrace
public import Fibers.Tangent
public import Fibers.Rigidity

@[expose] public section
noncomputable section
open Matrix Set MeasureTheory Real
open scoped Topology

namespace Fibers
open Clock
namespace RadialTrace

variable {d : ℕ} {p : Profile d} {x : ℝ}

theorem slope_at (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hp : 0 < x) (hv : DifferentiableAt ℝ p.V x)
    (hm : ∀ i j, DifferentiableAt ℝ (fun t => p.M t i j) x) :
    p.slopeSq x ≤ p.a x * (1 - p.a x) := by
  have hM := reg.matrix x hx
  obtain ⟨C,_,hC,_,_⟩ := Spectral.exists_congruence hM hM
    (by rw [sub_self]; exact PosSemidef.zero)
    (by rw [two_smul, add_sub_cancel_right]; exact hM.posSemidef)
  obtain ⟨hB,ht⟩ := Tangent.radial reg rad hx hp hC hm
  let w := hB.isHermitian.eigenvalues
  have hw : ∀ i, 0 ≤ w i := fun i => hB.eigenvalues_nonneg i
  have hsum : p.a x = (∑ i, w i) + p.z x * deriv p.V x := by
    have he : (Tangent.B p x C).trace = ∑ i, w i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq,w] using hB.isHermitian.trace_eq_sum_eigenvalues
    rw [← he]
    exact log_slope reg rad hx hp hC hv hm
  have hsq : p.slopeSq x = ∑ i, w i ^ 2 :=
    (relative_square hC).trans (eigen_sq hB.isHermitian)
  have hv' := potential_slope reg rad hx hp
  have ha : 0 ≤ p.a x := by rw [hsum]; exact add_nonneg (Finset.sum_nonneg fun i _ => hw i) hv'
  have hs : 0 ≤ p.slopeSq x := by rw [hsq]; positivity
  rcases ha.eq_or_lt with h | h
  · have hz : ∑ i, w i = 0 := by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i]
    have hw' : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hz i (Finset.mem_univ _)
    simp [hsq,hw',← h]
  refine RadialBase.slope_of_pos reg hx h hs ?_
  intro u hu hy
  obtain ⟨_,_,hprod,hf⟩ := ht u hu hy
  obtain ⟨hpos,hbound⟩ := RadialJensen.estimate (l := p.slopeSq x / p.a x)
    hw hv' h hsum (by rw [hsq]) hu hf
  refine (density_tangent reg rad hx hC hv hu hy).trans
    ((mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans (hbound.trans_eq ?_))
  rw [RadialBase.tangent, mul_comm (p.slopeSq x / p.a x) u, max_eq_left hpos.le,
    neg_mul, neg_mul, mul_comm u (p.a x)]

theorem conditions (reg : p.Regular) (rad : p.Radial) : p.Conditions := by
  refine ⟨fun _ hx => RadialBase.comparison reg rad hx, fun _ hx => RadialBase.pointwise reg rad hx,
    fun _ hx => RadialBase.averaged reg rad hx, ?_⟩
  have hd := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_diff reg (reg.ac_M i j)
  filter_upwards [ae_restrict_mem (measurableSet_axis _),Measure.ae_ne _ (0:ℝ),
    ae_diff reg reg.ac_V,hd] with x hx hn hv hm
  exact slope_at reg rad hx ((axis_nonneg hx).lt_of_ne hn.symm) hv hm

end RadialTrace

/-- Proposition 3.1 with the full conclusion of Theorem 2.1. -/
theorem concave_radii : Profile.RadialClaim :=
  Profile.radial_of_conditions Profile.profile (fun _ _ => RadialTrace.conditions)

end Fibers
