-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Survival
public import Fibers.ClockAverage

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Matrix Matrix.Norms.Operator
namespace Fibers.Clock
open Global
variable {d : ℕ} {p : Profile d} (reg : p.Regular) (cond : p.Conditions)

include reg
theorem average_matrix_ac : MatrixAC p.tailData.A :=
  fun i j => avg_ac reg (continuousOn_entry reg i j) (integrableOn_h_mul_entry reg i j)

theorem average_matrix_motion {t : ℝ} (ht : 0 < t) :
    HasDerivAt p.tailData.A (p.tailData.A t - p.tailData.M t) t :=
  Det.hasDerivAt_matrix_iff.mpr fun i j =>
    avg_derivative reg (continuousOn_entry reg i j) (integrableOn_h_mul_entry reg i j) ht

include cond
theorem tail_motion : ∀ᵐ t : ℝ, 0 ≤ t →
    p.tailData.Velocity t (p.dotM (p.clock t)) ∧ (p.dotM (p.clock t)).IsSymm ∧
      p.slopeSq (p.clock t) ≤ p.a (p.clock t) * (1 - p.a (p.clock t)) := by
  have hz := scale_antitone reg cond
  filter_upwards [volume.ae_ne (0:ℝ),scale_motion reg,logh_motion reg,matrix_motion reg,
    ae_clock reg (Spectral.dotM_isSymm_ae reg),ae_clock reg cond.slope] with t hn hs hl hm hv ha ht
  have ht' := ht.lt_of_ne hn.symm
  refine ⟨⟨z_pos reg (clock_mem reg ht), hasDerivAt_clock reg ht', hs ht, hl ht,
    ?_,?_,?_, hm ht, average_matrix_motion reg ht'⟩,hv ht,ha ht⟩
  · exact avg_derivative reg continuousOn_id (integrableOn_h_mul_id reg hz) ht'
  · exact avg_derivative reg (f := fun x => x ^ 2) (by fun_prop) (profile_second_moment reg cond) ht'
  · exact avg_derivative reg (continuousOn_V reg) (integrableOn_h_mul_V reg) ht'

theorem tail_regular_of_half
    (hpos : ∀ t, 0 ≤ t → (p.A (p.clock t)).PosDef)
    (hlo : ∀ t, 0 ≤ t → (2 • p.A (p.clock t) - p.M (p.clock t)).PosSemidef) :
    p.tailData.Regular := by
  have hz := scale_antitone reg cond
  refine ⟨clock_ac reg, scale_ac reg, fun t ht => z_pos reg (clock_mem reg ht),
    avg_ac reg continuousOn_id (integrableOn_h_mul_id reg hz),
    avg_ac reg (f := fun x => x^2) (by fun_prop) (profile_second_moment reg cond),
    comp_ac reg reg.ac_V, avg_ac reg (continuousOn_V reg) (integrableOn_h_mul_V reg), logh_ac reg,
    average_matrix_ac reg, fun i j => comp_ac reg (reg.ac_M i j), hpos,
    fun _ ht => reg.matrix _ (clock_mem reg ht),
    fun _ ht => cond.comparison _ (clock_mem reg ht), hlo,
    fun _ ht => sub_nonneg.mp (cond.pointwise _ (clock_mem reg ht)),
    fun _ ht => sub_nonneg.mp (cond.averaged _ (clock_mem reg ht)),
    fun _ ht => r_le_one reg hz ht, fun _ ht => q_le_two reg hz ht, ?_⟩
  filter_upwards [tail_motion reg cond] with t he ht
  exact ⟨_,he ht⟩

theorem sign_of_half
    (hpos : ∀ t, 0 ≤ t → (p.A (p.clock t)).PosDef)
    (hlo : ∀ t, 0 ≤ t → (2 • p.A (p.clock t) - p.M (p.clock t)).PosSemidef) :
    p.lhs ≤ p.rhs := by
  have ha := hpos 0 le_rfl
  rw [clock_zero reg] at ha
  exact (sign_iff reg ha.det_pos).1.mpr (tail_regular_of_half reg cond hpos hlo).comparison

end Fibers.Clock
