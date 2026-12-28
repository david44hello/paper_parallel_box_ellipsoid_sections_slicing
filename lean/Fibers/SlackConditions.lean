-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackSlope

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

namespace Box

variable (P : Stability.HalfProfile L V f) (j : Fin d)

theorem tail_subset (hx : x ∈ Ico 0 L) : Ico x L ⊆ Ico 0 L := Ico_subset_Ico_left hx.1

include P j

theorem avg_ge (hx : x ∈ Ico 0 L) : V x ≤ (box L V f).avg x V := by
  have reg := regular P j
  rw [Profile.avg, le_div_iff₀ (mass_pos reg hx)]
  unfold Profile.mass
  rw [mul_comm, ← integral_mul_const]
  refine integral_mono_ae (((integrableOn_h reg).mono_set (tail_subset hx)).mul_const _)
    ((integrableOn_h_mul_V reg).mono_set (tail_subset hx)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact mul_le_mul_of_nonneg_left (P.mono hx (tail_subset hx ht) ht.1)
    (density_pos P (tail_subset hx ht)).le

omit j in
theorem int_sq (i : Fin d) :
    IntegrableOn (fun x => (box L V f).h x * f i x ^ 2) (Ico 0 L) := by
  have he := integrableOn_h_mul_entry (regular P i) i i
  simpa only [box, Matrix.diagonal_apply_eq, Length.axis, Length.tail] using he

omit j in
theorem avg_le (hx : x ∈ Ico 0 L) (i : Fin d) :
    (box L V f).avg x (fun t => f i t ^ 2) ≤ f i x ^ 2 := by
  have reg := regular P i
  rw [Profile.avg, div_le_iff₀ (mass_pos reg hx)]
  unfold Profile.mass
  rw [mul_comm (f i x ^ 2), ← integral_mul_const]
  refine integral_mono_ae ((int_sq P i).mono_set (tail_subset hx))
    (((integrableOn_h reg).mono_set (tail_subset hx)).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have ht' := tail_subset hx ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.pos i t ht').le
    (P.anti i hx ht' ht.1) 2) (density_pos P ht').le

theorem conditions : (box L V f).Conditions := by
  refine ⟨?_, fun x hx => (defect P hx).ge, ?_, ?_⟩
  · intro t ht
    rw [avg_diag]
    change (Matrix.diagonal (fun i => f i t ^ 2) - _).PosSemidef
    rw [Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (avg_le P ht i)
  · intro t ht
    have he := defect P (x := t) ht
    have hv := avg_ge P j (x := t) ht
    change (box L V f).V t ≤ (box L V f).avg t (box L V f).V at hv
    unfold Profile.D at he
    unfold Profile.Dstar
    linarith only [he,hv]
  apply (ae_restrict_iff' (measurableSet_axis _)).mpr
  filter_upwards [good_ae P, volume.ae_ne (0:ℝ)] with t hg hn ht
  exact slope P j ht (hg ht) ((axis_nonneg ht).lt_of_ne hn.symm)

theorem tail_reg : (box L V f).tailData.Regular :=
  Profile.regular_survival (regular P j) (conditions P j)

end Box

end Fibers.Slack
