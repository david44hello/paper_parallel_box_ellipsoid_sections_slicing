-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MovingLawMarginal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278

namespace Fibers.MovingLaw

variable {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}
local notation "K" => movingSet (Length.finite b) f m
local notation "Z" => weighted (movingSet (Length.finite b) f m) V
local notation "μ" => Stability.base b V (fun i t => f t i)

variable (p : Stability.HalfProfile b V (fun i t => f t i))
  (h : Compatible (.finite b) f m)
include p h

theorem mass : (∫ z, Z z) = 1 := by
  simpa [measureReal_def, (base_prob p).measure_univ] using
    marginal_set p h MeasurableSet.univ

theorem potential_integrable : Integrable (fun z => V |head z| * Z z) := by
  let u := fun z : Vec (n+1) => potential b V (head z)
  have hu : Measurable u := (measurable_potential p).comp (measurable_pi_apply 0)
  have he : (fun z => V |head z| * Z z) =
      (K).indicator (fun z => u z * Real.exp (-u z)) / (fun _ => (2:ℝ)^(n+1)) := by
    funext z
    rw [weighted_eq p h, Pi.div_apply]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, ← mul_div_assoc]
      simp only [u, potential, ite_eq_left (show |head z| ∈ Ico 0 b from hz.1)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_div]
  rw [he]
  refine (integrable_indicator p.len h (hu.mul hu.neg.exp) (C := 1) ?_).div_const _
  intro z _
  have hz : 0 ≤ u z := potential_nonneg p _
  change |u z * Real.exp (-u z)| ≤ 1
  rw [abs_of_nonneg (mul_nonneg hz (Real.exp_pos _).le), Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (u z)]

theorem log_eq :
    (fun z => Z z * Real.log (Z z)) =
      fun z => -(V |head z| * Z z) - ((n:ℝ) + 1) * Real.log 2 * Z z := by
  funext z
  rw [weighted_eq p h]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_one]
    ring
  · rw [indicator_of_notMem hz]
    ring

theorem law : Law volume Z := by
  refine ⟨weighted_nonneg p h, weighted_integrable p h, mass p h, ?_⟩
  rw [log_eq p h]
  exact (potential_integrable p h).neg.sub ((weighted_integrable p h).const_mul _)

theorem entropy_eq :
    entropy volume Z = (∫ t, V t ∂μ) + ((n:ℝ) + 1) * Real.log 2 := by
  have hi : Integrable (fun z => -(V |head z| * Z z)) := (potential_integrable p h).neg
  rw [entropy, log_eq p h, integral_sub hi
    ((weighted_integrable p h).const_mul _), integral_neg, integral_const_mul,
    mass p h, integral_head p h V (potential_integrable p h)]
  ring

theorem second_moments : Affine.FiniteSecondMoments Z := by
  intro i
  obtain ⟨T,hT,hsub⟩ := subset_compact p.len h
  have hc : Continuous (fun z : Vec (n+1) => z i ^ 2) := by fun_prop
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
  refine ((weighted_integrable p h).const_mul C).mono'
    (hc.aestronglyMeasurable.mul (weighted_integrable p h).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (weighted_nonneg p h z)]
  by_cases hz : z ∈ K
  · exact mul_le_mul_of_nonneg_right (hC z (hsub hz)) (weighted_nonneg p h z)
  rw [weighted_eq p h, indicator_of_notMem hz, mul_zero, mul_zero]

omit p in
theorem symmetric : Symmetric K := by
  intro z
  change (|head z| ∈ _ ∧ _) ↔ (|head (-z)| ∈ _ ∧ _)
  rw [show head (-z) = -head z from rfl, abs_neg]
  refine and_congr_right fun hz => ?_
  rw [h.1 (head z) hz]
  simp only [rest, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

theorem even (z : Vec (n+1)) : Z (-z) = Z z := by
  rw [weighted_eq p h, weighted_eq p h]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, indicator_of_mem ((symmetric h z).mp hz)]
    simp only [head, Pi.neg_apply, abs_neg]
  rw [indicator_of_notMem hz, indicator_of_notMem (mt (symmetric h z).mpr hz)]

theorem mean_zero : Affine.mean Z = 0 := by
  funext i
  have he := (Measure.measurePreserving_neg (volume : Measure (Vec (n+1)))).integral_comp
    (MeasurableEquiv.neg _).measurableEmbedding (fun z => z i * Z z)
  simp only [Pi.neg_apply, even p h, neg_mul, integral_neg] at he
  change (∫ z, z i * Z z) = 0
  linarith

end Fibers.MovingLaw
