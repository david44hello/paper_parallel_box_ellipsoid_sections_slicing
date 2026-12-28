-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.Body
public import CubeLocal.Proofs.Sharp.Exponents

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

/-- The union of the removed open caps, relative to the cube. -/
def caps (n : ℕ) (ε : ℝ) := cube n \ cornerCut n ε

theorem caps_meas (n : ℕ) (ε : ℝ) : MeasurableSet (caps n ε) :=
  (cube_body n).compact.isClosed.measurableSet.diff (cut_closed n ε).measurableSet

theorem caps_sub (n : ℕ) (ε : ℝ) : caps n ε ⊆ cube n := fun _ h => h.1

theorem mem_caps {x : Space n} :
    x ∈ caps n ε ↔ x ∈ cube n ∧ (n : ℝ) - ε < ∑ i, |x i| := by
  change (x ∈ cube n ∧ ¬(x ∈ cube n ∧ ∑ i, |x i| ≤ (n : ℝ) - ε)) ↔ _
  grind

private theorem slice (f : Space (n + 1) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ t : ℝ, ∫ y : Space n, f (Fin.cons t y) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hi := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [← hp.integral_comp' f]
  refine (integral_prod _ hi).trans ?_
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

private theorem cons_caps (t : ℝ) (y : Space n) :
    (Fin.cons t y : Space (n+1)) ∈ caps (n+1) ε ↔
    |t| ≤ 1 ∧ y ∈ caps n (ε + |t| - 1) := by
  simp only [mem_caps, mem_cube, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Nat.cast_succ]
  constructor
  · rintro ⟨⟨h, h'⟩, hs⟩
    exact ⟨h, h', by linarith⟩
  · rintro ⟨h, h', hs⟩
    exact ⟨⟨h, h'⟩, by linarith⟩

private def capSlice (n : ℕ) (ε : ℝ) : ℝ → ℝ :=
  (Ioc (1 - ε) 1).indicator (fun t => 2 ^ n * ((t - (1 - ε)) ^ n / n.factorial))

private theorem slice_integral (n : ℕ) (he : 0 < ε) :
    (∫ t : ℝ, capSlice n ε t + capSlice n ε (-t)) = 2 ^ (n+1) * loss (n+1) ε := by
  have hi : Integrable (capSlice n ε) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hi' : Integrable (fun t => capSlice n ε (-t)) :=
    hi.comp_neg
  rw [integral_add hi hi', integral_neg_eq_self]
  have hv : (∫ t, capSlice n ε t) = 2 ^ n * loss (n+1) ε := by
    unfold capSlice loss
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
      (show 1 - ε ≤ 1 by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
    have hp := intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ n)
      (a := 1 - ε) (b := 1) (-(1 - ε))
    simp only [add_neg_cancel, show 1 + -(1 - ε) = ε by ring, ← sub_eq_add_neg] at hp
    rw [hp, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hv, pow_succ]
  ring

private theorem cap_indicator (n : ℕ) (ε : ℝ) :
    (∫ x, (caps n ε).indicator (fun _ => (1 : ℝ)) x) = vol (caps n ε) := by
  rw [integral_indicator (caps_meas n ε), setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- Fubini recursion on the first coordinate. The two terminal intervals
give congruent sections with the remaining budget ε + |t| - 1. -/
theorem caps_vol (n : ℕ) (he : 0 < ε) (hu : ε < 1) :
    vol (caps n ε) = 2 ^ n * loss n ε := by
  induction n generalizing ε with
  | zero =>
    have hh : caps 0 ε = cube 0 := by
      ext x
      simp [mem_caps, he]
    simp [hh, cube_vol, loss]
  | succ n ih =>
    have hi : Integrable ((caps (n+1) ε).indicator (fun _ => (1 : ℝ))) := by
      apply IntegrableOn.integrable_indicator _ (caps_meas _ _)
      exact (integrableOn_const (measure_mono (caps_sub _ _) |>.trans_lt
        (cube_body _).compact.measure_lt_top).ne)
    rw [← cap_indicator, slice _ hi, ← slice_integral (n := n) he]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : |t| ≤ 1
    · have hf : (fun y : Space n =>
          (caps (n+1) ε).indicator (fun _ => (1 : ℝ)) (Fin.cons t y)) =
          (caps n (ε + |t| - 1)).indicator (fun _ => (1 : ℝ)) := by
        ext y
        have hm := cons_caps (ε := ε) t y
        by_cases h : y ∈ caps n (ε + |t| - 1)
        · rw [indicator_of_mem (hm.mpr ⟨ht, h⟩), indicator_of_mem h]
        · rw [indicator_of_notMem (mt (fun hh => (hm.mp hh).2) h), indicator_of_notMem h]
      rw [hf, cap_indicator]
      by_cases hs : 1 - ε < |t|
      · rw [ih (by linarith) (by linarith)]
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h] at ht hs ⊢
          rw [capSlice, indicator_of_mem (show t ∈ Ioc (1 - ε) 1 from ⟨hs, ht⟩),
            indicator_of_notMem (show -t ∉ Ioc (1 - ε) 1 from fun hm => by linarith [hm.1])]
          unfold loss
          rw [add_zero, show ε + t - 1 = t - (1 - ε) by ring]
        · rw [abs_of_nonpos h] at ht hs ⊢
          rw [capSlice, indicator_of_notMem
            (show t ∉ Ioc (1 - ε) 1 from fun hm => by linarith [hm.1]),
            indicator_of_mem (show -t ∈ Ioc (1 - ε) 1 from ⟨hs, ht⟩)]
          unfold loss
          rw [zero_add, show ε + -t - 1 = -t - (1 - ε) by ring]
      · have hzero : caps n (ε + |t| - 1) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hx', hx''⟩ := mem_caps.mp hx
          linarith [sum_cube hx']
        rw [hzero, capSlice, indicator_of_notMem
          (show t ∉ Ioc (1 - ε) 1 from fun hm => by linarith [hm.1, le_abs_self t]),
          indicator_of_notMem (show -t ∉ Ioc (1 - ε) 1 from fun hm => by
            linarith [hm.1, neg_le_abs t])]
        simp [vol]
    · have hzero (y : Space n) : (Fin.cons t y : Space (n+1)) ∉ caps (n+1) ε :=
        fun h => ht (cons_caps _ _ |>.mp h).1
      have hp : t ∉ Ioc (1 - ε) 1 := fun h => ht (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
      have hm : -t ∉ Ioc (1 - ε) 1 :=
        fun h => ht (abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)
      simp [hzero, capSlice, hp, hm]

end Sharp
end CubeLocal
