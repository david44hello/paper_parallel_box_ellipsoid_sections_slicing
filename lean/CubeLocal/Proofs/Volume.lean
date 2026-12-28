-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Basic
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open scoped Pointwise
variable {n : ℕ}

def volRoot (K : Set (Space n)) : ℝ := (vol K) ^ ((n : ℝ)⁻¹)

theorem volRoot_nonneg (K : Set (Space n)) : 0 ≤ volRoot K :=
  Real.rpow_nonneg measureReal_nonneg _

theorem volRoot_pow (hn : 0 < n) (K : Set (Space n)) : volRoot K ^ n = vol K :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

theorem volRoot_mono {A B : Set (Space n)} (h : A ⊆ B) (hB : volume B ≠ ∞) :
    volRoot A ≤ volRoot B :=
  Real.rpow_le_rpow measureReal_nonneg (measureReal_mono h hB) (by positivity)

theorem vol_smul {r : ℝ} (hr : 0 ≤ r) (A : Set (Space n)) :
    vol (r • A) = r ^ n * vol A := by
  simp only [vol, Measure.real, Measure.addHaar_smul_of_nonneg volume hr,
    Module.finrank_fin_fun, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem volRoot_smul (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (A : Set (Space n)) :
    volRoot (r • A) = r * volRoot A := by
  unfold volRoot
  rw [vol_smul hr, Real.mul_rpow (pow_nonneg hr n) (show 0 ≤ vol A from measureReal_nonneg),
    Real.pow_rpow_inv_natCast hr hn.ne']

theorem brunn_subset (hn : 0 < n) {A B C : Set (Space n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hAt : volume A ≠ ∞) (hBt : volume B ≠ ∞) (hCt : volume C ≠ ∞)
    (h : A + B ⊆ C) : volRoot A + volRoot B ≤ volRoot C := by
  by_cases ha0 : volume A = 0
  · obtain ⟨a, hma⟩ := ha
    have hsub : (fun b => a + b) '' B ⊆ C := by
      rintro _ ⟨b, hmb, rfl⟩
      exact h ⟨a, hma, b, hmb, rfl⟩
    have hh := volRoot_mono hsub hCt
    have he : volume ((fun b => a + b) '' B) = volume B := by
      rw [show (fun b => a + b) '' B = (fun b => -a + b) ⁻¹' B by
        ext b; simp]
      exact measure_preimage_add _ _ _
    have hr : 0 < (n : ℝ)⁻¹ := by positivity
    simpa only [volRoot, vol, Measure.real, he, ha0, ENNReal.toReal_zero,
      Real.zero_rpow hr.ne', zero_add] using hh
  by_cases hb0 : volume B = 0
  · obtain ⟨b, hmb⟩ := hb
    have hsub : (fun a => b + a) '' A ⊆ C := by
      rintro _ ⟨a, hma, rfl⟩
      exact h ⟨a, hma, b, hmb, add_comm _ _⟩
    have hh := volRoot_mono hsub hCt
    have he : volume ((fun a => b + a) '' A) = volume A := by
      rw [show (fun a => b + a) '' A = (fun a => -b + a) ⁻¹' A by
        ext a; simp]
      exact measure_preimage_add _ _ _
    have hr : 0 < (n : ℝ)⁻¹ := by positivity
    simpa only [volRoot, vol, Measure.real, he, hb0, ENNReal.toReal_zero,
      Real.zero_rpow hr.ne', add_zero] using hh
  have hi := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hn hA hB ha0 hb0 hAt hBt hC h
  have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hh := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg h0 hCt) hi
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg h0 hAt)
    (ENNReal.rpow_ne_top_of_nonneg h0 hBt)] at hh
  simpa only [volRoot, vol, Measure.real, ← ENNReal.toReal_rpow, one_div] using hh

end CubeLocal
