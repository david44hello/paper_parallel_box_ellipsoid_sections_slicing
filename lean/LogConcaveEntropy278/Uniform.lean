-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X}

def uniform (μ : Measure X) (K : Set X) : X → ℝ := K.indicator (fun _ => (μ.real K)⁻¹)

theorem law_uniform (hK : MeasurableSet K) (hV : 0 < μ.real K) : Law μ (uniform μ K) := by
  have hm : (∫ x, uniform μ K x ∂μ) = 1 := by
    rw [uniform, integral_indicator_const _ hK, smul_eq_mul, mul_inv_cancel₀ hV.ne']
  have hi : Integrable (uniform μ K) μ := Integrable.of_integral_ne_zero (by rw [hm]; exact one_ne_zero)
  refine ⟨fun x => ?_, hi, hm, ?_⟩
  · by_cases hx : x ∈ K <;> simp [uniform, hx, hV.le]
  · refine (hi.mul_const (Real.log (μ.real K)⁻¹)).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K <;> simp [uniform, hx]

theorem entropy_uniform (hK : MeasurableSet K) (hV : 0 < μ.real K) :
    entropy μ (uniform μ K) = Real.log (μ.real K) := by
  have h : (fun x => uniform μ K x * Real.log (uniform μ K x)) =
      fun x => uniform μ K x * Real.log (μ.real K)⁻¹ := by
    funext x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  rw [entropy, h, integral_mul_const, (law_uniform hK hV).mass, one_mul, Real.log_inv, neg_neg]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The uniform specialization, for any coordinates in positive dimension. -/
theorem gap_uniform [Nonempty ι] (hK : MeasurableSet K) (hV : 0 < μ.real K)
    {C : Matrix ι ι ℝ} (hC : 0 < C.det) :
    gap (entropy μ (uniform μ K)) C =
      -2 * (Fintype.card ι : ℝ) * Real.log (Real.sqrt 12 * isotropicConstant (μ.real K) C) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : 0 < C.det / μ.real K ^ 2 := by positivity
  rw [entropy_uniform hK hV, gap, isotropicConstant,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq _).ne',
    Real.log_sqrt (by norm_num), Real.log_rpow hq, Real.log_div hC.ne' (by positivity),
    Real.log_pow]
  push_cast
  field_simp
  ring

/-- Divide the uniform entropy identity by two when the gap vanishes. -/
theorem entropy_of_gap_zero {h : ℝ} {C : Matrix ι ι ℝ} (h0 : gap h C = 0) :
    h = ((Fintype.card ι : ℝ) * Real.log 12 + Real.log C.det) / 2 := by
  unfold gap at h0
  linarith

theorem gap_block_add (a b : ℝ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    gap (a + b) (Matrix.fromBlocks A 0 0 B) = gap a A + gap b B := by
  rw [gap, gap, gap, Matrix.det_fromBlocks_zero₂₁, Real.log_mul ha hb, Fintype.card_sum]
  push_cast
  ring

/-- A joint entropy bound gives gap subadditivity when the two blocks are uncorrelated. -/
theorem gap_block_le {h a b : ℝ} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hs : h ≤ a + b) :
    gap h (Matrix.fromBlocks A 0 0 B) ≤ gap a A + gap b B := by
  rw [← gap_block_add a b ha hb]
  unfold gap
  linarith

end LogConcaveEntropy278
