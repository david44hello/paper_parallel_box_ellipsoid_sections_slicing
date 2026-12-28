-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.VolumeGeometry
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core

@[expose] public section
noncomputable section
open MeasureTheory Set LogConcaveEntropy278
open scoped Classical Pointwise ENNReal

namespace Fibers.Volume

variable {n : ℕ} {A B C : Set (Vec n)}

namespace Brunn

lemma body_nonempty (h : Body A) : A.Nonempty :=
  h.2.2.mono interior_subset

lemma body_pos (h : Body A) : 0 < volume.real A :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume h.2.2).trans_le (measure_mono interior_subset)).ne'
    h.1.measure_lt_top.ne

lemma blend_eq (a d : ℝ) (A B : Set (Vec n)) : blend a d A B = a • A + d • B := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

lemma root_pow (hn : 0 < n) (A : Set (Vec n)) : root A ^ n = volume.real A :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

lemma root_nonneg (A : Set (Vec n)) : 0 ≤ root A :=
  Real.rpow_nonneg measureReal_nonneg _

lemma root_pos (h : 0 < volume.real A) : 0 < root A := Real.rpow_pos_of_pos h _

lemma root_smul (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (A : Set (Vec n)) :
    root (a • A) = a * root A := by
  unfold root Measure.real
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
    abs_of_nonneg (pow_nonneg ha _), ENNReal.toReal_ofReal (pow_nonneg ha _),
    Real.mul_rpow (pow_nonneg ha _) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast ha hn.ne']

lemma vol_ne_zero (hn : 0 < n) (h : 0 < root A) : volume A ≠ 0 := by
  have hp := pow_pos h n
  rw [root_pow hn] at hp
  intro h0
  simp [Measure.real, h0] at hp

lemma subset_add (hn : 0 < n) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pA : 0 < root A) (pB : 0 < root B) (sub : A + B ⊆ C) :
    root A + root B ≤ root C := by
  have hi := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hn
    hA.measurableSet hB.measurableSet (vol_ne_zero hn pA) (vol_ne_zero hn pB)
    hA.measure_lt_top.ne hB.measure_lt_top.ne hC.measurableSet sub
  rw [one_div] at hi
  have hfin (S : Set (Vec n)) (hs : IsCompact S) :
      volume S ^ ((n : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hs.measure_lt_top.ne
  have hr := ENNReal.toReal_mono (hfin _ hC) hi
  rw [ENNReal.toReal_add (hfin _ hA) (hfin _ hB), ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr
  exact hr

lemma subset_weighted (hn : 0 < n) (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) (pA : 0 < root A) (pB : 0 < root B)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (sub : a • A + d • B ⊆ C) :
    a * root A + d * root B ≤ root C := by
  rw [← root_smul hn ha.le, ← root_smul hn hd.le]
  apply subset_add hn (hA.smul a) (hB.smul d) hC _ _ sub
  · rw [root_smul hn ha.le]
    exact mul_pos ha pA
  · rw [root_smul hn hd.le]
    exact mul_pos hd pB

end Brunn
end Fibers.Volume
