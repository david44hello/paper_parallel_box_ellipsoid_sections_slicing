-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Entropy
public import CubeLocal.Proofs.UniformBody
public import CubeLocal.Radial.PaperLib.Geometry.IsotropicConvex.BallBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

/-- The peak-normalized weight in Lemma 5.1. -/
def w (f : Density n) : Density n := fun x => f x / f 0

/-- The unnormalized mass. -/
def Z (f : Density n) : ℝ := 1 / f 0

/-- Values on the zero set are immaterial. With Lean's log they are zero. -/
def V (f : Density n) : Density n := fun x => -Real.log (w f x)

/-- The radial moment body of order n+2. -/
def L (f : Density n) : Set (Space n) := Convex.ballBody ((n : ℝ) + 2) (w f)

theorem peak_pos (hf : EvenLaw f) : 0 < f 0 := by
  by_contra! h
  have hzero : ∀ x, f x = 0 := fun x => le_antisymm ((hf.maximum x).trans h) (hf.nonneg x)
  have hm := hf.mass
  simp [hzero] at hm

theorem Z_pos (hf : EvenLaw f) : 0 < Z f := one_div_pos.mpr (peak_pos hf)

theorem w_zero (hf : EvenLaw f) : w f 0 = 1 := div_self (peak_pos hf).ne'

theorem w_nonneg (hf : EvenLaw f) (x : Space n) : 0 ≤ w f x :=
  div_nonneg (hf.nonneg x) (peak_pos hf).le

theorem w_le_one (hf : EvenLaw f) (x : Space n) : w f x ≤ 1 :=
  (div_le_one (peak_pos hf)).mpr (hf.maximum x)

theorem w_measurable (hf : EvenLaw f) : Measurable (w f) :=
  hf.usc.measurable.div_const _

theorem w_eq (f : Density n) (x : Space n) : w f x = f x * Z f := by
  simp [w, Z, div_eq_mul_inv]

theorem w_mass (hf : EvenLaw f) : (∫ x, w f x) = Z f := by
  simp_rw [w_eq]
  rw [integral_mul_const, hf.mass, one_mul]

theorem w_concave (hf : EvenLaw f) : logConcave (w f) := by
  intro x y t ht hu
  simp only [w_eq, Real.mul_rpow (hf.nonneg _) (Z_pos hf).le]
  rw [mul_mul_mul_comm, ← Real.rpow_add (Z_pos hf), sub_add_cancel, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (hf.concave x y t ht hu) (Z_pos hf).le

theorem logConcave_ofReal {g : Density n} (hg : logConcave g) (hn : ∀ x, 0 ≤ g x) :
    TauCeti.LogConcave (fun x => ENNReal.ofReal (g x)) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [add_zero] at hab
    simp [hab]
  rw [ENNReal.ofReal_rpow_of_nonneg (hn x) ha, ENNReal.ofReal_rpow_of_nonneg (hn y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hn x) _), show a = 1 - b by linarith]
  exact ENNReal.ofReal_le_ofReal (hg _ _ _ hb' (by linarith))

theorem convex (hf : EvenLaw f) : Convex ℝ (L f) :=
  Convex.convex_ballBody (by positivity) (logConcave_ofReal (w_concave hf) (w_nonneg hf))

theorem measurableSet (hf : EvenLaw f) : MeasurableSet (L f) :=
  Convex.measurableSet_ballBody _ (w_measurable hf)

theorem symm (hf : EvenLaw f) (x : Space n) (hx : x ∈ L f) : -x ∈ L f :=
  (Convex.neg_mem_ballBody_iff (g := w f) (fun y => by simp [w, hf.even])).mpr hx

theorem w_integrable (hf : EvenLaw f) : Integrable (w f) :=
  hf.integrable.div_const _

theorem V_nonneg (hf : EvenLaw f) (x : Space n) : 0 ≤ V f x :=
  neg_nonneg.mpr (Real.log_nonpos (w_nonneg hf x) (w_le_one hf x))

theorem w_pos (hf : EvenLaw f) {x : Space n} (hx : 0 < f x) : 0 < w f x :=
  div_pos hx (peak_pos hf)

theorem exp_neg_V (hf : EvenLaw f) {x : Space n} (hx : 0 < f x) :
    Real.exp (-V f x) = w f x := by
  rw [V, neg_neg, Real.exp_log (w_pos hf hx)]

theorem w_smul (hf : EvenLaw f) (x : Space n) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    w f x ^ t ≤ w f (t • x) := by
  simpa [w_zero hf] using w_concave hf 0 x t ht ht'

theorem convex_superlevel (hf : EvenLaw f) (c : ℝ) :
    Convex ℝ {x | c ≤ f x} := by
  intro x hx y hy a b ha hb hab
  apply (ENNReal.ofReal_le_ofReal_iff (hf.nonneg _)).mp
  exact (le_min (ENNReal.ofReal_le_ofReal hx) (ENNReal.ofReal_le_ofReal hy)).trans
    ((logConcave_ofReal hf.concave hf.nonneg).ge_on_segment' ha hb hab)

theorem closed_superlevel (hf : EvenLaw f) (c : ℝ) : IsClosed {x | c ≤ f x} := by
  rw [show {x | c ≤ f x} = (f ⁻¹' Iio c)ᶜ by ext; simp]
  exact (hf.usc.isOpen_preimage c).isClosed_compl

/-- A full-dimensional convex set of finite volume must be bounded. For each x in it,
the half-size copy of a fixed compact piece about x meets a second compact piece. -/
theorem bounded_of_volume {K : Set (Space n)} (hK : Convex ℝ K) (hm : MeasurableSet K)
    (hpos : 0 < volume K) (hfin : volume K < ⊤) : Bornology.IsBounded K := by
  obtain ⟨C, hCK, hc, hC⟩ := hm.exists_lt_isCompact hpos
  let ε := ENNReal.ofReal |(1 / 2 : ℝ) ^ Module.finrank ℝ (Space n)| * volume C
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D, _, hd, hD⟩ := hm.exists_isCompact_sdiff_lt hfin.ne he.ne'
  obtain ⟨A, hA⟩ := hc.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hd.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * B + A, fun x hx => ?_⟩
  let T := AffineMap.homothety x (1 / 2 : ℝ)
  have hex : ∃ y ∈ C, T y ∈ D := by
    by_contra! h
    have hsub : T '' C ⊆ K \ D := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, h y hy⟩
      rw [show T = AffineMap.homothety x (1 / 2 : ℝ) from rfl, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
      exact hK hx (hCK hy) (by norm_num) (by norm_num) (by norm_num)
    have hle := measure_mono (μ := volume) hsub
    rw [show T = AffineMap.homothety x (1 / 2 : ℝ) from rfl,
      Measure.addHaar_image_homothety] at hle
    exact hD.not_ge hle
  obtain ⟨y, hy, hty⟩ := hex
  have heq : (2 : ℝ) • T y - y = x := by
    simp only [T, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    module
  calc
    ‖x‖ = ‖(2 : ℝ) • T y - y‖ := by rw [heq]
    _ ≤ ‖(2 : ℝ) • T y‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ 2 * B + A := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
      · exact hB _ hty
      · exact hA _ hy

theorem interior_of_volume {K : Set (Space n)} (hK : Convex ℝ K)
    (hpos : 0 < volume K) : (interior K).Nonempty := by
  by_contra h
  have hzero := hK.addHaar_frontier volume
  rw [frontier, Set.not_nonempty_iff_eq_empty.mp h, sdiff_empty] at hzero
  exact hpos.ne' (measure_mono_null subset_closure hzero)

theorem bounded_superlevel (hf : EvenLaw f) {c : ℝ} (hc : 0 < c) :
    Bornology.IsBounded {x | c ≤ f x} := by
  have hex : ∃ a : ℝ, 0 < a ∧ 0 < volume {x | a ≤ f x} := by
    by_contra! h
    have hn : volume (⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) ≤ f x}) = 0 :=
      measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h _ (by positivity))
    have hsup : Function.support f ⊆ ⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) ≤ f x} := by
      intro x hx
      have hp := lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
      exact mem_iUnion.mpr ⟨k, hk.le⟩
    have hp := (integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable).mp
      (by rw [hf.mass]; norm_num)
    exact hp.ne' (measure_mono_null hsup hn)
  obtain ⟨a, ha, hpos⟩ := hex
  have hb := bounded_of_volume (convex_superlevel hf (min a c))
    (closed_superlevel hf _).measurableSet
    (hpos.trans_le (measure_mono (fun x hx => (min_le_left a c).trans (show a ≤ f x from hx))))
    (hf.integrable.measure_ge_lt_top (lt_min ha hc))
  exact hb.subset fun x hx => (min_le_right a c).trans (show c ≤ f x from hx)

end BallMoment
end CubeLocal
