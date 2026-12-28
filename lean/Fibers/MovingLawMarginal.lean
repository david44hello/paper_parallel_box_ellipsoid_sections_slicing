-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BlocksLawAxis
public import Fibers.MovingLawBox
public import Fibers.MovingLawSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Fibers.MovingLaw

variable {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

local notation "K" => movingSet (Length.finite b) f m
local notation "μ" => Stability.base b V (fun i t => f t i)
local notation "D" => Stability.density V (fun i t => f t i)

/-- Section volumes for any finite-volume comparison region, including
sets whose sections are prescribed only almost everywhere. -/
theorem volume_sections {T : Set (Vec (n+1))} (ht : MeasurableSet T) (hf : volume T < ⊤) :
    volume.real T = ∫ x, volume.real (sectionAt T x) := by
  have hi : Integrable (T.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const hf.ne).integrable_indicator ht
  have he := integral_cons hi
  rw [integral_indicator ht, setIntegral_const, smul_eq_mul, mul_one] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  have hc : Continuous (fun y : Vec n => Fin.cons x y : Vec n → Vec (n+1)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hs : MeasurableSet (sectionAt T x) := ht.preimage hc.measurable
  have eq (y : Vec n) : T.indicator (fun _ => (1:ℝ)) (Fin.cons x y) =
      (sectionAt T x).indicator (fun _ => 1) y := by
    by_cases hy : Fin.cons x y ∈ T
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ sectionAt T x from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ sectionAt T x from hy)]
  dsimp only
  simp_rw [eq]
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

/-- Fubini followed by reflection. Only the section integrals need to be even. -/
theorem integral_symmetric {g : Vec (n+1) → ℝ} (hg : Integrable g) (q : ℝ → ℝ)
    (hin : ∀ x : ℝ, |x| ∈ Ico 0 b → (∫ y : Vec n, g (Fin.cons x y)) = q |x|)
    (hout : ∀ x : ℝ, |x| ∉ Ico 0 b → ∀ y : Vec n, g (Fin.cons x y) = 0) :
    (∫ z, g z) = 2 * ∫ t in Ico 0 b, q t := by
  have he (x : ℝ) : (∫ y : Vec n, g (Fin.cons x y)) = (Ico 0 b).indicator q |x| := by
    by_cases hx : |x| ∈ Ico 0 b
    · rw [hin x hx, indicator_of_mem hx]
    · simp [hout x hx, indicator_of_notMem hx]
  have hi : IntegrableOn q (Ico 0 b) := by
    apply (integrable_slice hg).integrableOn.congr_fun _ measurableSet_Ico
    intro x hx
    dsimp only
    rw [he, abs_of_nonneg hx.1, indicator_of_mem hx]
  rw [integral_cons hg]
  simp_rw [he]
  exact (BlocksLaw.reflect (L := .finite b) hi).2

theorem cons_mem (x : ℝ) (y : Vec n) :
    Fin.cons x y ∈ K ↔ |x| ∈ Ico 0 b ∧ y ∈ box (m x) (f |x|) := by
  simp only [movingSet, mem_ofPred_eq, head, rest, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem cons_indicator (w : ℝ → ℝ) {x : ℝ} (hx : |x| ∈ Ico 0 b) (y : Vec n) :
    (K).indicator (fun z => w |head z|) (Fin.cons x y) =
      (box (m x) (f |x|)).indicator (fun _ => w |x|) y := by
  by_cases hy : y ∈ box (m x) (f |x|)
  · rw [indicator_of_mem ((cons_mem x y).mpr ⟨hx,hy⟩), indicator_of_mem hy]
    simp [head]
  · rw [indicator_of_notMem (fun h => hy ((cons_mem x y).mp h).2), indicator_of_notMem hy]

variable (p : Stability.HalfProfile b V (fun i t => f t i))
include p

theorem base_integral (q : ℝ → ℝ) :
    (∫ t, q t ∂μ) = ∫ t in Ico 0 b, q t * D t := by
  have hi : IntegrableOn D (Ioo 0 b) := by
    apply Integrable.of_integral_ne_zero
    have hm := p.mass
    rw [Stability.prim, intervalIntegral.integral_of_le p.len.le, integral_Ioc_eq_integral_Ioo] at hm
    exact hm.trans_ne one_ne_zero
  rw [Stability.base, Stability.law,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal (by simp),
    integral_Ico_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hp : 0 < D t := mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    p.pos i t (Ioo_subset_Ico_self ht))
  rw [smul_eq_mul, ENNReal.toReal_ofReal hp.le, mul_comm]

theorem base_prob : IsProbabilityMeasure μ := by
  have hi := base_integral p (fun _ => 1)
  have hm := p.mass
  rw [Stability.prim, intervalIntegral.integral_of_le p.len.le, integral_Ioc_eq_integral_Ioo] at hm
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, integral_Ico_eq_integral_Ioo,
    hm, Measure.real] at hi
  have ht := (ENNReal.toReal_pos_iff.mp (show 0 < (μ univ).toReal by rw [hi]; norm_num)).2
  rw [isProbabilityMeasure_iff, ← ENNReal.ofReal_toReal ht.ne, hi, ENNReal.ofReal_one]

/-- Convert an even section computation directly to an expectation of the
absolute base coordinate under the normalized half-profile. -/
theorem integral_eq_base {g : Vec (n+1) → ℝ} (hg : Integrable g) (a : ℝ) (q : ℝ → ℝ)
    (hin : ∀ x : ℝ, |x| ∈ Ico 0 b →
      (∫ y : Vec n, g (Fin.cons x y)) = q |x| * (a * D |x|))
    (hout : ∀ x : ℝ, |x| ∉ Ico 0 b → ∀ y : Vec n, g (Fin.cons x y) = 0) :
    (∫ z, g z) = (2 * a) * ∫ t, q t ∂μ := by
  rw [integral_symmetric hg (fun t => q t * (a * D t)) hin hout, base_integral p,
    mul_assoc, ← integral_const_mul a]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

variable (h : Compatible (.finite b) f m)
include h

omit p in
/-- Unweighted Fubini formula, also available for a comparison box whose
widths and base interval have not been normalized. -/
theorem volume_cut_of_nonneg (hb : 0 < b) (hf : ∀ i, ∀ t ∈ Ico 0 b, 0 ≤ f t i)
    {s : Set ℝ} (hs : MeasurableSet s) :
    volume.real (K ∩ {z | |head z| ∈ s}) =
      2^(n+1) * ∫ t in Ico 0 b ∩ s, ∏ i, f t i := by
  let T := K ∩ {z | |head z| ∈ s}
  have ht : MeasurableSet T := (measurableSet h).inter
    (hs.preimage (measurable_pi_apply (0 : Fin (n+1))).abs)
  have hi : Integrable (T.indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left)
      (volume_lt_top hb h)).ne).integrable_indicator ht
  have aux : (∫ z, T.indicator (fun _ => (1 : ℝ)) z) =
      2 * ∫ t in Ico 0 b, s.indicator (fun t => 2^n * ∏ i, f t i) t := by
    apply integral_symmetric hi
    · intro x hx
      by_cases hsx : |x| ∈ s
      · have he (y : Vec n) : T.indicator (fun _ => (1 : ℝ)) (Fin.cons x y) =
            (box (m x) (f |x|)).indicator (fun _ => 1) y := by
          have hty : Fin.cons x y ∈ T ↔ y ∈ box (m x) (f |x|) := by
            simp only [T, mem_inter_iff, cons_mem, hx, mem_ofPred_eq, head, Fin.cons_zero, hsx, true_and, and_true]
          by_cases hy : y ∈ box (m x) (f |x|)
          · rw [indicator_of_mem (hty.mpr hy), indicator_of_mem hy]
          · rw [indicator_of_notMem (mt hty.mp hy), indicator_of_notMem hy]
        simp_rw [he]
        rw [box_mass _ _ _ (fun i => hf i _ hx), mul_one, indicator_of_mem hsx]
      · simp [T, indicator, head, hsx]
    · intro x hx y
      exact indicator_of_notMem (fun hz : Fin.cons x y ∈ T => hx ((cons_mem x y).mp hz.1).1) (fun _ => (1 : ℝ))
  rw [integral_indicator ht, setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator hs, Measure.restrict_restrict hs, inter_comm s,
    integral_const_mul, ← mul_assoc, ← pow_succ'] at aux
  exact aux

theorem volume_cut {s : Set ℝ} (hs : MeasurableSet s) :
    volume.real (K ∩ {z | |head z| ∈ s}) =
      2^(n+1) * ∫ t in Ico 0 b ∩ s, ∏ i, f t i := by
  exact volume_cut_of_nonneg h p.len (fun i t ht => (p.pos i t ht).le) hs

theorem raw_integrable : Integrable ((K).indicator (fun z => Real.exp (-V |head z|))) := by
  have he : (K).indicator (fun z => Real.exp (-V |head z|)) =
      (K).indicator (fun z => Real.exp (-potential b V (head z))) := by
    funext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, potential, ite_eq_left (show |head z| ∈ Ico 0 b from hz.1)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [he]
  apply integrable_indicator p.len h
    (((measurable_potential p).comp (measurable_pi_apply 0)).neg.exp) (C := 1)
  intro z _
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (potential_nonneg p _))

theorem normalizer :
    (∫ z, (K).indicator (fun z => Real.exp (-V |head z|)) z) = 2^(n+1) := by
  have := base_prob p
  rw [integral_eq_base p (raw_integrable p h) (2^n) (fun _ => 1)]
  · simp [pow_succ']
  · intro x hx
    simp_rw [cons_indicator (fun t => Real.exp (-V t)) hx]
    rw [box_mass _ _ _ (fun i => (p.pos i _ hx).le), Stability.density]
    ring
  · intro x hx y
    exact indicator_of_notMem (fun hz => hx ((cons_mem x y).mp hz).1) _

theorem weighted_eq (z : Vec (n+1)) :
    weighted K V z = (K).indicator (fun z => Real.exp (-V |head z|) / 2^(n+1)) z := by
  rw [weighted, normalize, normalizer p h]
  by_cases hz : z ∈ K <;> simp [hz]

theorem weighted_slice {x : ℝ} (hx : |x| ∈ Ico 0 b) (y : Vec n) :
    weighted K V (Fin.cons x y) =
      (box (m x) (f |x|)).indicator (fun _ => Real.exp (-V |x|) / 2^(n+1)) y := by
  rw [weighted_eq p h]
  exact cons_indicator (fun t => Real.exp (-V t) / 2^(n+1)) hx y

theorem weighted_out {x : ℝ} (hx : |x| ∉ Ico 0 b) (y : Vec n) :
    weighted K V (Fin.cons x y) = 0 := by
  rw [weighted_eq p h]
  exact indicator_of_notMem (fun hz => hx ((cons_mem x y).mp hz).1) _

theorem weighted_integrable : Integrable (weighted K V) :=
  (raw_integrable p h).div_const _

theorem weighted_nonneg (z : Vec (n+1)) : 0 ≤ weighted K V z := by
  rw [weighted_eq p h]
  exact indicator_nonneg (fun _ _ => by positivity) z

omit h p in
theorem mass_factor (x : ℝ) :
    2^n * (∏ i, f |x| i) * (Real.exp (-V |x|) / 2^(n+1)) =
      (1/2) * D |x| := by
  rw [pow_succ, Stability.density]
  field_simp

theorem marginal (x : ℝ) :
    (∫ y : Vec n, weighted K V (Fin.cons x y)) =
      (Ico 0 b).indicator (fun t => (1/2) * D t) |x| := by
  by_cases hx : |x| ∈ Ico 0 b
  · simp_rw [weighted_slice p h hx]
    rw [box_mass _ _ _ (fun i => (p.pos i _ hx).le), mass_factor, indicator_of_mem hx]
  · simp [weighted_out p h hx, hx]

theorem integral_head (q : ℝ → ℝ)
    (hi : Integrable (fun z => q |head z| * weighted K V z)) :
    (∫ z, q |head z| * weighted K V z) = ∫ t, q t ∂μ := by
  rw [integral_eq_base p hi (1/2) q]
  · ring
  · intro x hx
    simp only [head, Fin.cons_zero, integral_const_mul, marginal p h, indicator_of_mem hx]
  · intro x hx y
    rw [weighted_out p h hx, mul_zero]

theorem marginal_set {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ z in {z | |head z| ∈ s}, weighted K V z) = (μ).real s := by
  have ht : MeasurableSet {z : Vec (n+1) | |head z| ∈ s} :=
    hs.preimage (measurable_pi_apply (0 : Fin (n+1))).abs
  have he : (fun z => s.indicator (fun _ => (1:ℝ)) |head z| * weighted K V z) =
      {z | |head z| ∈ s}.indicator (weighted K V) := by
    funext z
    by_cases hz : |head z| ∈ s <;> simp [hz]
  have hi := (weighted_integrable p h).indicator ht
  rw [← integral_indicator ht, ← he, integral_head p h _ (he.symm ▸ hi),
    integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

/-- Probability analogue of `volume_cut`, with the potential included. -/
theorem marginal_cut {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ z in {z | |head z| ∈ s}, weighted K V z) = ∫ t in Ico 0 b ∩ s, D t := by
  have he := base_integral p (s.indicator (fun _ => 1))
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at he
  rw [marginal_set p h hs, he]
  simp_rw [← indicator_mul_left s (fun _ => 1) D, one_mul]
  rw [integral_indicator hs, Measure.restrict_restrict hs, inter_comm s]

/-- Pointwise domination on the support, for the comparison with the full cube. -/
theorem weighted_le (z : Vec (n+1)) : weighted K V z ≤ ((2:ℝ)^(n+1))⁻¹ := by
  rw [weighted_eq p h]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, ← one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    exact p.zero ▸ p.mono ⟨le_rfl, p.len⟩ hz.1 (abs_nonneg _)
  rw [indicator_of_notMem hz]
  positivity

end Fibers.MovingLaw
