-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchur

@[expose] public section
/-! # Uniform bodies described by intervals
Product coordinates and exact moments.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section Packing
variable {E ι : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Write the axial and transverse coordinates into the given slots. -/
def pack (e : E ≃ₗ[ℝ] (ι → ℝ)) (s : Unit ⊕ ι ≃ Fin n) (p : ℝ × E) : Vec n :=
  fun j => Sum.elim (fun _ => p.1) (e p.2) (s.symm j)

@[simp] theorem pack_left (e : E ≃ₗ[ℝ] (ι → ℝ)) (s : Unit ⊕ ι ≃ Fin n) (p : ℝ × E) (u : Unit) :
    pack e s p (s (.inl u)) = p.1 := by simp [pack]

@[simp] theorem pack_right (e : E ≃ₗ[ℝ] (ι → ℝ)) (s : Unit ⊕ ι ≃ Fin n) (p : ℝ × E) (i : ι) :
    pack e s p (s (.inr i)) = e p.2 i := by simp [pack]

/-- The interval with center m and half-width w. -/
def interval (w m : ℝ) : Set ℝ := Icc (m - w) (m + w)

/-- Pointwise chord description in coordinates, with no data required off B. -/
def Chords (K : Set (Vec n)) (B : Set E) (w m : E → ℝ)
    (e : E ≃ₗ[ℝ] (ι → ℝ)) (s : Unit ⊕ ι ≃ Fin n) : Prop :=
  ∀ t x, pack e s (t, x) ∈ K ↔ x ∈ B ∧ t ∈ interval (w x) (m x)

variable [MeasurableSpace E] [Fintype ι] {ν : Measure E} [SigmaFinite ν]

theorem pack_preserving {e : E ≃ₗ[ℝ] (ι → ℝ)} (he : MeasurePreserving e ν volume)
    (s : Unit ⊕ ι ≃ Fin n) : MeasurePreserving (pack e s) (volume.prod ν) volume := by
  have hm : Measurable (pack e s) := by
    apply Measurable.of_eval
    intro j
    obtain ⟨u | i, rfl⟩ := s.surjective j
    · simp only [pack_left]; exact measurable_fst
    · simp only [pack_right]; exact (measurable_pi_apply i).comp (he.measurable.comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : Fin n => (volume : Measure ℝ)) ?_).symm⟩
  intro A hA
  let R := Set.univ.pi fun i => A (s (.inr i))
  have hpre : pack e s ⁻¹' (Set.univ.pi A) = A (s (.inl ())) ×ˢ (e ⁻¹' R) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, R]
    constructor
    · intro h
      exact ⟨by simpa using h (s (.inl ())), fun i => by simpa using h (s (.inr i))⟩
    · rintro ⟨h, h'⟩ j
      obtain ⟨u | i, rfl⟩ := s.surjective j
      · simpa using h
      · simpa using h' i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA), hpre, Measure.prod_prod,
    he.measure_preimage (MeasurableSet.univ_pi (fun i => hA (s (.inr i)))).nullMeasurableSet,
    ← Equiv.prod_comp s (fun j => volume (A j)), Fintype.prod_sum_type]
  simp [volume_pi_pi]

theorem flatten_preserving {k : ℕ} (d : Fin k → ℕ) :
    MeasurePreserving (flatten d) volume volume := by
  have hm : Measurable (flatten d) := (flatten d).continuous_of_finiteDimensional.measurable
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : Index d => (volume : Measure ℝ)) ?_).symm⟩
  intro A hA
  have pre : flatten d ⁻¹' (Set.univ.pi A) =
      Set.univ.pi fun i => Set.univ.pi fun j => A ⟨i,j⟩ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i j => h ⟨i,j⟩, fun h a => h a.1 a.2⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA), pre, volume_pi_pi, Fintype.prod_sigma]
  simp_rw [volume_pi_pi]

end Packing

section Fubini
variable {n : ℕ} {E ι : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [Fintype ι] {ν : Measure E} [SigmaFinite ν]
    {K : Set (Vec n)} {B : Set E} {w m : E → ℝ} {e : E ≃ₗ[ℝ] (ι → ℝ)}
    {s : Unit ⊕ ι ≃ Fin n}

theorem integral_chords (hk : IsCompact K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B w m e s)
    {f : Vec n → ℝ} (hf : Continuous f) {g : E → ℝ}
    (hs : ∀ x ∈ B, ∫ t in interval (w x) (m x), f (pack e s (t,x)) = 2 * g x) :
    ∫ z in K, f z = 2 * ∫ x in B, g x ∂ν := by
  have hp := pack_preserving he s
  have hi : Integrable (K.indicator f) volume := (integrable_indicator_iff hk.measurableSet).mpr
    (hf.continuousOn.integrableOn_compact hk)
  have hmap : (∫ p, K.indicator f (pack e s p) ∂volume.prod ν) = ∫ z in K, f z := by
    rw [← integral_map hp.measurable.aemeasurable (f := K.indicator f)
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable), hp.map_eq,
      integral_indicator hk.measurableSet]
  rw [← hmap, integral_prod_symm (fun p => K.indicator f (pack e s p))
    (hp.integrable_comp_of_integrable hi),
    ← integral_indicator hb, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ t, K.indicator f (pack e s (t,x))) = 2 * B.indicator g x
  unfold Chords at hc
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, ← hs x hx, ← integral_indicator
      (show MeasurableSet (interval (w x) (m x)) from measurableSet_Icc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ interval (w x) (m x)
    · simp [ht, (hc t x).mpr ⟨hx, ht⟩]
    · have hnot : pack e s (t, x) ∉ K := fun h => ht ((hc t x).mp h).2
      simp [ht, hnot]
  · simp [Set.indicator, hc, hx]

omit [AddCommGroup E] [Module ℝ E] in
theorem integral_cond_real (ν : Measure E) (B : Set E) (g : E → ℝ) :
    ∫ x, g x ∂ProbabilityTheory.cond ν B = (ν.real B)⁻¹ * ∫ x in B, g x ∂ν := by
  simp [ProbabilityTheory.cond, integral_smul_measure, Measure.real_def]

theorem interval_volume {w m : ℝ} (hw : 0 ≤ w) :
    volume.real (interval w m) = 2 * w := by
  rw [interval, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem volume_chords (hk : IsCompact K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B w m e s)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hv : 0 < ν.real B)
    (hp : ∫ x, w x ∂ProbabilityTheory.cond ν B = 1) :
    volume.real K = 2 * ν.real B := by
  rw [integral_cond_real, ← div_eq_inv_mul, div_eq_iff hv.ne', one_mul] at hp
  have h := integral_chords hk hb he hc (continuous_const (y := (1 : ℝ))) (g := w)
    (fun x hx => by simp [interval_volume (m := m x) (hn x hx)])
  simpa [hp] using h

theorem uniform_chords (hk : IsCompact K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B w m e s)
    (hvol : volume.real K = 2 * ν.real B)
    {f : Vec n → ℝ} (hf : Continuous f) {g : E → ℝ}
    (hs : ∀ x ∈ B, ∫ t in interval (w x) (m x), f (pack e s (t,x)) = 2 * g x) :
    (∫ z, f z * uniform K z) = ∫ x, g x ∂ProbabilityTheory.cond ν B := by
  unfold Fibers.uniform
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator hk.measurableSet, integral_mul_const, hvol,
    integral_chords hk hb he hc hf hs, integral_cond_real, mul_inv]
  ring

end Fubini

section ChordMoments
variable {n : ℕ} {K : Set (Vec n)}

theorem uniform_entropy (hk : MeasurableSet K) (hv : 0 < volume.real K) :
    entropy volume (uniform K) = Real.log (volume.real K) := by
  let c := (volume.real K)⁻¹
  have he : (fun z => uniform K z * Real.log (uniform K z)) =
      K.indicator (fun _ => c * Real.log c) := by
    funext z
    by_cases hz : z ∈ K <;> simp [uniform, hz, c]
  unfold entropy
  rw [he, integral_indicator hk, setIntegral_const, smul_eq_mul, ← mul_assoc,
    show volume.real K * c = 1 from mul_inv_cancel₀ hv.ne', one_mul]
  simp [c]

theorem uniform_mean_zero (hs : Fibers.Symmetric K) : Affine.mean (uniform K) = 0 := by
  ext i
  apply integral_odd
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ K
    · simp [uniform, hz, (hs z).mp hz]
    · simp [uniform, hz, mt (hs z).mpr hz]

theorem interval_first {a b : ℝ} (ha : 0 ≤ a) :
    ∫ t in interval a b, t = 2 * a * b := by
  rw [interval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : b - a ≤ b + a), integral_id]
  ring

theorem interval_second {a b : ℝ} (ha : 0 ≤ a) :
    ∫ t in interval a b, t * t = 2 * (a * b ^ 2 + a ^ 3 / 3) := by
  simp_rw [← sq]
  rw [interval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : b - a ≤ b + a), integral_pow]
  norm_num
  ring

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [Fintype ι] {ν : Measure E} [SigmaFinite ν]
    {B : Set E} {w m : E → ℝ} {e : E ≃ₗ[ℝ] (ι → ℝ)}
    {s : Unit ⊕ ι ≃ Fin n}

/-- All entries of the actual density covariance in chord coordinates. -/
theorem uniform_cov (hk : IsCompact K) (hsym : Fibers.Symmetric K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B w m e s)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hvol : volume.real K = 2 * ν.real B)
    (hw : MemLp w 3 (ProbabilityTheory.cond ν B)) (hm : MemLp m 3 (ProbabilityTheory.cond ν B)) :
    (Affine.cov (uniform K)).submatrix s s = chordCov (ProbabilityTheory.cond ν B) w m e := by
  ext i j
  simp only [Matrix.submatrix_apply, Affine.cov, Matrix.of_apply, uniform_mean_zero hsym, sub_zero]
  have htest (i j : Unit ⊕ ι) (g : E → ℝ) :=
    uniform_chords hk hb he hc hvol (f := fun z => z (s i) * z (s j))
      (by fun_prop) (g := g)
  rcases i with u | i <;> rcases j with v | j
  · change _ = loss _ _ _ + cube _ _ / 3
    unfold loss cube
    rw [← integral_div, ← integral_add (integrable_loss hw hm) ((integrable_cube hw).div_const 3)]
    apply htest
    intro x hx
    simp only [pack_left, interval_second (hn x hx)]
  · change _ = pairing _ _ m (coord e j)
    apply htest
    intro x hx
    simp only [pack_left, pack_right, integral_mul_const, interval_first (hn x hx)]
    change 2 * w x * m x * e x j = 2 * (w x * m x * e x j)
    ring
  · change _ = pairing _ _ (coord e i) m
    apply htest
    intro x hx
    simp only [pack_left, pack_right]
    rw [integral_const_mul (e x i) (fun t : ℝ => t), interval_first (hn x hx)]
    change e x i * (2 * w x * m x) = 2 * (w x * e x i * m x)
    ring
  · change _ = pairing _ _ (coord e i) (coord e j)
    apply htest
    intro x hx
    simp only [pack_right, setIntegral_const, smul_eq_mul, interval_volume (hn x hx)]
    change 2 * w x * (e x i * e x j) = 2 * (w x * e x i * e x j)
    ring

/-- The project gap of the uniform body is exactly the chord-law gap. -/
theorem G_uniform_chords [DecidableEq ι] (hk : IsCompact K) (hsym : Fibers.Symmetric K)
    (hb : MeasurableSet B) (he : MeasurePreserving e ν volume) (hc : Chords K B w m e s)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hv : 0 < ν.real B)
    (hw : MemLp w 3 (ProbabilityTheory.cond ν B)) (hm : MemLp m 3 (ProbabilityTheory.cond ν B))
    (hp : ∫ x, w x ∂ProbabilityTheory.cond ν B = 1) :
    G (uniform K) = chordGap (ProbabilityTheory.cond ν B) w m e (ν.real B) := by
  have hvol := volume_chords hk hb he hc hn hv hp
  have hc' := uniform_cov hk hsym hb he hc hn hvol hw hm
  have hpos : 0 < volume.real K := by rw [hvol]; positivity
  unfold G chordGap gap
  rw [uniform_entropy hk.measurableSet hpos, hvol, Fintype.card_congr s,
    ← hc', Matrix.det_submatrix_equiv_self]

end ChordMoments

section CommonScale
variable {n : ℕ} {K : Set (Vec n)} {E ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [Fintype ι] {ν : Measure E} [SigmaFinite ν] {B : Set E} {w m : E → ℝ}
    {e : E ≃ₗ[ℝ] (ι → ℝ)} {s : Unit ⊕ ι ≃ Fin n} {p : ℝ}

theorem scaled_moment (hk : IsCompact K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B (p • w) (p • m) e s)
    (hvol : volume.real K = 2 * (p * ν.real B)) (hp : 0 < p)
    {f : Vec n → ℝ} (hf : Continuous f) {g : E → ℝ} {a : ℝ}
    (hs : ∀ x ∈ B, (∫ t in interval (p * w x) (p * m x), f (pack e s (t,x))) =
      2 * (p * a * g x)) :
    (∫ z, f z * uniform K z) = a * ∫ x, g x ∂ProbabilityTheory.cond ν B := by
  unfold Fibers.uniform
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator hk.measurableSet, integral_mul_const, hvol,
    integral_chords hk hb he hc hf (g := fun x => p * a * g x) hs, integral_cond_real,
    integral_const_mul, mul_inv, mul_inv]
  field_simp

variable [DecidableEq ι]

/-- A vertical dilation contributes exactly two powers of the common scale to
the determinant of the full covariance. -/
theorem scaled_det (hk : IsCompact K) (hsym : Fibers.Symmetric K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B (p • w) (p • m) e s)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hvol : volume.real K = 2 * (p * ν.real B)) (hp : 0 < p)
    (hw : MemLp w 3 (ProbabilityTheory.cond ν B)) (hm : MemLp m 3 (ProbabilityTheory.cond ν B)) :
    (Affine.cov (uniform K)).det = p ^ 2 * (chordCov (ProbabilityTheory.cond ν B) w m e).det := by
  let d : Unit ⊕ ι → ℝ := Sum.elim (fun _ => p) (fun _ => 1)
  have hd : (Matrix.diagonal d).det = p := by
    simp [Matrix.det_diagonal, Fintype.prod_sum_type, d]
  let D := Matrix.diagonal d
  have hc' : (Affine.cov (uniform K)).submatrix s s =
      D * chordCov (ProbabilityTheory.cond ν B) w m e * D := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Affine.cov,
      Matrix.of_apply, uniform_mean_zero hsym, sub_zero]
    rw [mul_right_comm (d i)]
    have htest (i j : Unit ⊕ ι) (a : ℝ) (g : E → ℝ) :=
      scaled_moment hk hb he hc hvol hp (f := fun z => z (s i) * z (s j))
        (by fun_prop) (g := g) (a := a)
    rcases i with u | i <;> rcases j with v | j
    · change _ = p * p * (loss _ _ _ + cube _ _ / 3)
      unfold loss cube
      rw [← integral_div, ← integral_add (integrable_loss hw hm) ((integrable_cube hw).div_const 3)]
      apply htest
      intro x hx
      simp only [pack_left, interval_second (mul_nonneg hp.le (hn x hx))]
      ring
    · change _ = p * 1 * pairing _ _ m (coord e j)
      apply htest
      intro x hx
      simp only [pack_left, pack_right, integral_mul_const,
        interval_first (mul_nonneg hp.le (hn x hx)), coord, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
      ring
    · change _ = 1 * p * pairing _ _ (coord e i) m
      apply htest
      intro x hx
      simp only [pack_left, pack_right]
      rw [integral_const_mul (e x i) (fun t : ℝ => t),
        interval_first (mul_nonneg hp.le (hn x hx))]
      change e x i * (2 * (p * w x) * (p * m x)) = 2 * (p * (1 * p) * (w x * e x i * m x))
      ring
    · change _ = 1 * 1 * pairing _ _ (coord e i) (coord e j)
      apply htest
      intro x hx
      simp only [pack_right, setIntegral_const, smul_eq_mul,
        interval_volume (mul_nonneg hp.le (hn x hx))]
      change 2 * (p * w x) * (e x i * e x j) = 2 * (p * (1 * 1) * (w x * e x i * e x j))
      ring
  rw [← Matrix.det_submatrix_equiv_self s, hc', Matrix.det_mul, Matrix.det_mul, hd]
  ring

theorem G_uniform_scaled [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure]
    (hk : IsCompact K) (hsym : Fibers.Symmetric K) (hb : MeasurableSet B)
    (he : MeasurePreserving e ν volume) (hc : Chords K B (p • w) (p • m) e s)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hv : 0 < ν.real B) (hp : 0 < p)
    (hw : MemLp w 3 (ProbabilityTheory.cond ν B)) (hm : MemLp m 3 (ProbabilityTheory.cond ν B))
    (hx : MemLp id 3 (ProbabilityTheory.cond ν B))
    (h1 : ∫ x, w x ∂ProbabilityTheory.cond ν B = 1) :
    G (uniform K) = chordGap (ProbabilityTheory.cond ν B) w m e (ν.real B) := by
  have hne := ENNReal.toReal_pos_iff.mp hv
  have hprob := cond_isProbabilityMeasure_of_finite hne.1.ne' hne.2.ne
  have hvol : volume.real K = 2 * (p * ν.real B) := by
    rw [integral_cond_real, ← div_eq_inv_mul, div_eq_iff hv.ne', one_mul] at h1
    have h := integral_chords hk hb he hc (continuous_const (y := (1 : ℝ)))
      (g := fun x => p * w x) (fun x hx => by
        simp [smul_eq_mul, interval_volume (m := p * m x) (mul_nonneg hp.le (hn x hx))])
    simpa [integral_const_mul, h1] using h
  have hpos : 0 < volume.real K := by rw [hvol]; positivity
  have hn' : ∀ᵐ x ∂ProbabilityTheory.cond ν B, 0 ≤ w x := ae_cond_of_forall_mem hb hn
  have hd : 0 < (chordCov (ProbabilityTheory.cond ν B) w m e).det := by
    rw [det_chordCov hw hm hn' (memLp_linear hx)]
    exact mul_pos (div_pos (lt_of_lt_of_le zero_lt_one (one_le_factor hw hn' h1 m))
      (by norm_num)) (gram_posDef cond_absolutelyContinuous hw hx hn' h1 e).det_pos
  unfold G chordGap gap
  rw [uniform_entropy hk.measurableSet hpos, hvol, Fintype.card_congr s,
    scaled_det hk hsym hb he hc hn hvol hp hw hm,
    Real.log_mul (pow_ne_zero 2 hp.ne') hd.ne', Real.log_pow,
    show 2 * (p * ν.real B) = p * (2 * ν.real B) by ring,
    Real.log_mul hp.ne' (by positivity)]
  push_cast
  ring

end CommonScale

end Fibers.Sums
