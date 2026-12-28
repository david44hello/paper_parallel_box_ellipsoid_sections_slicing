-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Sums
public import Fibers.Profile
public import Fibers.TreeCost

@[expose] public section
/-! # Schur elimination for the chord law
Section 7 determinant and gap comparison.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278
open scoped Matrix BigOperators
namespace Fibers.Sums
section NormalEquations
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {w f g : E → ℝ}

theorem integrable_pairing (hw : MemLp w 3 μ) (hf : MemLp f 3 μ) (hg : MemLp g 3 μ) :
    Integrable (fun x => w x * f x * g x) μ := by
  have he : (fun x => w x * f x * g x) =
      fun x => (w x * (f + g) x ^ 2 - w x * (f - g) x ^ 2) / 4 := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [he]
  exact ((integrable_loss hw (hf.add hg)).sub (integrable_loss hw (hf.sub hg))).div_const 4

theorem pairing_comm (μ : Measure E) (w f g : E → ℝ) :
    pairing μ w f g = pairing μ w g f := by
  unfold pairing
  congr 1
  funext x
  ring

theorem pairing_self (μ : Measure E) (w f : E → ℝ) : pairing μ w f f = loss μ w f := by
  simp only [pairing, loss, sq, mul_assoc]

theorem pairing_sub (hw : MemLp w 3 μ) (hf : MemLp f 3 μ) (hg : MemLp g 3 μ)
    {a : E → ℝ} (ha : MemLp a 3 μ) :
    pairing μ w (f - g) a = pairing μ w f a - pairing μ w g a := by
  unfold pairing
  rw [← integral_sub (integrable_pairing hw hf ha) (integrable_pairing hw hg ha)]
  simp only [Pi.sub_apply, mul_sub, sub_mul]

theorem loss_add_smul (hw : MemLp w 3 μ) (hf : MemLp f 3 μ) (hg : MemLp g 3 μ) (t : ℝ) :
    loss μ w (f + t • g) =
      loss μ w f + (loss μ w g * (t * t) + 2 * pairing μ w f g * t) := by
  have he : (fun x => w x * (f + t • g) x ^ 2) =
      fun x => w x * f x ^ 2 +
        (w x * g x ^ 2 * (t * t) + 2 * (w x * f x * g x) * t) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ha := (integrable_loss hw hg).mul_const (t * t)
  have hb := ((integrable_pairing hw hf hg).const_mul 2).mul_const t
  unfold loss pairing
  rw [he, integral_add (integrable_loss hw hf) (ha.fun_add hb),
    integral_add ha hb, integral_mul_const, integral_mul_const, integral_const_mul]

variable [AddCommGroup E] [Module ℝ E]

/-- The normal equations follow from testing the minimum in every linear direction. -/
theorem normal_equation (hw : MemLp w 3 μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hf : MemLp f 3 μ) (hl : ∀ a : E →ₗ[ℝ] ℝ, MemLp (⇑a) 3 μ)
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : leastSquares μ w f = loss μ w (f - ⇑ℓ))
    (a : E →ₗ[ℝ] ℝ) : pairing μ w (f - ⇑ℓ) (⇑a) = 0 := by
  have h : ∀ t : ℝ, 0 ≤ loss μ w (⇑a) * (t * t) +
      (2 * pairing μ w (f - ⇑ℓ) (⇑a)) * t + 0 := by
    intro t
    have hle : leastSquares μ w f ≤ loss μ w (f - ⇑(ℓ - t • a)) :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => loss_nonneg hn _⟩ (ℓ - t • a)
    have he : f - ⇑(ℓ - t • a) = (f - ⇑ℓ) + t • ⇑a := by
      ext x
      simp [sub_eq_add_neg]
      ring
    rw [hℓ, he, loss_add_smul hw (hf.sub (hl ℓ)) (hl a)] at hle
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [sq_nonneg (pairing μ w (f - ⇑ℓ) (⇑a))]

end NormalEquations

section Schur
variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} {w m : E → ℝ}

/-- Coordinates of an arbitrary real basis, including the flattened product basis. -/
def coord (e : E ≃ₗ[ℝ] (ι → ℝ)) (i : ι) : E →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp e.toLinearMap

def gram (μ : Measure E) (w : E → ℝ) (e : E ≃ₗ[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => pairing μ w (coord e i) (coord e j)

/-- Second moment about the origin. The first coordinate runs along the chord. -/
def chordCov (μ : Measure E) (w m : E → ℝ) (e : E ≃ₗ[ℝ] (ι → ℝ)) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => loss μ w m + cube μ w / 3)
    (Matrix.of fun _ i => pairing μ w m (coord e i))
    (Matrix.of fun i _ => pairing μ w (coord e i) m) (gram μ w e)

variable [Fintype ι]

def combo (e : E ≃ₗ[ℝ] (ι → ℝ)) (a : ι → ℝ) : E →ₗ[ℝ] ℝ :=
  ∑ i, a i • coord e i

omit [MeasurableSpace E] in
theorem combo_apply (e : E ≃ₗ[ℝ] (ι → ℝ)) (a : ι → ℝ) (x : E) :
    combo e a x = ∑ i, a i * e x i := by
  simp [combo, coord]

theorem pairing_combo (hw : MemLp w 3 μ) (hm : MemLp m 3 μ)
    (hl : ∀ a : E →ₗ[ℝ] ℝ, MemLp (⇑a) 3 μ)
    (e : E ≃ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    pairing μ w (combo e b) m = ∑ i, b i * pairing μ w (coord e i) m := by
  have he : (fun x => w x * combo e b x * m x) =
      fun x => ∑ i, b i * (w x * coord e i x * m x) := by
    funext x
    rw [combo_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change w x * (b i * e x i) * m x = b i * (w x * e x i * m x)
    ring
  unfold pairing
  rw [he, integral_finsetSum _ (fun i _ => (integrable_pairing hw (hl (coord e i)) hm).const_mul
    (b i))]
  simp_rw [integral_const_mul]

variable [DecidableEq ι]

omit [MeasurableSpace E] in
theorem combo_single (e : E ≃ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ) (i : ι) :
    combo e b (e.symm (Pi.single i 1)) = b i := by
  rw [combo_apply, LinearEquiv.apply_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

omit [MeasurableSpace E] in
theorem combo_surjective (e : E ≃ₗ[ℝ] (ι → ℝ)) : Function.Surjective (combo e) := by
  intro ℓ
  let b := fun i => ℓ (e.symm (Pi.single i 1))
  refine ⟨b, ?_⟩
  ext x
  have hx : ∑ i, e x i • e.symm (Pi.single i (1 : ℝ)) = x := by
    apply e.injective
    rw [map_sum]
    conv_rhs => rw [← Finset.univ_sum_single (e x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  rw [combo_apply]
  conv_rhs => rw [← hx, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Elementary upper block row elimination. This does not require nonsingularity. -/
private theorem det_shear (A : Matrix Unit Unit ℝ) (B X : Matrix Unit ι ℝ)
    (C : Matrix ι Unit ℝ) (D : Matrix ι ι ℝ) (he : B = X * D) :
    (Matrix.fromBlocks A B C D).det = (A - X * C) default default * D.det := by
  have hdet : (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (-X) 0 (1 : Matrix ι ι ℝ)).det = 1 :=
    by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  rw [← one_mul (Matrix.fromBlocks A B C D).det, ← hdet, ← Matrix.det_mul,
    Matrix.fromBlocks_multiply, he, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.zero_mul,
    zero_add, zero_add, add_neg_cancel, ← sub_eq_add_neg, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique]

/-- The Schur complement is exactly F/3. Eliminate the fitted linear functional
using the normal equations. The formula includes zero-dimensional and singular bases. -/
theorem det_chordCov [FiniteDimensional ℝ E] (hw : MemLp w 3 μ) (hm : MemLp m 3 μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hl : ∀ a : E →ₗ[ℝ] ℝ, MemLp (⇑a) 3 μ)
    (e : E ≃ₗ[ℝ] (ι → ℝ)) :
    (chordCov μ w m e).det = factor μ w m / 3 * (gram μ w e).det := by
  obtain ⟨ℓ, hℓ⟩ := leastSquares_attained hw hn hm hl
  obtain ⟨b, rfl⟩ := combo_surjective e ℓ
  have hor := normal_equation hw hn hm hl hℓ
  let X : Matrix Unit ι ℝ := Matrix.of fun _ i => b i
  have hrow : (Matrix.of fun (_ : Unit) i => pairing μ w m (coord e i)) = X * gram μ w e := by
    ext _ i
    have hh := hor (coord e i)
    rw [pairing_sub hw hm (hl _) (hl _), pairing_combo hw (hl _) hl] at hh
    exact sub_eq_zero.mp hh
  have hfit : loss μ w m - ∑ i, b i * pairing μ w (coord e i) m = leastSquares μ w m := by
    rw [← pairing_combo hw hm hl, ← pairing_self, ← pairing_sub hw hm (hl _) hm,
      hℓ, ← pairing_self]
    have hh := hor (combo e b)
    rw [pairing_sub hw hm (hl _) (hm.sub (hl _)), pairing_comm μ w m,
      pairing_comm μ w (combo e b), hh, sub_zero]
  unfold chordCov
  rw [det_shear _ _ X _ _ hrow]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, X, factor]
  linarith

end Schur

section Positive
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {μ : Measure E} {w m : E → ℝ} [Fintype ι] [DecidableEq ι]

theorem memLp_linear (hx : MemLp id 3 μ) (a : E →ₗ[ℝ] ℝ) : MemLp (⇑a) 3 μ :=
  hx.continuousLinearMap_comp (⟨a, a.continuous_of_finiteDimensional⟩ : E →L[ℝ] ℝ)

/-- A probability density relative to Haar measure cannot be supported on a
proper hyperplane. Mean one of the nonnegative weight suffices here. -/
theorem gram_posDef [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] (hac : μ ≪ ν)
    (hw : MemLp w 3 μ) (hx : MemLp id 3 μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hp : ∫ x, w x ∂μ = 1) (e : E ≃ₗ[ℝ] (ι → ℝ)) : (gram μ w e).PosDef := by
  have hl := memLp_linear hx
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) ?_
  · rw [star_trivial]
    exact pairing_comm _ _ _ _
  intro b hb
  let a := combo e b
  have ha : a ≠ 0 := by
    intro h
    apply hb
    ext i
    rw [← combo_single e b i]
    change a _ = 0
    rw [h]; rfl
  have he : star b ⬝ᵥ (gram μ w e *ᵥ b) = loss μ w (⇑a) := by
    rw [← pairing_self, pairing_combo hw (hl a) hl e b]
    simp only [dotProduct, Matrix.mulVec, star_trivial, gram, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (b i * ·) ?_
    rw [pairing_comm, pairing_combo hw (hl _) hl e b]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, pairing_comm]
  rw [he]
  refine lt_of_le_of_ne' (loss_nonneg hn _) fun hz => ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hn.mono fun x hwx => mul_nonneg hwx (sq_nonneg (a x)))
    (integrable_loss hw (hl a))).mp hz
  have hker : μ (LinearMap.ker a : Set E) = 0 :=
    hac (Measure.addHaar_submodule ν _ (mt LinearMap.ker_eq_top.mp ha))
  have hne : ∀ᵐ x ∂μ, a x ≠ 0 := by
    rw [ae_iff]
    change μ {x | a x = 0} = 0 at hker
    simpa only [not_not] using hker
  have h0 : ∫ x, w x ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero, hne] with x h1 h2
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ h2)
  linarith

/-- Gap of the normalized chord law, for base volume B. -/
def chordGap (μ : Measure E) (w m : E → ℝ) (e : E ≃ₗ[ℝ] (ι → ℝ)) (B : ℝ) : ℝ :=
  gap (Real.log (2 * B)) (chordCov μ w m e)

/-- Section 7, equation (linesum), using the actual gap convention of the project. -/
theorem exp_neg_chordGap [IsProbabilityMeasure μ] (hw : MemLp w 3 μ) (hm : MemLp m 3 μ)
    (hx : MemLp id 3 μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hp : ∫ x, w x ∂μ = 1)
    (e : E ≃ₗ[ℝ] (ι → ℝ)) {B : ℝ} (hB : 0 < B) (hD : 0 < (gram μ w e).det) :
    Real.exp (-chordGap μ w m e B) =
      (12 ^ Fintype.card ι * (gram μ w e).det / B ^ 2) * factor μ w m := by
  have hf : 0 < factor μ w m := lt_of_lt_of_le zero_lt_one (one_le_factor hw hn hp m)
  have hc : 0 < (chordCov μ w m e).det := by
    rw [det_chordCov hw hm hn (memLp_linear hx)]
    positivity
  unfold chordGap gap
  rw [neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hc,
    Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 12),
    show (2 : ℝ) * Real.log (2 * B) = Real.log ((2 * B) ^ (2 : ℕ)) by
      rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), det_chordCov hw hm hn (memLp_linear hx),
    Fintype.card_sum, Fintype.card_unit, pow_add]
  field_simp
  ring

end Positive

section Blocks
variable {k : ℕ} {d : Fin k → ℕ}

/-- Horizontal coordinates indexed by block and within-block index. -/
abbrev Horizontal (d : Fin k → ℕ) := (i : Fin k) → Vec (d i)
abbrev Index (d : Fin k → ℕ) := Σ i, Fin (d i)

def flatten (d : Fin k → ℕ) : Horizontal d ≃ₗ[ℝ] (Index d → ℝ) :=
  (LinearEquiv.piCurry ℝ (fun i (_ : Fin (d i)) => ℝ)).symm

def standard (n : ℕ) : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.refl ℝ _

private def fiber (d : Fin k → ℕ) (i : Fin k) :
    Fin (d i) ≃ {j : Index d // j.1 = i} :=
  Equiv.ofBijective (fun a => ⟨⟨i, a⟩, rfl⟩) (by
    constructor
    · intro a b hab
      simpa using congrArg Subtype.val hab
    · rintro ⟨⟨j, a⟩, hj⟩
      change j = i at hj
      subst j
      exact ⟨a, rfl⟩)

theorem det_blocks (A : Matrix (Index d) (Index d) ℝ) (D : ∀ i, Mat (d i))
    (off : ∀ a b : Index d, a.1 ≠ b.1 → A a b = 0)
    (diag : ∀ i x y, A ⟨i,x⟩ ⟨i,y⟩ = D i x y) :
    A.det = ∏ i, (D i).det := by
  have tri : A.BlockTriangular Sigma.fst := fun _ _ h => off _ _ (ne_of_gt h)
  rw [tri.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (fiber d i)]
  congr 1
  ext a b
  exact diag i a b

variable {μ : (i : Fin k) → Measure (Vec (d i))} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsNegInvariant] {h m : (i : Fin k) → Vec (d i) → ℝ}

omit [∀ i, (μ i).IsNegInvariant] in
theorem memLp_position_pi (hx : ∀ i, MemLp id 3 (μ i)) :
    MemLp id 3 (Measure.pi μ) :=
  memLp_pi_iff.mpr fun i => (hx i).comp_measurePreserving (measurePreserving_eval μ i)

omit [∀ i, (μ i).IsNegInvariant] [∀ i, IsProbabilityMeasure (μ i)] in
theorem total_nonneg (hn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ h i x) [∀ i, SigmaFinite (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, 0 ≤ total h x := by
  have he := Measure.ae_le_pi (μ := μ) (f := fun _ _ => (0 : ℝ)) (f' := h) hn
  exact he.mono fun x hx => Finset.sum_nonneg fun i _ => hx i

/-- The determinant of the horizontal covariance factors, including empty blocks. -/
theorem det_gram_total (hh : ∀ i, MemLp (h i) 3 (μ i)) (hx : ∀ i, MemLp id 3 (μ i))
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) :
    (gram (Measure.pi μ) (total h) (flatten d)).det =
      ∏ i, (gram (μ i) (enlarge (μ i) (h i)) (standard (d i))).det := by
  have entry (a b : Index d) :
      gram (Measure.pi μ) (total h) (flatten d) a b =
        ∑ i, pairing (μ i) (enlarge (μ i) (h i))
          (fun t => (Pi.single i t : Horizontal d) a.1 a.2)
          (fun t => (Pi.single i t : Horizontal d) b.1 b.2) :=
    covariance_blocks hh (fun i => memLp_linear (hx i)) hp
      (coord (flatten d) a) (coord (flatten d) b)
  apply det_blocks
  · intro a b hab
    rw [entry]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : a.1 = i
    · have hb : b.1 ≠ i := fun e => hab (ha.trans e.symm)
      simp [pairing, Pi.single_eq_of_ne hb]
    · simp [pairing, Pi.single_eq_of_ne ha]
  · intro i x y
    rw [entry, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      rfl
    · intro j _ hj
      simp [pairing, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp

end Blocks

section Comparison
variable {k : ℕ} {d : Fin k → ℕ}
    {μ : (i : Fin k) → Measure (Vec (d i))} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsNegInvariant] {h m : (i : Fin k) → Vec (d i) → ℝ}
    {B : Fin k → ℝ}

/-- The numerical hypothesis of `Fibers.sum_gap`, derived from the chord laws.
All determinants and dimensions on the right are those of the individual bases. -/
theorem chordGap_identity (hac : ∀ i, μ i ≪ volume)
    (hh : ∀ i, MemLp (h i) 3 (μ i)) (hm : ∀ i, MemLp (m i) 3 (μ i))
    (hx : ∀ i, MemLp id 3 (μ i)) (hn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ h i x)
    (ho : ∀ i, ∀ᵐ x ∂μ i, m i (-x) = -m i x)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) (hB : ∀ i, 0 < B i) :
    Real.exp (-chordGap (Measure.pi μ) (total h) (total m) (flatten d) (∏ i, B i)) *
        (∏ i, factor (μ i) (enlarge (μ i) (h i)) (m i)) =
      (∏ i, Real.exp (-chordGap (μ i) (enlarge (μ i) (h i)) (m i) (standard (d i)) (B i))) *
        (1 + ∑ i, (factor (μ i) (enlarge (μ i) (h i)) (m i) - 1)) := by
  have hw (i) := memLp_enlarge (hh i)
  have hw1 (i) := integral_enlarge ((hh i).integrable (by norm_num))
  have hD (i) := (gram_posDef (hac i) (hw i) (hx i) (enlarge_nonneg hn hp i)
    (hw1 i) (standard (d i))).det_pos
  have hd := det_gram_total hh hx hp
  have hD' : 0 < (gram (Measure.pi μ) (total h) (flatten d)).det := by
    rw [hd]
    exact Finset.prod_pos fun i _ => hD i
  have hp' := (integral_total (fun i => (hh i).integrable (by norm_num))).trans hp
  rw [exp_neg_chordGap (memLp_total hh) (memLp_total hm) (memLp_position_pi hx)
    (total_nonneg hn) hp' (flatten d) (Finset.prod_pos fun i _ => hB i) hD',
    hd, factor_total_of_finiteDimensional hh hm hx hn ho hp]
  simp_rw [fun i => exp_neg_chordGap (hw i) (hm i) (hx i) (enlarge_nonneg hn hp i)
    (hw1 i) (standard (d i)) (hB i) (hD i)]
  simp only [Index, Fintype.card_sigma, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
  ring

theorem chordGap_comparison (hac : ∀ i, μ i ≪ volume)
    (hh : ∀ i, MemLp (h i) 3 (μ i)) (hm : ∀ i, MemLp (m i) 3 (μ i))
    (hx : ∀ i, MemLp id 3 (μ i)) (hn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ h i x)
    (ho : ∀ i, ∀ᵐ x ∂μ i, m i (-x) = -m i x)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) (hB : ∀ i, 0 < B i) :
    ∑ i, chordGap (μ i) (enlarge (μ i) (h i)) (m i) (standard (d i)) (B i) ≤
      chordGap (Measure.pi μ) (total h) (total m) (flatten d) (∏ i, B i) :=
  Fibers.sum_gap _ _ _ (fun i => one_le_factor_enlarge hh hn hp i (m i))
    (chordGap_identity hac hh hm hx hn ho hp hB)

end Comparison
end Fibers.Sums
