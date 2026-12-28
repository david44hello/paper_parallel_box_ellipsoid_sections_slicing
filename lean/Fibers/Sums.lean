-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
@[expose] public section

/-! # Independent chord coordinates and weighted least squares
Finite product identities of Section 7.

* `cube_sum_centered` and `cube_total` give the independent increment formula.
* `loss_total` follows by polarizing `cube_total` with the two signs of the residual.
* `leastSquares_total` separates the infimum over the entire dual of the product.
  Thus `factor_total` gives the identity for F, also for uniform laws in `factor_cond_pi`.
* `factor_eq_one_iff` uses a separate attainment proof in the weighted L² space.
* `covariance_blocks` identifies the bilinear form of the projection matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Fibers.Sums

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Third raw moment, with the ordinary real Bochner integral. -/
def cube (μ : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ x, X x ^ 3 ∂μ

theorem integrable_cube (hX : MemLp X 3 μ) : Integrable (fun x => X x ^ 3) μ := by
  apply (integrable_norm_iff (f := fun x => X x ^ 3) (hX.aestronglyMeasurable.pow 3)).mp
  simp only [norm_pow]
  exact MemLp.integrable_norm_pow (p := 3) (by simpa using hX) (by decide)

variable [IsProbabilityMeasure μ]

private theorem square_integrable (hX : MemLp X 3 μ) :
    Integrable (fun x => X x ^ 2) μ :=
  (hX.mono_exponent (show (2 : ENNReal) ≤ 3 by norm_num)).integrable_sq

/-- Both mixed monomials in the cubic expansion factor by independence. -/
theorem cube_add_centered (a : ℝ) (hX : MemLp X 3 μ) (hY : MemLp Y 3 μ)
    (mX : ∫ x, X x ∂μ = 0) (mY : ∫ x, Y x ∂μ = 0) (hi : IndepFun X Y μ) :
    cube μ (fun x => a + (X x + Y x)) =
      cube μ (fun x => a + X x) + cube μ (fun x => a + Y x) - a ^ 3 := by
  let u := fun x => (a + X x) ^ 2 - a ^ 2
  let v := fun x => Y x ^ 2
  have hx : MemLp (fun x => a + X x) 3 μ := (memLp_const a).add hX
  have hy : MemLp (fun x => a + Y x) 3 μ := (memLp_const a).add hY
  have hu : Integrable u μ := (square_integrable hx).sub (integrable_const _)
  have hv : Integrable v μ := square_integrable hY
  have iu : IndepFun u Y μ :=
    hi.comp (φ := fun t : ℝ => (a + t) ^ 2 - a ^ 2) (by fun_prop) measurable_id
  have iv : IndepFun v X μ :=
    hi.symm.comp (φ := fun t : ℝ => t ^ 2) (by fun_prop) measurable_id
  have h₁ : Integrable (fun x => u x * Y x) μ :=
    iu.integrable_mul hu (hY.integrable (by norm_num))
  have h₂ : Integrable (fun x => v x * X x) μ :=
    iv.integrable_mul hv (hX.integrable (by norm_num))
  have e : (fun x => (a + (X x + Y x)) ^ 3) =
      fun x => ((a + X x) ^ 3 + (a + Y x) ^ 3 - a ^ 3) +
        3 * (u x * Y x + v x * X x) := by
    funext x
    dsimp [u, v]
    ring
  unfold cube
  have hxy : Integrable (fun x => (a + X x) ^ 3 + (a + Y x) ^ 3) μ :=
    (integrable_cube hx).add (integrable_cube hy)
  have huv : Integrable (fun x => u x * Y x + v x * X x) μ := h₁.add h₂
  rw [e, integral_add (hxy.sub' (integrable_const (a ^ 3))) (huv.const_mul 3),
    integral_sub hxy (integrable_const (a ^ 3)),
    integral_add (integrable_cube hx) (integrable_cube hy), integral_const_mul,
    integral_add h₁ h₂,
    iu.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable hY.aestronglyMeasurable,
    iv.integral_fun_mul_eq_mul_integral hv.aestronglyMeasurable hX.aestronglyMeasurable, mX, mY]
  simp

/-- A common shift is counted once, for any finite subfamily of independent increments. -/
theorem cube_sum_centered {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 3 μ) (hm : ∀ i, ∫ x, f i x ∂μ = 0)
    (hi : iIndepFun f μ) :
    cube μ (fun x => a + ∑ i ∈ s, f i x) =
      a ^ 3 + ∑ i ∈ s, (cube μ (fun x => a + f i x) - a ^ 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cube]
  | @insert i s his ih =>
    have hsum : MemLp (fun x => ∑ j ∈ s, f j x) 3 μ :=
      memLp_finsetSum s (fun j _ => hf j)
    have hzero : ∫ x, ∑ j ∈ s, f j x ∂μ = 0 := by
      rw [integral_finsetSum s (fun j _ => (hf j).integrable (by norm_num))]
      simp [hm]
    have hInd : IndepFun (f i) (fun x => ∑ j ∈ s, f j x) μ := by
      simpa only [← Finset.sum_apply] using
        (hi.indepFun_finsetSum_of_notMem₀ (fun j => (hf j).aemeasurable) his).symm
    simp only [Finset.sum_insert his]
    rw [cube_add_centered a (hf i) hsum (hm i) hzero hInd, ih]
    ring

end Moments

section Products
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}

/-- Sum of functions pulled back by the coordinate projections. -/
def total (h : (i : ι) → Ω i → ℝ) (x : (i : ι) → Ω i) : ℝ := ∑ i, h i (x i)

variable [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {h : (i : ι) → Ω i → ℝ}

theorem memLp_total (hh : ∀ i, MemLp (h i) 3 (μ i)) :
    MemLp (total h) 3 (Measure.pi μ) :=
  memLp_finsetSum Finset.univ (f := fun i (x : ∀ j, Ω j) => h i (x i))
    (fun i _ => (hh i).comp_measurePreserving (measurePreserving_eval μ i))

theorem integral_coord (i : ι) {f : Ω i → ℝ} (hf : AEStronglyMeasurable f (μ i)) :
    ∫ x, f (x i) ∂Measure.pi μ = ∫ t, f t ∂μ i := by
  have he := measurePreserving_eval μ i
  exact (integral_map he.measurable.aemeasurable
    (f := f) (by rw [he.map_eq]; exact hf)).symm.trans (by rw [he.map_eq])

theorem integral_total (hh : ∀ i, Integrable (h i) (μ i)) :
    ∫ x, total h x ∂Measure.pi μ = ∑ i, ∫ t, h i t ∂μ i := by
  unfold total
  rw [integral_finsetSum Finset.univ (f := fun i (x : ∀ j, Ω j) => h i (x i))
    (fun i _ => (measurePreserving_eval μ i).integrable_comp_of_integrable (hh i))]
  exact Finset.sum_congr rfl fun i _ => integral_coord i (hh i).aestronglyMeasurable

/-- Independent coordinate functions on a finite product, with arbitrary common shift. -/
theorem cube_total_centered (a : ℝ) (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hm : ∀ i, ∫ t, h i t ∂μ i = 0) :
    cube (Measure.pi μ) (fun x => a + total h x) =
      a ^ 3 + ∑ i, (cube (μ i) (fun t => a + h i t) - a ^ 3) := by
  have hi := iIndepFun_pi (μ := μ) (X := h) (fun i => (hh i).aemeasurable)
  have hp : ∀ i, MemLp (fun x => h i (x i)) 3 (Measure.pi μ) :=
    fun i => (hh i).comp_measurePreserving (measurePreserving_eval μ i)
  have hz : ∀ i, ∫ x, h i (x i) ∂Measure.pi μ = 0 :=
    fun i => (integral_coord i (hh i).aestronglyMeasurable).trans (hm i)
  unfold total
  rw [cube_sum_centered Finset.univ a _ hp hz hi]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (· - a ^ 3) ?_
  have hh' : MemLp (fun t => a + h i t) 3 (μ i) := (memLp_const a).add (hh i)
  exact integral_coord i (integrable_cube hh').aestronglyMeasurable

end Products

section Enlargement
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {f : E → ℝ}

/-- Local half-width after adding the other coordinates' mean widths. -/
def enlarge (ν : Measure E) (f : E → ℝ) (x : E) : ℝ := 1 + f x - ∫ t, f t ∂ν

theorem memLp_enlarge (hf : MemLp f 3 ν) : MemLp (enlarge ν f) 3 ν :=
  ((memLp_const (1 : ℝ)).add hf).sub (memLp_const _)

theorem integral_enlarge (hf : Integrable f ν) : ∫ t, enlarge ν f t ∂ν = 1 := by
  unfold enlarge
  have hs : Integrable (fun x => 1 + f x) ν := (integrable_const _).add hf
  rw [integral_sub hs (integrable_const _), integral_add (integrable_const _) hf]
  simp

end Enlargement

section Normalized
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {h r : (i : ι) → Ω i → ℝ}

/-- Section 7. The summands can live on different probability spaces. -/
theorem cube_total (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) :
    cube (Measure.pi μ) (total h) = 1 + ∑ i, (cube (μ i) (enlarge (μ i) (h i)) - 1) := by
  let p i := ∫ t, h i t ∂μ i
  let f := fun i t => h i t - p i
  have hf : ∀ i, MemLp (f i) 3 (μ i) := fun i => (hh i).sub (memLp_const _)
  have hm : ∀ i, ∫ t, f i t ∂μ i = 0 := by
    intro i
    unfold f
    rw [integral_sub ((hh i).integrable (by norm_num)) (integrable_const (p i))]
    simp [p]
  have e : (fun x => 1 + total f x) = total h := by
    funext x
    simp only [total, f, p, Finset.sum_sub_distrib, hp]
    ring
  have ez (i : ι) : (fun t => 1 + f i t) = enlarge (μ i) (h i) := by
    funext t
    simp only [f, p, enlarge]
    ring
  simpa only [e, ez, one_pow] using cube_total_centered 1 hf hm

end Normalized

section Polarization
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {w r : E → ℝ}

/-- Weighted loss before optimizing. -/
def loss (ν : Measure E) (w r : E → ℝ) : ℝ := ∫ x, w x * r x ^ 2 ∂ν

omit [MeasurableSpace E] in
private theorem polarize (w r : E → ℝ) : (fun x => w x * r x ^ 2) = fun x =>
    (((w + r) x ^ 3 + (w - r) x ^ 3) - 2 * w x ^ 3) / 6 := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem integrable_loss (hw : MemLp w 3 ν) (hr : MemLp r 3 ν) :
    Integrable (fun x => w x * r x ^ 2) ν := by
  rw [polarize]
  exact (((integrable_cube (hw.add hr)).add (integrable_cube (hw.sub hr))).sub
    ((integrable_cube hw).const_mul 2)).div_const 6

/-- Polarization avoids any independence assumption between the two functions
on the same coordinate. -/
theorem loss_eq_cubes (hw : MemLp w 3 ν) (hr : MemLp r 3 ν) :
    loss ν w r = (cube ν (w + r) + cube ν (w - r) - 2 * cube ν w) / 6 := by
  have hs : Integrable (fun x => (w + r) x ^ 3 + (w - r) x ^ 3) ν :=
    (integrable_cube (hw.add hr)).add (integrable_cube (hw.sub hr))
  unfold loss cube
  rw [polarize, integral_div, integral_sub hs ((integrable_cube hw).const_mul 2),
    integral_add (integrable_cube (hw.add hr)) (integrable_cube (hw.sub hr)),
    integral_const_mul]

theorem loss_nonneg (hw : ∀ᵐ x ∂ν, 0 ≤ w x) (r : E → ℝ) : 0 ≤ loss ν w r :=
  integral_nonneg_of_ae (hw.mono fun x hx => mul_nonneg hx (sq_nonneg (r x)))

end Polarization

section ProductLoss
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {h r : (i : ι) → Ω i → ℝ}

theorem total_add (h r : (i : ι) → Ω i → ℝ) : total (h + r) = total h + total r := by
  ext x
  simp [total, Finset.sum_add_distrib]

theorem total_sub (h r : (i : ι) → Ω i → ℝ) : total (h - r) = total h - total r := by
  ext x
  simp [total, Finset.sum_sub_distrib]

variable [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)]

/-- Section 7. Polarize the third moment at the width using
the two perturbations by the residual. Only the residual means need to vanish. -/
theorem loss_total (hh : ∀ i, MemLp (h i) 3 (μ i)) (hr : ∀ i, MemLp (r i) 3 (μ i))
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) (hz : ∀ i, ∫ t, r i t ∂μ i = 0) :
    loss (Measure.pi μ) (total h) (total r) =
      ∑ i, loss (μ i) (enlarge (μ i) (h i)) (r i) := by
  have hplus : ∀ i, MemLp ((h + r) i) 3 (μ i) := fun i => (hh i).add (hr i)
  have hminus : ∀ i, MemLp ((h - r) i) 3 (μ i) := fun i => (hh i).sub (hr i)
  have mplus (i : ι) : ∫ t, (h + r) i t ∂μ i = ∫ t, h i t ∂μ i := by
    rw [Pi.add_apply, integral_add' ((hh i).integrable (by norm_num))
      ((hr i).integrable (by norm_num)), hz, add_zero]
  have mminus (i : ι) : ∫ t, (h - r) i t ∂μ i = ∫ t, h i t ∂μ i := by
    rw [Pi.sub_apply, integral_sub' ((hh i).integrable (by norm_num))
      ((hr i).integrable (by norm_num)), hz, sub_zero]
  have eplus (i : ι) : enlarge (μ i) ((h + r) i) = enlarge (μ i) (h i) + r i := by
    funext x
    unfold enlarge
    rw [mplus]
    simp only [Pi.add_apply]
    ring
  have eminus (i : ι) : enlarge (μ i) ((h - r) i) = enlarge (μ i) (h i) - r i := by
    funext x
    unfold enlarge
    rw [mminus]
    simp only [Pi.sub_apply]
    ring
  rw [loss_eq_cubes (memLp_total hh) (memLp_total hr), ← total_add, ← total_sub,
    cube_total hplus (by simpa only [mplus] using hp),
    cube_total hminus (by simpa only [mminus] using hp), cube_total hh hp]
  simp_rw [eplus, eminus, fun i => loss_eq_cubes (memLp_enlarge (hh i)) (hr i)]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem enlarge_nonneg (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) (i : ι) :
    ∀ᵐ t ∂μ i, 0 ≤ enlarge (μ i) (h i) t := by
  have hi : (∫ t, h i t ∂μ i) ≤ 1 := by
    rw [← hp]
    exact Finset.single_le_sum (f := fun j => ∫ t, h j t ∂μ j)
      (fun j _ => integral_nonneg_of_ae (hn j)) (Finset.mem_univ i)
  filter_upwards [hn i] with t ht
  unfold enlarge
  linarith

end ProductLoss

/-- Infima separate over a finite family of independent choices. No minimizer
is required. Updating just the new coordinate gives the difficult inequality. -/
theorem iInf_sum_pi {ι : Type*} {A : ι → Type*} [∀ i, Nonempty (A i)]
    (s : Finset ι) (c : (i : ι) → A i → ℝ) (hc : ∀ i x, 0 ≤ c i x) :
    (⨅ x : (i : ι) → A i, ∑ i ∈ s, c i (x i)) = ∑ i ∈ s, ⨅ t, c i t := by
  classical
  have hb (t : Finset ι) :
      BddBelow (Set.range (fun x : (i : ι) → A i => ∑ i ∈ t, c i (x i))) :=
    ⟨0, Set.forall_mem_range.mpr fun x => Finset.sum_nonneg fun i _ => hc i (x i)⟩
  have hb' (i : ι) : BddBelow (Set.range (c i)) :=
    ⟨0, Set.forall_mem_range.mpr (hc i)⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    refine le_antisymm ?_ (le_ciInf fun x => Finset.sum_le_sum fun j _ => ciInf_le (hb' j) (x j))
    rw [Finset.sum_insert his, ← ih]
    apply le_ciInf_add_ciInf
    intro t x
    refine ciInf_le_of_le (hb (insert i s)) (Function.update x i t) ?_
    rw [Finset.sum_insert his, Function.update_self]
    exact le_of_eq (congrArg (c i t + ·) (Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun h => his (h ▸ hj))]))

section LeastSquares
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {ν : Measure E} {w m : E → ℝ}

/-- Least weighted residual over all real linear functionals on the base. -/
def leastSquares (ν : Measure E) (w m : E → ℝ) : ℝ :=
  ⨅ ℓ : E →ₗ[ℝ] ℝ, loss ν w (m - ⇑ℓ)

/-- The scalar F of the chord formula. -/
def factor (ν : Measure E) (w m : E → ℝ) : ℝ :=
  cube ν w + 3 * leastSquares ν w m

theorem leastSquares_nonneg (hw : ∀ᵐ x ∂ν, 0 ≤ w x) (m : E → ℝ) :
    0 ≤ leastSquares ν w m :=
  le_ciInf fun _ => loss_nonneg hw _

omit [Module ℝ E] in
theorem integral_odd [MeasurableNeg E] [ν.IsNegInvariant]
    (hodd : ∀ᵐ x ∂ν, m (-x) = -m x) : ∫ x, m x ∂ν = 0 := by
  have he : (∫ x, m x ∂ν) = -(∫ x, m x ∂ν) := by
    calc
      _ = ∫ x, m (-x) ∂ν := (integral_neg_eq_self _ ν).symm
      _ = ∫ x, -m x ∂ν := integral_congr_ae hodd
      _ = _ := integral_neg _
  linarith

theorem integral_residual [MeasurableNeg E] [ν.IsNegInvariant]
    (hodd : ∀ᵐ x ∂ν, m (-x) = -m x) (ℓ : E →ₗ[ℝ] ℝ) :
    ∫ x, (m - ⇑ℓ) x ∂ν = 0 := by
  apply integral_odd
  filter_upwards [hodd] with x hx
  simp only [Pi.sub_apply, map_neg, hx]
  ring

theorem integral_weighted_linear [MeasurableNeg E] [ν.IsNegInvariant]
    (heven : ∀ᵐ x ∂ν, w (-x) = w x) (ℓ : E →ₗ[ℝ] ℝ) :
    ∫ x, w x * ℓ x ∂ν = 0 := by
  apply integral_odd
  filter_upwards [heven] with x hx
  simp [hx]

end LeastSquares

section ProductLeastSquares
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableNeg (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsNegInvariant] {h m : (i : ι) → E i → ℝ}

/-- The direct-sum equivalence splits the global optimization exactly. -/
theorem leastSquares_total (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hm : ∀ i, MemLp (m i) 3 (μ i))
    (hlin : ∀ i (ℓ : E i →ₗ[ℝ] ℝ), MemLp (⇑ℓ) 3 (μ i))
    (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t) (ho : ∀ i, ∀ᵐ t ∂μ i, m i (-t) = -m i t)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) :
    leastSquares (Measure.pi μ) (total h) (total m) =
      ∑ i, leastSquares (μ i) (enlarge (μ i) (h i)) (m i) := by
  classical
  let e := LinearMap.lsum ℝ E ℝ (M := ℝ)
  let c (i : ι) (ℓ : E i →ₗ[ℝ] ℝ) := loss (μ i) (enlarge (μ i) (h i)) (m i - ⇑ℓ)
  have hc (i : ι) (ℓ : E i →ₗ[ℝ] ℝ) : 0 ≤ c i ℓ := loss_nonneg (enlarge_nonneg hn hp i) _
  unfold leastSquares
  rw [← e.surjective.iInf_comp
    (fun ℓ : ((i : ι) → E i) →ₗ[ℝ] ℝ => loss (Measure.pi μ) (total h) (total m - ⇑ℓ)),
    ← iInf_sum_pi Finset.univ c hc]
  refine iInf_congr fun ℓ => ?_
  let r := fun i => m i - ⇑(ℓ i)
  have hr : ∀ i, MemLp (r i) 3 (μ i) := fun i => (hm i).sub (hlin i (ℓ i))
  have hz : ∀ i, ∫ t, r i t ∂μ i = 0 := fun i => integral_residual (ho i) (ℓ i)
  have he : total m - ⇑(e ℓ) = total r := by
    funext x
    simp [e, r, total, Finset.sum_sub_distrib]
  rw [he]
  exact loss_total hh hr hp hz

/-- Section 7. The normalized factor on the product. -/
theorem factor_total (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hm : ∀ i, MemLp (m i) 3 (μ i))
    (hlin : ∀ i (ℓ : E i →ₗ[ℝ] ℝ), MemLp (⇑ℓ) 3 (μ i))
    (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t) (ho : ∀ i, ∀ᵐ t ∂μ i, m i (-t) = -m i t)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) :
    factor (Measure.pi μ) (total h) (total m) =
      1 + ∑ i, (factor (μ i) (enlarge (μ i) (h i)) (m i) - 1) := by
  unfold factor
  rw [cube_total hh hp, leastSquares_total hh hm hlin hn ho hp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end ProductLeastSquares

section FiniteDimensional
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsNegInvariant] {h m : (i : ι) → E i → ℝ}

/-- For finite-dimensional bases it suffices to have a finite third moment of
the position vector itself. -/
theorem factor_total_of_finiteDimensional (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hm : ∀ i, MemLp (m i) 3 (μ i)) (hx : ∀ i, MemLp id 3 (μ i))
    (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t) (ho : ∀ i, ∀ᵐ t ∂μ i, m i (-t) = -m i t)
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) :
    factor (Measure.pi μ) (total h) (total m) =
      1 + ∑ i, (factor (μ i) (enlarge (μ i) (h i)) (m i) - 1) := by
  refine factor_total hh hm ?_ hn ho hp
  exact fun i ℓ => (hx i).continuousLinearMap_comp
    (⟨ℓ, ℓ.continuous_of_finiteDimensional⟩ : E i →L[ℝ] ℝ)

end FiniteDimensional

section LowerBound
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {w : E → ℝ}

/-- The error above the tangent line to the cube at one vanishes exactly at one
on the nonnegative half-line. -/
theorem cube_bound (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hp : ∫ x, w x ∂ν = 1) :
    1 ≤ cube ν w ∧ (cube ν w = 1 ↔ ∀ᵐ x ∂ν, w x = 1) := by
  let g := fun x => w x ^ 3 - 3 * w x + 2
  have hw' := hw.integrable (by norm_num)
  have hi : Integrable g ν :=
    ((integrable_cube hw).sub (hw'.const_mul 3)).add (integrable_const _)
  have eg : ∫ x, g x ∂ν = cube ν w - 1 := by
    unfold g cube
    rw [integral_add ((integrable_cube hw).sub' (hw'.const_mul 3)) (integrable_const (2 : ℝ)),
      integral_sub (integrable_cube hw) (hw'.const_mul 3), integral_const_mul, hp]
    norm_num
    ring
  have e (x : E) : g x = (w x - 1) ^ 2 * (w x + 2) := by unfold g; ring
  have hg : 0 ≤ᵐ[ν] g := by
    filter_upwards [hn] with x hx
    change 0 ≤ g x
    rw [e]
    positivity
  constructor
  · exact sub_nonneg.mp (eg ▸ integral_nonneg_of_ae hg)
  rw [← sub_eq_zero, ← eg, integral_eq_zero_iff_of_nonneg_ae hg hi]
  constructor
  · intro h
    filter_upwards [h, hn] with x hx hx'
    change g x = 0 at hx
    rw [e] at hx
    have hh := (mul_eq_zero.mp hx).resolve_right (show w x + 2 ≠ 0 by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · intro h
    filter_upwards [h] with x hx
    change g x = 0
    simp [e, hx]

variable [AddCommGroup E] [Module ℝ E]

theorem one_le_factor (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hp : ∫ x, w x ∂ν = 1) (m : E → ℝ) : 1 ≤ factor ν w m := by
  unfold factor
  linarith [(cube_bound hw hn hp).1, leastSquares_nonneg hn m]

end LowerBound

/-- In particular every local factor in the product formula is at least one. -/
theorem one_le_factor_enlarge {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    {h : (i : ι) → E i → ℝ} (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t) (hp : ∑ i, (∫ t, h i t ∂μ i) = 1)
    (i : ι) (m : E i → ℝ) : 1 ≤ factor (μ i) (enlarge (μ i) (h i)) m :=
  one_le_factor (memLp_enlarge (hh i)) (enlarge_nonneg hn hp i)
    (integral_enlarge ((hh i).integrable (by norm_num))) m

section Attainment
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {w m : E → ℝ}

private def weighted (w f : E → ℝ) (x : E) := Real.sqrt (w x) * f x

private theorem weighted_memLp (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    {f : E → ℝ} (hf : MemLp f 3 ν) : MemLp (weighted w f) 2 ν := by
  have hs : AEStronglyMeasurable (weighted w f) ν :=
    (hw.aemeasurable.sqrt.mul hf.aemeasurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hs).mpr
  refine (integrable_loss hw hf).congr ?_
  filter_upwards [hn] with x hx
  simp only [weighted, mul_pow, Real.sq_sqrt hx]

private theorem weighted_dist (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    {f g : E → ℝ} (hf : MemLp f 3 ν) (hg : MemLp g 3 ν) :
    loss ν w (f - g) =
      ‖(weighted_memLp hw hn hf).toLp _ - (weighted_memLp hw hn hg).toLp _‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hn, Lp.coeFn_sub ((weighted_memLp hw hn hf).toLp _)
    ((weighted_memLp hw hn hg).toLp _), (weighted_memLp hw hn hf).coeFn_toLp,
    (weighted_memLp hw hn hg).coeFn_toLp] with x hx hsub hf' hg'
  simp only [hsub, Pi.sub_apply, hf', hg', Real.inner_apply, ← sq, weighted, ← mul_sub,
    mul_pow, Real.sq_sqrt hx]

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The minimizer exists even when the weight vanishes on part of the base.
Project onto the finite-dimensional image of the weighted linear functionals in L². -/
theorem leastSquares_attained (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hm : MemLp m 3 ν) (hlin : ∀ ℓ : E →ₗ[ℝ] ℝ, MemLp (⇑ℓ) 3 ν) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, leastSquares ν w m = loss ν w (m - ⇑ℓ) := by
  let hl (ℓ : E →ₗ[ℝ] ℝ) := weighted_memLp hw hn (hlin ℓ)
  let T : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun ℓ => (hl ℓ).toLp _
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall fun x => by simp [weighted, mul_add]
      map_smul' := by
        intro a f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall fun x => by simp [weighted, mul_left_comm] }
  let u := (weighted_memLp hw hn hm).toLp _
  obtain ⟨v, ⟨ℓ, rfl⟩, hv⟩ :=
    T.range.exists_norm_eq_iInf_of_complete_subspace T.range.isComplete_of_finiteDimensional u
  have he (f : E →ₗ[ℝ] ℝ) : loss ν w (m - ⇑f) = ‖u - T f‖ ^ 2 :=
    weighted_dist hw hn hm (hlin f)
  refine ⟨ℓ, le_antisymm (ciInf_le ?_ ℓ) (le_ciInf fun f => ?_)⟩
  · exact ⟨0, Set.forall_mem_range.mpr fun _ => loss_nonneg hn _⟩
  · rw [he, he, hv]
    apply pow_le_pow_left₀ (le_ciInf fun _ => norm_nonneg _)
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨T f, f, rfl⟩ : (T.range : Set (Lp ℝ 2 ν)))

variable [IsProbabilityMeasure ν]

/-- Equality for the single-body factor, stated up to null sets. -/
theorem factor_eq_one_iff (hw : MemLp w 3 ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hp : ∫ x, w x ∂ν = 1) (hm : MemLp m 3 ν)
    (hlin : ∀ ℓ : E →ₗ[ℝ] ℝ, MemLp (⇑ℓ) 3 ν) :
    factor ν w m = 1 ↔ (∀ᵐ x ∂ν, w x = 1) ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, m =ᵐ[ν] ⇑ℓ := by
  obtain ⟨hc, he⟩ := cube_bound hw hn hp
  have hls := leastSquares_nonneg hn m
  unfold factor
  constructor
  · intro h
    have hw1 := he.mp (by linarith)
    obtain ⟨ℓ, hℓ⟩ := leastSquares_attained hw hn hm hlin
    refine ⟨hw1, ℓ, ?_⟩
    have hz : loss ν w (m - ⇑ℓ) = 0 := by linarith
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (hn.mono fun x hx => mul_nonneg hx (sq_nonneg ((m - ⇑ℓ) x)))
      (integrable_loss hw (hm.sub (hlin ℓ)))).mp hz
    filter_upwards [hw1, ha] with x hx hx'
    simpa [hx, sub_eq_zero] using hx'
  · rintro ⟨hw1, ℓ, hℓ⟩
    have hz : loss ν w (m - ⇑ℓ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hℓ] with x hx
      simp [hx]
    have hle : leastSquares ν w m ≤ loss ν w (m - ⇑ℓ) :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => loss_nonneg hn _⟩ ℓ
    linarith [he.mpr hw1]

end Attainment

/-- Equality for a summand means that its original width is constant and
its center agrees with a linear functional, up to sets of measure zero. -/
theorem factor_enlarge_eq_one_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    {h : (i : ι) → E i → ℝ} (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hn : ∀ i, ∀ᵐ t ∂μ i, 0 ≤ h i t) (hp : ∑ i, (∫ t, h i t ∂μ i) = 1)
    (i : ι) {m : E i → ℝ} (hm : MemLp m 3 (μ i)) (hx : MemLp id 3 (μ i)) :
    factor (μ i) (enlarge (μ i) (h i)) m = 1 ↔
      (∀ᵐ t ∂μ i, h i t = ∫ x, h i x ∂μ i) ∧ ∃ ℓ : E i →ₗ[ℝ] ℝ, m =ᵐ[μ i] ⇑ℓ := by
  have hl (ℓ : E i →ₗ[ℝ] ℝ) : MemLp (⇑ℓ) 3 (μ i) :=
    hx.continuousLinearMap_comp (⟨ℓ, ℓ.continuous_of_finiteDimensional⟩ : E i →L[ℝ] ℝ)
  rw [factor_eq_one_iff (memLp_enlarge (hh i)) (enlarge_nonneg hn hp i)
    (integral_enlarge ((hh i).integrable (by norm_num))) hm hl]
  have he (x : E i) : enlarge (μ i) (h i) x = 1 ↔ h i x = ∫ t, h i t ∂μ i := by
    unfold enlarge
    constructor <;> intro <;> linarith
  simp only [he]

section Covariance
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {w f g : Ω → ℝ}

/-- A matrix entry of the weighted second moment, tested on two scalar functions. -/
def pairing (ν : Measure Ω) (w f g : Ω → ℝ) : ℝ := ∫ x, w x * f x * g x ∂ν

theorem pairing_eq_losses (hw : MemLp w 3 ν) (hf : MemLp f 3 ν) (hg : MemLp g 3 ν) :
    pairing ν w f g = (loss ν w (f + g) - loss ν w (f - g)) / 4 := by
  have e : (fun x => w x * f x * g x) =
      fun x => (w x * (f + g) x ^ 2 - w x * (f - g) x ^ 2) / 4 := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  unfold pairing loss
  rw [e, integral_div, integral_sub (integrable_loss hw (hf.add hg))
    (integrable_loss hw (hf.sub hg))]

end Covariance

section ProductCovariance
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    {h f g : (i : ι) → E i → ℝ}

/-- The bilinear form has only diagonal blocks, each with the enlarged local width. -/
theorem pairing_total (hh : ∀ i, MemLp (h i) 3 (μ i)) (hf : ∀ i, MemLp (f i) 3 (μ i))
    (hg : ∀ i, MemLp (g i) 3 (μ i)) (hp : ∑ i, (∫ t, h i t ∂μ i) = 1)
    (hfm : ∀ i, ∫ t, f i t ∂μ i = 0) (hgm : ∀ i, ∫ t, g i t ∂μ i = 0) :
    pairing (Measure.pi μ) (total h) (total f) (total g) =
      ∑ i, pairing (μ i) (enlarge (μ i) (h i)) (f i) (g i) := by
  have hplus : ∀ i, MemLp ((f + g) i) 3 (μ i) := fun i => (hf i).add (hg i)
  have hminus : ∀ i, MemLp ((f - g) i) 3 (μ i) := fun i => (hf i).sub (hg i)
  have mplus (i : ι) : ∫ t, (f + g) i t ∂μ i = 0 := by
    rw [Pi.add_apply, integral_add' ((hf i).integrable (by norm_num))
      ((hg i).integrable (by norm_num)), hfm, hgm, add_zero]
  have mminus (i : ι) : ∫ t, (f - g) i t ∂μ i = 0 := by
    rw [Pi.sub_apply, integral_sub' ((hf i).integrable (by norm_num))
      ((hg i).integrable (by norm_num)), hfm, hgm, sub_zero]
  rw [pairing_eq_losses (memLp_total hh) (memLp_total hf) (memLp_total hg),
    ← total_add, ← total_sub, loss_total hh hplus hp mplus, loss_total hh hminus hp mminus]
  simp_rw [fun i => pairing_eq_losses (memLp_enlarge (hh i)) (hf i) (hg i)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rfl

variable [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, MeasurableNeg (E i)] [∀ i, (μ i).IsNegInvariant]

/-- Section 7 in bilinear form, on arbitrary linear tests.
Here the bases have symmetric laws and the tests decompose by restriction to each axis. -/
theorem covariance_blocks [DecidableEq ι] (hh : ∀ i, MemLp (h i) 3 (μ i))
    (hlin : ∀ i (ℓ : E i →ₗ[ℝ] ℝ), MemLp (⇑ℓ) 3 (μ i))
    (hp : ∑ i, (∫ t, h i t ∂μ i) = 1) (u v : ((i : ι) → E i) →ₗ[ℝ] ℝ) :
    pairing (Measure.pi μ) (total h) (⇑u) (⇑v) =
      ∑ i, pairing (μ i) (enlarge (μ i) (h i))
        (fun t => u (Pi.single i t)) (fun t => v (Pi.single i t)) := by
  let axis (a : ((i : ι) → E i) →ₗ[ℝ] ℝ) (i : ι) := a.comp (LinearMap.single ℝ E i)
  have split (a : ((i : ι) → E i) →ₗ[ℝ] ℝ) :
      ⇑a = total (fun i => ⇑(axis a i)) := by
    funext x
    simp only [total, axis, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum,
      Finset.univ_sum_single]
  have mean (a : ((i : ι) → E i) →ₗ[ℝ] ℝ) (i : ι) :
      ∫ t, axis a i t ∂μ i = 0 := by
    exact integral_odd (Filter.Eventually.of_forall fun x => map_neg (axis a i) x)
  conv_lhs => rw [split u, split v]
  exact pairing_total hh (fun i => hlin i (axis u i)) (fun i => hlin i (axis v i))
    hp (mean u) (mean v)

end ProductCovariance

section RestrictedLaws

/-- Restricting and normalizing a reflection-invariant measure on a symmetric base
preserves reflection invariance. -/
theorem cond_negInvariant {E : Type*} [MeasurableSpace E] [AddGroup E] [MeasurableNeg E]
    {ν : Measure E} [ν.IsNegInvariant] {B : Set E} (hb : MeasurableSet B)
    (hs : ∀ x, -x ∈ B ↔ x ∈ B) : (ProbabilityTheory.cond ν B).IsNegInvariant := by
  have pre : Neg.neg ⁻¹' B = B := Set.ext hs
  have map_neg : ν.map Neg.neg = ν := Measure.neg_eq_self ν
  have res := Measure.restrict_map (μ := ν) measurable_neg hb
  rw [pre, map_neg] at res
  constructor
  unfold ProbabilityTheory.cond
  rw [Measure.neg_def, Measure.map_smul _ measurable_neg.aemeasurable, ← res]

variable {ι : Type*} [Fintype ι] {E : ι → Type*}

/-- The normalized restriction to a Cartesian product is the product of the
normalized restrictions. Taking the ambient measures to be volumes gives the
uniform law of the projected sum. -/
theorem cond_pi [∀ i, MeasurableSpace (E i)]
    {ν : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (ν i)] {B : (i : ι) → Set (E i)}
    (h0 : ∀ i, ν i (B i) ≠ 0) (hfin : ∀ i, ν i (B i) ≠ ⊤) :
    ProbabilityTheory.cond (Measure.pi ν) (Set.univ.pi B) =
      Measure.pi (fun i => ProbabilityTheory.cond (ν i) (B i)) := by
  have hinv : (∏ i, ν i (B i))⁻¹ = ∏ i, (ν i (B i))⁻¹ := by
    symm
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => ENNReal.inv_mul_cancel (h0 i) (hfin i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi hs), Measure.restrict_apply (hs _),
    ← Set.pi_inter_distrib, Measure.pi_pi, hinv, Finset.prod_mul_distrib]

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {ν : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (ν i)] [∀ i, (ν i).IsNegInvariant]
    {B : (i : ι) → Set (E i)} {h m : (i : ι) → E i → ℝ}

/-- Section 7 for actual normalized restrictions. Boundedness and parity are
needed only on the bases. No regularity is required outside them. -/
theorem factor_cond_pi (hb : ∀ i, MeasurableSet (B i))
    (hs : ∀ i x, -x ∈ B i ↔ x ∈ B i) (h0 : ∀ i, ν i (B i) ≠ 0)
    (hfin : ∀ i, ν i (B i) ≠ ⊤)
    (hh : ∀ i, AEStronglyMeasurable (h i) (ProbabilityTheory.cond (ν i) (B i)))
    (hm : ∀ i, AEStronglyMeasurable (m i) (ProbabilityTheory.cond (ν i) (B i)))
    (hbd : ∀ i, ∃ C : ℝ, ∀ t ∈ B i, ‖t‖ ≤ C ∧ ‖h i t‖ ≤ C ∧ ‖m i t‖ ≤ C)
    (hn : ∀ i, ∀ t ∈ B i, 0 ≤ h i t) (ho : ∀ i, ∀ t ∈ B i, m i (-t) = -m i t)
    (hp : ∑ i, (∫ t, h i t ∂ProbabilityTheory.cond (ν i) (B i)) = 1) :
    factor (ProbabilityTheory.cond (Measure.pi ν) (Set.univ.pi B)) (total h) (total m) =
      1 + ∑ i, (factor (ProbabilityTheory.cond (ν i) (B i))
        (enlarge (ProbabilityTheory.cond (ν i) (B i)) (h i)) (m i) - 1) := by
  let hprob : ∀ i, IsProbabilityMeasure (ProbabilityTheory.cond (ν i) (B i)) :=
    fun i => cond_isProbabilityMeasure_of_finite (h0 i) (hfin i)
  let hsym : ∀ i, (ProbabilityTheory.cond (ν i) (B i)).IsNegInvariant :=
    fun i => cond_negInvariant (hb i) (hs i)
  choose C hC using hbd
  rw [cond_pi h0 hfin]
  refine factor_total_of_finiteDimensional ?_ ?_ ?_
    (fun i => ae_cond_of_forall_mem (hb i) (hn i))
    (fun i => ae_cond_of_forall_mem (hb i) (ho i)) hp
  · exact fun i => MemLp.of_bound (hh i) (C i)
      (ae_cond_of_forall_mem (hb i) fun t ht => (hC i t ht).2.1)
  · exact fun i => MemLp.of_bound (hm i) (C i)
      (ae_cond_of_forall_mem (hb i) fun t ht => (hC i t ht).2.2)
  · exact fun i => MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable (C i)
      (ae_cond_of_forall_mem (hb i) fun t ht => (hC i t ht).1)

end RestrictedLaws

/-- Continuous chord data that agree almost everywhere for a uniform law
agree everywhere on the interior of the base. -/
theorem eqOn_interior_of_cond {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ν : Measure E} [ν.IsOpenPosMeasure] {B : Set E} {f g : E → ℝ}
    (hfin : ν B ≠ ⊤) (h : f =ᵐ[ProbabilityTheory.cond ν B] g)
    (hf : ContinuousOn f (interior B)) (hg : ContinuousOn g (interior B)) :
    Set.EqOn f g (interior B) := by
  have he : f =ᵐ[ν.restrict B] g :=
    (Measure.ae_ennreal_smul_measure_iff (p := fun x => f x = g x)
      (ENNReal.inv_ne_zero.mpr hfin)).mp h
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset he)
    isOpen_interior hf hg

end Fibers.Sums
