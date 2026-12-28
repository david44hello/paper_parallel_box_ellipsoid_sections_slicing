-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ClockAverage
public import Fibers.Det
public import Fibers.Spectral

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Matrix
open scoped Topology

namespace Fibers.RadialBase
open Clock

variable {d : ℕ} {p : Profile d} {x y : ℝ}

section Order

theorem inverse_comparison (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hy : y ∈ p.L.axis) (hxy : x ≤ y) :
    ((p.M y)⁻¹ - (p.M x)⁻¹).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((reg.matrix y hy).inv.isHermitian.sub (reg.matrix x hx).inv.isHermitian)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp (t : ℝ) (ht : t ∈ p.L.axis) : 0 < v ⬝ᵥ ((p.M t)⁻¹ *ᵥ v) := by
    simpa using (reg.matrix t ht).inv.dotProduct_mulVec_pos hv
  have h := rad.decreasing v hv hx hy hxy
  unfold Profile.radius at h
  rw [inv_le_inv₀ (sqrt_pos.mpr (hp y hy)) (sqrt_pos.mpr (hp x hx)),
    Real.sqrt_le_sqrt_iff (hp y hy).le] at h
  simpa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h

/-- Completing the square proves inversion reverses the order on positive definite forms. -/
theorem of_inverse_comparison {X Y : Mat d} (hX : X.PosDef) (hY : Y.PosDef)
    (h : (Y⁻¹ - X⁻¹).PosSemidef) : (X - Y).PosSemidef := by
  have hx := X.isUnit_iff_isUnit_det.mp hX.isUnit
  have hy := Y.isUnit_iff_isUnit_det.mp hY.isUnit
  have hsum := (hX.inv.posSemidef.conjTranspose_mul_mul_same (X - Y)).add
    (h.conjTranspose_mul_mul_same Y)
  rw [(hX.isHermitian.sub hY.isHermitian).eq, hY.isHermitian.eq,
    Matrix.sub_mul, Matrix.mul_nonsing_inv _ hx, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub (Y * X⁻¹), Matrix.mul_assoc Y X⁻¹ X, Matrix.nonsing_inv_mul _ hx,
    Matrix.mul_one, Matrix.mul_sub Y, Matrix.mul_nonsing_inv _ hy,
    Matrix.sub_mul, Matrix.one_mul, sub_add_cancel] at hsum
  exact hsum

theorem matrix_comparison (reg : p.Regular) (rad : p.Radial)
    (hx : x ∈ p.L.axis) (hy : y ∈ p.L.axis) (hxy : x ≤ y) :
    (p.M x - p.M y).PosSemidef :=
  of_inverse_comparison (reg.matrix x hx) (reg.matrix y hy)
    (inverse_comparison reg rad hx hy hxy)

private theorem tail_subset (hx : x ∈ p.L.axis) : p.L.tail x ⊆ p.L.axis := by
  rw [tail_eq_inter _ (axis_nonneg hx)]
  exact inter_subset_right

private theorem tail_mono (hx : x ∈ p.L.axis) {f g : ℝ → ℝ}
    (hf : IntegrableOn f p.L.axis) (hg : IntegrableOn g p.L.axis)
    (h : ∀ t ∈ p.L.axis, x ≤ t → f t ≤ g t) :
    (∫ t in p.L.tail x, f t) ≤ ∫ t in p.L.tail x, g t := by
  refine integral_mono_ae (hf.mono_set (tail_subset hx)) (hg.mono_set (tail_subset hx)) ?_
  rw [tail_eq_inter _ (axis_nonneg hx)]
  filter_upwards [ae_restrict_mem (measurableSet_Ici.inter (measurableSet_axis p.L))]
    with t ht using h t ht.2 ht.1

theorem le_avg_V (reg : p.Regular) (rad : p.Radial) (hx : x ∈ p.L.axis) :
    p.V x ≤ p.avg x p.V := by
  rw [Profile.avg, le_div_iff₀ (mass_pos reg hx), mul_comm, Profile.mass, ← integral_mul_const]
  exact tail_mono hx ((integrableOn_h reg).mul_const _) (integrableOn_h_mul_V reg)
    fun t ht hxt => mul_le_mul_of_nonneg_left (rad.increasing hx ht hxt) (reg.hpos t ht).le

theorem pointwise (reg : p.Regular) (rad : p.Radial) (hx : x ∈ p.L.axis) : 0 ≤ p.D x :=
  (p.D_eq_zero reg rad hx).ge

theorem averaged (reg : p.Regular) (rad : p.Radial) (hx : x ∈ p.L.axis) : 0 ≤ p.Dstar x := by
  apply (pointwise reg rad hx).trans
  unfold Profile.D Profile.Dstar
  gcongr
  exact le_avg_V reg rad hx

/-- Commute the finite quadratic form with the weighted tail integral. -/
theorem avg_quadratic (reg : p.Regular) (hx : x ∈ p.L.axis) (v : Vec d) :
    IntegrableOn (fun t => p.h t * (v ⬝ᵥ (p.M t *ᵥ v))) p.L.axis ∧
    p.avg x (fun t => v ⬝ᵥ (p.M t *ᵥ v)) = v ⬝ᵥ (p.A x *ᵥ v) := by
  let g := fun i j t => (v i * v j) * (p.h t * p.M t i j)
  have hi (i j : Fin d) : IntegrableOn (g i j) p.L.axis :=
    Integrable.const_mul (integrableOn_h_mul_entry reg i j) _
  have hr (i : Fin d) : IntegrableOn (fun t => ∑ j, g i j t) p.L.axis :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have heq : (fun t => p.h t * (v ⬝ᵥ (p.M t *ᵥ v))) =
      (fun t => ∑ i, ∑ j, g i j t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, g]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have ht := tail_subset hx
  unfold Profile.avg
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hr i).mono_set ht)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).mono_set ht), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g, integral_const_mul, Profile.A, Matrix.of_apply, Profile.avg]
  ring

theorem comparison (reg : p.Regular) (rad : p.Radial) (hx : x ∈ p.L.axis) :
    (p.M x - p.A x).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((reg.matrix x hx).isHermitian.sub (A_isHermitian reg hx))
  intro v
  obtain ⟨hi, he⟩ := avg_quadratic reg hx v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, ← he,
    Profile.avg, div_le_iff₀ (mass_pos reg hx), mul_comm, Profile.mass, ← integral_mul_const]
  refine tail_mono hx hi ((integrableOn_h reg).mul_const _) fun t ht hxt => ?_
  have h := (matrix_comparison reg rad hx ht hxt).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
  exact mul_le_mul_of_nonneg_left h (reg.hpos t ht).le

end Order

section Scalar

/-- The scalar tangent majorant, with its limiting exponential when l vanishes. -/
def tangent (a l u : ℝ) : ℝ :=
  if l = 0 then exp (-a * u) else (max (1 - l * u) 0) ^ (a / l)

theorem tangent_nonneg (a l u : ℝ) : 0 ≤ tangent a l u := by
  unfold tangent
  split
  · exact (exp_pos _).le
  · exact Real.rpow_nonneg (le_max_right _ _) _

theorem integral_power {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    (∫ u in Ici (0 : ℝ), (max (1 - l * u) 0) ^ (a / l)) = 1 / (a + l) := by
  have hq : 0 < a / l := div_pos ha hl
  have hb : 0 ≤ 1 / l := by positivity
  have hs : Icc 0 (1 / l) ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  calc
    _ = ∫ u in Icc (0 : ℝ) (1 / l), (max (1 - l * u) 0) ^ (a / l) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hs
      intro u hu
      have hu' : 1 / l < u := lt_of_not_ge fun h => hu.2 ⟨hu.1, h⟩
      have hneg : 1 - l * u ≤ 0 := sub_nonpos.mpr (by
        rw [mul_comm]; exact ((div_lt_iff₀ hl).mp hu').le)
      rw [max_eq_right hneg, Real.zero_rpow hq.ne']
    _ = ∫ u in Icc (0 : ℝ) (1 / l), (1 - l * u) ^ (a / l) := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hpos : 0 ≤ 1 - l * u := sub_nonneg.mpr (by
        rw [mul_comm]; exact (le_div_iff₀ hl).mp hu.2)
      rw [max_eq_left hpos]
    _ = ∫ u in (0 : ℝ)..1/l, (1 - l * u) ^ (a / l) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hb]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t ^ (a / l)) hl.ne' 1,
        mul_one_div_cancel hl.ne', sub_self, mul_zero, sub_zero,
        integral_rpow (Or.inl (show -1 < a / l by linarith)), Real.one_rpow,
        Real.zero_rpow (by positivity : a / l + 1 ≠ 0), smul_eq_mul]
      field_simp
      ring

theorem integral_tangent {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) :
    (∫ u in Ici (0 : ℝ), tangent a l u) = 1 / (a + l) := by
  rcases hl.eq_or_lt with rfl | h
  · simp only [tangent, ite_true, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ha), mul_zero, exp_zero, neg_div_neg_eq, add_zero]
  · simpa only [tangent, ite_eq_right h.ne'] using integral_power ha h

theorem integrableOn_tangent {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) :
    IntegrableOn (tangent a l) (Ici (0 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_tangent ha hl]
  positivity

/-- The actual tail in the coordinate u, valid for both choices of length. -/
def scaledTail (p : Profile d) (x : ℝ) : Set ℝ :=
  Ici 0 ∩ (fun u => x + p.z x * u) ⁻¹' p.L.axis

theorem measurableSet_scaledTail (p : Profile d) (x : ℝ) : MeasurableSet (scaledTail p x) :=
  measurableSet_Ici.inter ((measurableSet_axis _).preimage (by fun_prop))

theorem image_scaledTail (reg : p.Regular) (hx : x ∈ p.L.axis) :
    (fun u => x + p.z x * u) '' scaledTail p x = p.L.tail x := by
  have hz := z_pos reg hx
  rw [tail_eq_inter _ (axis_nonneg hx)]
  ext t
  constructor
  · rintro ⟨u, ⟨hu, ha⟩, rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg hz.le hu), ha⟩
  · intro ht
    have he : x + p.z x * ((t - x) / p.z x) = t := by
      rw [mul_div_cancel₀ _ hz.ne', add_sub_cancel]
    exact ⟨(t - x) / p.z x, ⟨div_nonneg (sub_nonneg.mpr ht.1) hz.le,
      show x + p.z x * ((t - x) / p.z x) ∈ p.L.axis by rw [he]; exact ht.2⟩, he⟩

theorem integral_density_ratio (reg : p.Regular) (hx : x ∈ p.L.axis) :
    (∫ u in scaledTail p x, p.h (x + p.z x * u) / p.h x) = 1 := by
  have hz := z_pos reg hx
  have hh := reg.hpos x hx
  have hd (u : ℝ) (_ : u ∈ scaledTail p x) :
      HasDerivWithinAt (fun t => x + p.z x * t) (p.z x) (scaledTail p x) u :=
    ((hasDerivAt_const_mul (x := u) (p.z x)).const_add x).hasDerivWithinAt
  have hinj : InjOn (fun u => x + p.z x * u) (scaledTail p x) :=
    fun _ _ _ _ he => mul_left_cancel₀ hz.ne' (add_left_cancel he)
  have hm : p.mass x = p.z x * ∫ u in scaledTail p x, p.h (x + p.z x * u) := by
    rw [Profile.mass, ← image_scaledTail reg hx,
      integral_image_eq_integral_abs_deriv_smul (measurableSet_scaledTail p x) hd hinj]
    simp only [abs_of_pos hz, smul_eq_mul, integral_const_mul]
  rw [integral_div, div_eq_iff hh.ne', one_mul]
  apply mul_left_cancel₀ hz.ne'
  rw [← hm, Profile.z, div_mul_cancel₀ _ hh.ne']

/-- The only density comparison used to integrate the tangent is on the actual tail. -/
def DensityBound (p : Profile d) (x : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → x + p.z x * u ∈ p.L.axis →
    p.h (x + p.z x * u) / p.h x ≤ tangent (p.a x) (p.slopeSq x / p.a x) u

theorem add_le_one (reg : p.Regular) (hx : x ∈ p.L.axis)
    {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l)
    (hbound : ∀ u : ℝ, 0 ≤ u → x + p.z x * u ∈ p.L.axis →
      p.h (x + p.z x * u) / p.h x ≤ tangent a l u) :
    a + l ≤ 1 := by
  have hi := integrableOn_tangent ha hl
  have hsub : scaledTail p x ⊆ Ici 0 := inter_subset_left
  have he := integral_density_ratio reg hx
  have hle : 1 ≤ 1 / (a + l) := calc
    1 = ∫ u in scaledTail p x, p.h (x + p.z x * u) / p.h x := he.symm
    _ ≤ ∫ u in scaledTail p x, tangent a l u := by
      refine integral_mono_ae (Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero))
        (hi.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem (measurableSet_scaledTail p x)]
        with u hu using hbound u hu.1 hu.2
    _ ≤ ∫ u in Ici (0 : ℝ), tangent a l u :=
      setIntegral_mono_set hi (ae_of_all _ (tangent_nonneg a l)) (ae_of_all _ fun _ hu => hsub hu)
    _ = 1 / (a + l) := integral_tangent ha hl
  simpa only [one_mul] using (le_div_iff₀ (add_pos_of_pos_of_nonneg ha hl)).mp hle

theorem slope_of_pos (reg : p.Regular) (hx : x ∈ p.L.axis)
    (ha : 0 < p.a x) (hs : 0 ≤ p.slopeSq x) (hb : DensityBound p x) :
    p.slopeSq x ≤ p.a x * (1 - p.a x) := by
  have h := add_le_one reg hx ha (div_nonneg hs ha.le) hb
  rw [mul_comm, ← div_le_iff₀ ha]
  linarith

end Scalar

end Fibers.RadialBase
