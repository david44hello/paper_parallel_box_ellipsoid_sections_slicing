-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeProfile
public import Fibers.Majorant
public import Fibers.BlocksLawAxis
public import Fibers.EllipsoidLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock

/-- Positive mass with respect to Lebesgue measure precludes degeneracy in any
affine hyperplane. -/
theorem cov_pos {g : Vec n → ℝ} (hl : Law volume g) (hm : Affine.FiniteSecondMoments g) :
    (Affine.cov g).PosDef := by
  let v (x : Vec n) := x - Affine.mean g
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    simp only [star_trivial, Affine.cov, Matrix.of_apply, mul_comm]
  intro w hw
  have hi (i j : Fin n) :=
    ((Affine.integrable_shifted_mul hl hm (Affine.mean g) i j).mul_const (w j)).const_mul (w i)
  have hh (x : Vec n) : (w ⬝ᵥ v x) ^ 2 * g x =
      ∑ i, ∑ j, w i * ((v x i * v x j * g x) * w j) := by
    rw [sq, dotProduct, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint : Integrable (fun x => (w ⬝ᵥ v x)^2 * g x) := by
    simp_rw [hh]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have he : (∫ x, (w ⬝ᵥ v x)^2 * g x) = star w ⬝ᵥ (Affine.cov g).mulVec w := by
    simp_rw [hh]
    unfold v
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, integral_mul_const]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, Affine.cov, Matrix.of_apply]
  rw [← he]
  let L : Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun x => w ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => dotProduct_smul _ _ _ }
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hw' : w ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
    exact hw (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hw'))
  have hn : ∀ᵐ x : Vec n, w ⬝ᵥ v x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    change volume ((fun x => x + -Affine.mean g) ⁻¹' (LinearMap.ker L : Set (Vec n))) = 0
    rw [measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ hk
  have hnn : 0 ≤ (fun x => (w ⬝ᵥ v x)^2 * g x) :=
    fun x => mul_nonneg (sq_nonneg _) (hl.nonneg x)
  refine lt_of_le_of_ne' (integral_nonneg hnn) fun h => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h
  have hg : g =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hae, hn] with x hx hx'
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hx')
  have h1 := hl.mass
  rw [integral_congr_ae hg, integral_zero] at h1
  exact zero_ne_one h1

theorem uniform_finite {B : Set (Vec n)} (hb : Body B) : FiniteLaw (Fibers.uniform B) := by
  have hl : Law volume (Fibers.uniform B) := law_uniform hb.1.measurableSet (body_pos hb)
  have hm : Affine.FiniteSecondMoments (Fibers.uniform B) := by
    intro i
    unfold Fibers.uniform
    simp_rw [← Set.indicator_mul_right B (fun z => z i ^ 2)]
    rw [integrable_indicator_iff hb.1.measurableSet]
    exact (show Continuous (fun z : Vec n => z i ^ 2 * (volume.real B)⁻¹) by
      fun_prop).continuousOn.integrableOn_compact hb.1
  exact ⟨hl,hm,cov_pos hl hm⟩

theorem section_entropy (hk : Axial K b V) {x : ℝ} (hx : |x| < b) :
    entropy volume (rho K x) = Real.log (width K |x| ^ n) := by
  have hs := section_body hk (abs_lt.mp hx)
  rw [width_abs hk.symmetric, width_pow hk.dimension]
  exact entropy_uniform hs.1.measurableSet (body_pos hs)

theorem entropy_eq (hk : Axial K b V) {t : ℝ} (ht : t ∈ Ico 0 b) :
    Real.log ((profile K b V).h t) + (profile K b V).V t = S (rho K) t := by
  have hx : |t| < b := by rw [abs_of_nonneg ht.1]; exact ht.2
  rw [S,section_entropy hk hx,section_entropy hk (x := -t) (by rwa [abs_neg]),abs_neg,
    abs_of_nonneg ht.1]
  simp only [profile]
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (wp hk ht) _).ne', Real.log_exp]
  ring

variable {p : Profile n}

theorem base_repr (p : Profile n) (x : ℝ) :
    BaseDensity p x = p.L.axis.indicator p.h |x| / (2 * p.mass 0) := by
  by_cases hx : |x| ∈ p.L.axis <;> simp [BaseDensity,hx]

theorem base_law (bm : BrunnMinkowski n) (hk : Axial K b V) :
    Law volume (BaseDensity (profile K b V)) := by
  let p := profile K b V
  have reg := regular bm hk
  let m := 2 * p.mass 0
  have hm : 0 < m := mul_pos two_pos (mass_pos reg reg.interval)
  obtain ⟨hi,he⟩ := BlocksLaw.reflect (integrableOn_h reg)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [base_repr]
    exact div_nonneg (indicator_nonneg (fun t ht => (reg.hpos t ht).le) _) hm.le
  · rw [show BaseDensity (profile K b V) = _ from funext (base_repr (profile K b V))]
    exact hi.div_const _
  · simp_rw [base_repr, integral_div]
    rw [he]
    exact div_self hm.ne'
  · let g (t : ℝ) := p.h t / m * Real.log (p.h t / m)
    have hc : ContinuousOn g p.L.axis :=
      Real.continuous_mul_log.comp_continuousOn ((continuousOn_h reg).div_const m)
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.continuous_mul_log.continuousOn (s := Icc 0 (p.h 0 / m)))
    have hi' : IntegrableOn (fun _ => R) p.L.axis :=
      show IntegrableOn (fun _ => R) (Ico 0 b) volume from integrableOn_const (by finiteness)
    have hg : IntegrableOn g p.L.axis := by
      apply hi'.mono' (hc.aestronglyMeasurable (measurableSet_axis _))
      filter_upwards [ae_restrict_mem (measurableSet_axis p.L)] with t ht
      exact hR _ ⟨div_nonneg (reg.hpos _ ht).le hm.le,
        div_le_div_of_nonneg_right (h_le bm hk ht) hm.le⟩
    apply (BlocksLaw.reflect hg).1.congr
    filter_upwards with x
    change p.L.axis.indicator g |x| = BaseDensity p x * Real.log (BaseDensity p x)
    by_cases hx : |x| ∈ p.L.axis <;> simp [g,m,BaseDensity,hx]

theorem normalizer (bm : BrunnMinkowski n) (hk : Axial K b V) :
    Ellipsoid.Z K b V = 2 * (profile K b V).mass 0 := by
  let p := profile K b V
  have he (x : ℝ) : (∫ y : Vec n, Ellipsoid.raw K b V (Fin.cons x y)) =
      p.L.axis.indicator p.h |x| := by
    by_cases hx : |x| < b
    · have hmem : |x| ∈ p.L.axis := ⟨abs_nonneg x,hx⟩
      have hg : (fun y : Vec n => Ellipsoid.raw K b V (Fin.cons x y)) =
          (sectionAt K x).indicator (fun _ => Real.exp (-V |x|)) := by
        funext y
        by_cases hy : Fin.cons x y ∈ K <;>
          simp [Ellipsoid.raw, Ellipsoid.strip, Ellipsoid.potential, head, sectionAt, hx, hy]
      rw [hg,integral_indicator_const _ (section_body hk (abs_lt.mp hx)).1.measurableSet,
        smul_eq_mul,indicator_of_mem hmem]
      change _ = Real.exp (-V |x|) * width K |x| ^ n
      rw [width_abs hk.symmetric, width_pow hk.dimension, mul_comm]
    · have hmem : |x| ∉ p.L.axis := fun h => hx h.2
      rw [indicator_of_notMem hmem]
      simp [Ellipsoid.raw, Ellipsoid.strip, head, Set.indicator, hx]
  exact (Majorant.integrate_fibers (Ellipsoid.int_raw hk)
    (Filter.Eventually.of_forall he)).2.trans (BlocksLaw.reflect (integrableOn_h (regular bm hk))).2

theorem joint_eq (bm : BrunnMinkowski n) (hk : Axial K b V) :
    jointDensity (profile K b V) (rho K) = Ellipsoid.density K b V := by
  funext z
  let p := profile K b V
  rw [Ellipsoid.density_apply, normalizer bm hk, jointDensity, BaseDensity]
  have hz : rest z ∈ sectionAt K (head z) ↔ z ∈ K := by
    change Fin.cons (head z) (rest z) ∈ K ↔ _
    rw [show Fin.cons (head z) (rest z) = z from Fin.cons_self_tail z]
  by_cases hx : |head z| < b
  · have hs : |head z| ∈ p.L.axis := ⟨abs_nonneg _,hx⟩
    have he : p.h |head z| = Real.exp (-V |head z|) * volume.real (sectionAt K (head z)) := by
      simp only [p, profile]
      rw [width_abs hk.symmetric, width_pow hk.dimension]
    rw [ite_eq_left hs, he, rho, Fibers.uniform]
    by_cases h : z ∈ K
    · rw [indicator_of_mem (hz.mpr h), Ellipsoid.raw, indicator_of_mem (show z ∈ Ellipsoid.strip K b
        from ⟨h,hx⟩), Ellipsoid.potential]
      have hp := body_pos (section_body hk (abs_lt.mp hx))
      rw [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hp.ne',mul_one]
    · rw [indicator_of_notMem (mt hz.mp h), mul_zero, Ellipsoid.raw,
        indicator_of_notMem (show z ∉ Ellipsoid.strip K b from fun hz => h hz.1), zero_div]
  · have hs : |head z| ∉ p.L.axis := fun h => hx h.2
    rw [ite_eq_right hs, zero_mul, Ellipsoid.raw, indicator_of_notMem
      (show z ∉ Ellipsoid.strip K b from fun hz => hx hz.2), zero_div]

theorem density_finite (bm : BrunnMinkowski n) (hk : Axial K b V) :
    FiniteLaw (Ellipsoid.density K b V) := by
  have hz : 0 < Ellipsoid.Z K b V := by
    rw [normalizer bm hk]
    exact mul_pos two_pos (mass_pos (regular bm hk) (regular bm hk).interval)
  have hl : Law volume (Ellipsoid.density K b V) := by
    refine ⟨fun z => div_nonneg (show 0 ≤ Ellipsoid.raw K b V z from
      indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z) hz.le,
      Ellipsoid.int_density hk, ?_, ?_⟩
    · simp_rw [Ellipsoid.density_apply, integral_div]
      exact div_self hz.ne'
    · apply ((Ellipsoid.int_potential hk).neg.sub
        ((Ellipsoid.int_density hk).mul_const (Real.log (Ellipsoid.Z K b V)))).congr
      filter_upwards with z
      simp only [Pi.sub_apply,Pi.neg_apply,Ellipsoid.density_apply,Ellipsoid.raw]
      by_cases h : z ∈ Ellipsoid.strip K b
      · rw [indicator_of_mem h,Real.log_div (Real.exp_pos _).ne' hz.ne',Real.log_exp]
        ring
      · simp [h]
  exact ⟨hl, Ellipsoid.finite_moments hk, cov_pos hl (Ellipsoid.finite_moments hk)⟩

theorem entropy_integrable (bm : BrunnMinkowski n) (hk : Axial K b V) :
    Integrable (fun x => BaseDensity (profile K b V) x * entropy volume (rho K x)) := by
  let p := profile K b V
  have hb := base_law bm hk
  have hp : Integrable (fun z => Ellipsoid.potential V z * jointDensity p (rho K) z) := by
    rw [joint_eq bm hk]
    exact Ellipsoid.int_potential hk
  have hv : Integrable (fun x => BaseDensity p x * V |x|) := by
    refine (Majorant.integrate_joint hp ?_).1
    filter_upwards with x hx
    have hl := (uniform_finite (section_body hk (abs_lt.mp hx.2))).1
    simp only [Ellipsoid.potential,head,Fin.cons_zero,integral_const_mul,rho,hl.mass,mul_one]
  apply ((hb.logInt.add hv).add (hb.integrable.mul_const (Real.log (2*p.mass 0)))).congr
  filter_upwards with x
  simp only [Pi.add_apply]
  by_cases hx : |x| < b
  · have ht : |x| ∈ p.L.axis := ⟨abs_nonneg _,hx⟩
    have he : entropy volume (rho K x) =
        Real.log (BaseDensity p x) + V |x| + Real.log (2*p.mass 0) := by
      have hm := mass_pos (regular bm hk) (regular bm hk).interval
      rw [section_entropy hk hx,BaseDensity,ite_eq_left ht,Real.log_div (h_pos hk ht).ne'
        (mul_pos two_pos hm).ne']
      change _ = Real.log (Real.exp (-V |x|) * width K |x| ^ n) - _ + _ + _
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (wp hk ht) _).ne',Real.log_exp]
      ring
    rw [he,mul_add,mul_add]
  · have ht : |x| ∉ p.L.axis := fun h => hx h.2
    simp [BaseDensity,ht,p]

theorem conditional (bm : BrunnMinkowski n) (hk : Axial K b V)
    {c v : Vec n} (hm : Centroids K b c v) :
    Conditional (profile K b V) (rho K) := by
  refine ⟨by rw [joint_eq bm hk]; exact density_finite bm hk,
    base_law bm hk, Filter.Eventually.of_forall fun _ ht =>
      uniform_finite (section_body hk (abs_lt.mp ht.2)),
    ⟨c,v,Filter.Eventually.of_forall fun _ ht => hm _ (abs_lt.mp ht.2)⟩, entropy_integrable bm hk⟩

theorem weighted_eq (bm : BrunnMinkowski n) (hk : Axial K b V) :
    FiniteLaw (weighted K V) ∧ G (weighted K V) = G (jointDensity (profile K b V) (rho K)) := by
  rw [joint_eq bm hk]
  have he : K.indicator (fun z => Real.exp (-V |head z|)) =ᵐ[volume] Ellipsoid.raw K b V := by
    filter_upwards [Parallel.ae_off_ends n b] with z hz
    have h : z ∈ Ellipsoid.strip K b ↔ z ∈ K :=
      ⟨And.left,fun hk' => ⟨hk',(Parallel.head_bound hk hk').lt_of_ne hz⟩⟩
    simp only [Ellipsoid.raw,Set.indicator,h,Ellipsoid.potential]
  refine Parallel.finite_congr (density_finite bm hk)
    (fun z => div_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
      (integral_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le)))) ?_
  filter_upwards [he] with z hz
  rw [weighted,Fibers.normalize,hz,integral_congr_ae he]
  rfl

end Fibers.Volume
