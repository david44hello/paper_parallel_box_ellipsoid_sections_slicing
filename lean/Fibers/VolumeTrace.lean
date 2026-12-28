-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock

theorem C_pos (hk : Axial K b V) {t : ℝ} (ht : t ∈ Ico 0 b) : (C (rho K) t).PosDef := by
  have ht' := Ellipsoid.half ht
  have hn : -t ∈ Ioo (-b) b := abs_lt.mp (by rw [abs_neg]; exact abs_lt.mpr ht')
  exact ((uniform_finite (section_body hk ht')).2.2.add
    (uniform_finite (section_body hk hn)).2.2).smul (by positivity)

variable {p : Profile n} {ρ : ℝ → Vec n → ℝ}

theorem int_entry (hr : p.Regular) (hc : Conditional p ρ) (i j : Fin n) :
    IntegrableOn (fun t => p.h t * C ρ t i j) p.L.axis := by
  obtain ⟨_,_,hm⟩ := hc.mean
  have hi := (Majorant.cov_residual hc hm i j.succ).1
  simp only [Fin.cons_succ] at hi
  refine (Majorant.fold_base hr (g := fun t => C ρ t i j) hi ?_).1
  intro t _
  simp only [C, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Average an arbitrary fixed linear combination of the covariance entries. -/
theorem avg_pair (hr : p.Regular) (hc : Conditional p ρ) (a : Mat n) :
    IntegrableOn (fun t => p.h t * ∑ i, ∑ j, a i j * C ρ t i j) p.L.axis ∧
    p.avg 0 (fun t => ∑ i, ∑ j, a i j * C ρ t i j) =
      ∑ i, ∑ j, a i j * meanC p ρ i j := by
  let g := fun i j t => a i j * (p.h t * C ρ t i j)
  have hi (i j : Fin n) : IntegrableOn (g i j) p.L.axis :=
    (int_entry hr hc i j).const_mul _
  have hj (i : Fin n) : IntegrableOn (fun t => ∑ j, g i j t) p.L.axis :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have he (t : ℝ) : p.h t * (∑ i, ∑ j, a i j * C ρ t i j) = ∑ i, ∑ j, g i j t := by
    simp only [Finset.mul_sum,g,mul_left_comm (p.h t)]
  unfold Profile.avg
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [show p.L.tail 0 = p.L.axis from rfl, integral_finsetSum _ (fun i _ => hj i), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g,integral_const_mul,meanC,Matrix.of_apply,Profile.avg,Length.axis,mul_div_assoc]

theorem meanC_pos (hk : Axial K b V) (hr : (profile K b V).Regular)
    (hc : Conditional (profile K b V) (rho K)) :
    (meanC (profile K b V) (rho K)).PosDef := by
  let p := profile K b V
  have hh : (meanC p (rho K)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change p.avg 0 (fun t => C (rho K) t j i) = p.avg 0 (fun t => C (rho K) t i j)
    apply congrArg (fun z => z / p.mass 0)
    exact setIntegral_congr_fun (measurableSet_axis p.L) fun t ht =>
      congrArg (p.h t * ·) ((C_pos hk ht).isHermitian.apply i j)
  refine PosDef.of_dotProduct_mulVec_pos hh ?_
  intro v hv
  let a : Mat n := Matrix.of fun i j => v i * v j
  have he (X : Mat n) : star v ⬝ᵥ (X *ᵥ v) = ∑ i, ∑ j, a i j * X i j := by
    simp only [star_trivial,dotProduct,mulVec,Finset.mul_sum,a,Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he, ← (avg_pair hr hc a).2]
  apply avg_pos hr hr.interval _ (avg_pair hr hc a).1
  intro t ht
  rw [← he]
  exact (C_pos hk ht).dotProduct_mulVec_pos hv

theorem det_le_of_trace (hn : 0 < n) {X : Mat n} (hX : X.PosSemidef) {r : ℝ}
    (ht : X.trace ≤ n * r) : X.det ≤ r ^ n := by
  let z := hX.isHermitian.eigenvalues
  have hz (i : Fin n) : 0 ≤ z i := hX.eigenvalues_nonneg i
  have hd : X.det = ∏ i, z i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq,z] using hX.isHermitian.det_eq_prod_eigenvalues
  have hs : X.trace = ∑ i, z i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq,z] using hX.isHermitian.trace_eq_sum_eigenvalues
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hn') (fun i _ => hz i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul,← hs,← hd] at ha
  have hx : 0 ≤ X.det := hX.det_nonneg
  have he := ha.trans ((div_le_iff₀ hn').mpr (by rwa [mul_comm r]))
  simpa only [Real.rpow_inv_natCast_pow hx hn.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg hx _) he n

theorem relative_det_le (hn : 0 < n) {N X : Mat n} (hN : N.PosDef) (hd : N.det = 1)
    (hX : X.PosSemidef) {r : ℝ} (ht : (N⁻¹ * X).trace ≤ n * r) : X.det ≤ r ^ n := by
  obtain ⟨T,_,hT,_,_⟩ := Spectral.exists_congruence hN hN
    (by rw [sub_self]; exact PosSemidef.zero)
    (by rw [two_smul, add_sub_cancel_right]; exact hN.posSemidef)
  have h : (Tᵀ * X * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hX.conjTranspose_mul_mul_same T
  have he := congrArg Matrix.det hT
  rw [det_mul,det_mul,hd,mul_one,det_one] at he
  have hdet : (Tᵀ * X * T).det = X.det := by
    rw [det_mul,det_mul,mul_right_comm,he,one_mul]
  rw [← hdet]
  apply det_le_of_trace hn h
  rwa [Matrix.trace_mul_cycle, ← Spectral.inv_of_normalization hT]

theorem avg_trace (hr : p.Regular) (hc : Conditional p ρ) (N : Mat n) :
    IntegrableOn (fun t => p.h t * (N * C ρ t).trace) p.L.axis ∧
    p.avg 0 (fun t => (N * C ρ t).trace) = (N * meanC p ρ).trace := by
  have he (X : Mat n) : (N*X).trace = ∑ i, ∑ j, Nᵀ i j * X i j := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,mul_comm]
  simp_rw [he]
  exact avg_pair hr hc Nᵀ

/-- A single determinant-one comparison ellipsoid for almost every section. -/
def TraceBound (K : Set (Vec (n+1))) (b : ℝ) (N : Mat n) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ico 0 b),
    (12:ℝ) * (N⁻¹ * C (rho K) t).trace ≤ n * width K t ^ 2

theorem bound_of_trace (bm : BrunnMinkowski n) (hk : Axial K b V)
    {c v : Vec n} (hm : Centroids K b c v) {N : Mat n} (hN : N.PosDef) (hd : N.det = 1)
    (ht : TraceBound K b N) : Bound K b V := by
  let p := profile K b V
  have hr := regular bm hk
  have hc := conditional bm hk hm
  have hp := meanC_pos hk hr hc
  apply relative_det_le hk.dimension hN hd (hp.posSemidef.smul (by norm_num : (0:ℝ) ≤ 12))
  obtain ⟨hi,he⟩ := avg_trace hr hc N⁻¹
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← he]
  let i : Fin n := ⟨0,hk.dimension⟩
  have hw : IntegrableOn (fun t => p.h t * width K t ^ 2) p.L.axis := by
    simpa only [p,profile,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      using integrableOn_h_mul_entry hr i i
  unfold meanSquare Profile.avg
  rw [← mul_div_assoc, ← mul_div_assoc, ← integral_const_mul, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (mass_pos hr hr.interval).le
  apply integral_mono_ae (hi.const_mul _) (hw.const_mul _)
  filter_upwards [ht,ae_restrict_mem measurableSet_Ico] with t h hmem
  rw [mul_left_comm (12:ℝ),mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left h (h_pos hk hmem).le

/-- Proportional section covariances reduce the trace hypothesis to the
sectional determinant inequalities, which are explicit inputs. -/
theorem bound_of_proportional (bm : BrunnMinkowski n) (hk : Axial K b V)
    {c v : Vec n} (hm : Centroids K b c v) {B : Mat n} (hB : B.PosDef)
    (hprop : ∀ᵐ t ∂volume.restrict (Ico 0 b), ∃ a : ℝ, C (rho K) t = a • B)
    (hsec : ∀ᵐ t ∂volume.restrict (Ico 0 b),
      ((12:ℝ) • C (rho K) t).det ≤ volume.real (sectionAt K t) ^ 2) :
    Bound K b V := by
  let d := B.det ^ ((n:ℝ)⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hB.det_pos _
  let N := d⁻¹ • B
  have hN : N.PosDef := hB.smul (inv_pos.mpr hd)
  have hdet : N.det = 1 := by
    have he : d^n = B.det := Real.rpow_inv_natCast_pow hB.det_pos.le hk.dimension.ne'
    rw [show N = d⁻¹ • B from rfl, det_smul, Fintype.card_fin, inv_pow, he, inv_mul_cancel₀ hB.det_pos.ne']
  apply bound_of_trace bm hk hm hN hdet
  filter_upwards [hprop,hsec,ae_restrict_mem measurableSet_Ico] with t ht hs ht'
  obtain ⟨a,ha⟩ := ht
  have he : C (rho K) t = (a*d) • N := by
    rw [ha,show N = d⁻¹ • B from rfl, smul_smul,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
  let i : Fin n := ⟨0,hk.dimension⟩
  have hp : 0 < (C (rho K) t) i i := (C_pos hk ht').diag_pos
  rw [he,Matrix.smul_apply,smul_eq_mul] at hp
  have hpos : 0 < a*d := pos_of_mul_pos_left hp hN.diag_pos.le
  rw [he,smul_smul,det_smul,Fintype.card_fin,hdet,mul_one,← width_pow hk.dimension K t,
    ← pow_mul,Nat.mul_comm,pow_mul] at hs
  have hl := (pow_le_pow_iff_left₀ (mul_pos (by norm_num) hpos).le
    (sq_nonneg _) hk.dimension.ne').mp hs
  rw [he,Matrix.mul_smul, Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one),
    trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,← mul_assoc, mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Fibers.Volume
