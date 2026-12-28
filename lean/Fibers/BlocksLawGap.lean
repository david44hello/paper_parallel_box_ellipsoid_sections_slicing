-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.BlocksLawDet
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

theorem slot_count (e : Slots dims ≃ Fin N) :
    (N : ℝ) = (∑ i, (dims i : ℝ)) + 1 := by
  have h : N = (∑ i, dims i) + 1 := by
    simpa [Slots, Fintype.card_option, Fintype.card_sigma] using (Fintype.card_congr e).symm
  exact_mod_cast h

theorem sum_gap (ρ : ∀ i, Vec (dims i) → ℝ) :
    ∑ i, G (ρ i) = 2 * ∑ i, entropy volume (ρ i) - (∑ i, (dims i : ℝ)) * log 12 -
      ∑ i, log (Affine.cov (ρ i)).det := by
  simp only [G, gap, Fintype.card_fin, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

/-- The profile dimensions need only enumerate the coordinates of each factor.
Their order need not coincide with the order in the joint density. -/
theorem avg_det (idx : Fin d → Fin m)
    (hcount : ∀ i, (Finset.univ.filter (fun j => idx j = i)).card = dims i)
    (hm : ∀ t ∈ p.L.axis, p.M t = Matrix.diagonal (fun j => (f t (idx j))^2)) :
    (p.A 0).det = widthDet p f dims := by
  have he : p.A 0 = Matrix.diagonal (fun j => p.avg 0 (fun t => (f t (idx j))^2)) := by
    ext i j
    rw [Profile.A, Matrix.of_apply, Profile.avg, Matrix.diagonal_apply]
    have h : (∫ t in p.L.axis, p.h t * p.M t i j) =
        ∫ t in p.L.axis, p.h t * (if i = j then (f t (idx i))^2 else 0) := by
      refine setIntegral_congr_fun (axis_meas p.L) fun t ht => ?_
      rw [hm t ht, Matrix.diagonal_apply]
    change (∫ t in p.L.axis, p.h t * p.M t i j) / p.mass 0 = _
    rw [h]
    by_cases hij : i = j
    · subst j; simp only [ite_true]; rfl
    · simp [hij]
  rw [he, Matrix.det_diagonal, ← Finset.prod_fiberwise' Finset.univ idx
    (fun i => p.avg 0 (fun t => (f t i)^2))]
  simp only [Finset.prod_const, hcount, widthDet]

theorem avg_det_equiv (a : (Σ i, Fin (dims i)) ≃ Fin d)
    (hm : ∀ t ∈ p.L.axis, p.M t = Matrix.diagonal (fun j => (f t (a.symm j).1)^2)) :
    (p.A 0).det = widthDet p f dims := by
  apply avg_det (fun j => (a.symm j).1) _ hm
  intro i
  let E : Fin (dims i) → {j : Fin d // (a.symm j).1 = i} :=
    fun k => ⟨a ⟨i,k⟩, by simp⟩
  have he : Function.Bijective E := by
    constructor
    · intro k l h
      have he : (⟨i,k⟩ : Σ i, Fin (dims i)) = ⟨i,l⟩ := a.injective (congrArg Subtype.val h)
      simpa using he
    · rintro ⟨j,hj⟩
      obtain ⟨⟨k,u⟩,rfl⟩ := a.surjective j
      simp only [Equiv.symm_apply_apply] at hj
      subst k
      exact ⟨u,rfl⟩
  simpa [Fintype.card_subtype] using (Fintype.card_congr (Equiv.ofBijective E he)).symm

namespace Input
variable (H : Input p f dims) (R : Factors ρ) (e : Slots dims ≃ Fin N)
include H R

/-- The independent factor gaps cancel exactly. This version uses raw moments
and is independent of any matrix profile or geometric inequality. -/
theorem gap_eq :
    G (productDensity p.L p.V f dims ρ e) - ∑ i, G (ρ i) =
      log (p.mass 0 ^ 2 * exp (2 * p.avg 0 p.V) /
        (3 * p.avg 0 (fun t => t^2) * widthDet p f dims)) := by
  have hdet (i : Fin m) := (R i).1.2.2.det_pos
  have hprod := Finset.prod_pos (s := Finset.univ) (fun i _ => hdet i)
  have hlog : log 12 = 2 * log 2 + log 3 := by
    rw [show (12 : ℝ) = 2^2 * 3 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow]
    norm_num
  have ha := H.avg_sq_pos
  have hw := H.widthDet_pos
  have hp := H.mass
  rw [sum_gap, G, gap, (H.product_entropy R e).2, H.determinant R e, Fintype.card_fin, slot_count e,
    log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',
    log_mul (mul_pos ha hw).ne' hprod.ne', log_mul ha.ne' hw.ne',
    log_prod (fun i _ => (hdet i).ne'), log_div (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp,
    log_mul (by positivity) hw.ne', log_mul (by norm_num) ha.ne', hlog]
  push_cast
  ring

theorem gap_eq_profile (hdet : (p.A 0).det = widthDet p f dims) :
    G (productDensity p.L p.V f dims ρ e) - ∑ i, G (ρ i) = log (p.rhs / p.lhs) := by
  rw [Profile.rhs, Profile.lhs, hdet]
  exact H.gap_eq R e

theorem comparison (hdet : (p.A 0).det = widthDet p f dims) (hc : p.Comparison) :
    let Z := productDensity p.L p.V f dims ρ e
    FiniteLaw Z ∧ ∑ i, G (ρ i) ≤ G Z ∧ (G Z = ∑ i, G (ρ i) ↔ p.Rigid) := by
  have hl : 0 < p.lhs := by
    rw [Profile.lhs, hdet]
    exact mul_pos (mul_pos (by norm_num) H.avg_sq_pos) H.widthDet_pos
  have he : 1 ≤ p.rhs / p.lhs := (one_le_div hl).mpr hc.2.1
  refine ⟨H.finite R e, ?_, ?_⟩
  · rw [← sub_nonneg, H.gap_eq_profile R e hdet]
    exact log_nonneg he
  · rw [← sub_eq_zero, H.gap_eq_profile R e hdet, ← hc.2.2]
    constructor
    · intro h
      have eq := congrArg Real.exp h
      rw [exp_log (zero_lt_one.trans_le he), exp_zero] at eq
      exact ((div_eq_one_iff_eq hl.ne').mp eq).symm
    · intro h
      rw [← h, div_self hl.ne', log_one]

end Input

end Fibers.BlocksLaw
