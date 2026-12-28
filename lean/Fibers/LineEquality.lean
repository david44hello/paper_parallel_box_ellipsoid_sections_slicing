-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.SumsSchurLine

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical
namespace Fibers.Sums

private theorem prod_bound {k : ℕ} (F : Fin k → ℝ) (h : ∀ i, 1 ≤ F i)
    (s : Finset (Fin k)) : 1 + ∑ i ∈ s, (F i - 1) ≤ ∏ i ∈ s, F i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : 0 ≤ ∑ j ∈ s, (F j - 1) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (h j)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    nlinarith [mul_le_mul_of_nonneg_left ih (zero_le_one.trans (h i)),
      mul_nonneg (sub_nonneg.mpr (h i)) hs]

private theorem prod_equality {k : ℕ} (F : Fin k → ℝ) (h : ∀ i, 1 ≤ F i) :
    (∏ i, F i) = 1 + ∑ i, (F i - 1) ↔ ∀ i j, i ≠ j → F i = 1 ∨ F j = 1 := by
  constructor
  · intro he i j hij
    by_contra! hn
    let s := Finset.univ.erase i
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have hp : 0 < ∑ a ∈ s, (F a-1) := Finset.sum_pos'
      (fun a _ => sub_nonneg.mpr (h a)) ⟨j,hj,sub_pos.mpr ((h j).lt_of_ne hn.2.symm)⟩
    rw [← Finset.mul_prod_erase _ F (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => F j - 1) (Finset.mem_univ i)] at he
    have hi := sub_pos.mpr ((h i).lt_of_ne hn.1.symm)
    nlinarith only [he, mul_pos hi hp, mul_le_mul_of_nonneg_left (prod_bound F h s)
      (zero_le_one.trans (h i))]
  · intro he
    by_cases hf : ∀ i, F i = 1
    · simp [hf]
    obtain ⟨i,hi⟩ := not_forall.mp hf
    have hother (j) (_ : j ∈ Finset.univ) (hj : j ≠ i) : F j = 1 :=
      (he i j hj.symm).resolve_left hi
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) hother,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j hj hn => sub_eq_zero.mpr
          (hother j hj hn))]
    ring

def StraightChords {n : ℕ} (K : Set (Vec (n+1))) :=
  (∀ᵐ x ∂baseLaw K, width K x = halfChordMean K) ∧
    ∃ l : Vec n →ₗ[ℝ] ℝ, middle K =ᵐ[baseLaw K] ⇑l

/-- Equality in the numerical comparison of Section 7.1 allows at most
one summand with a varying half-length or nonlinear midpoint, up to sets
of base measure zero. -/
theorem equality {k N : ℕ} (hk0 : 0 < k) (d : Fin k → ℕ)
    (K : ∀ i, Set (Vec (d i + 1))) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i)) :
    let p := ∑ i, halfChordMean (K i)
    let plus := fun i => Fibers.enlarge (K i) (p - halfChordMean (K i))
    G (uniform (alongLine d K s)) = ∑ i, G (uniform (plus i)) ↔
      ∀ i j, i ≠ j → StraightChords (K i) ∨ StraightChords (K j) := by
  let p := ∑ i, halfChordMean (K i)
  let F := fun i => localFactor (K i) p
  have hk := fun i => (hK i).1
  have hs := fun i => (hK i).2
  have hp : 0 < p := Finset.sum_pos (fun i _ => halfChordMean_pos (hk i) (hs i))
    ⟨⟨0,hk0⟩, Finset.mem_univ _⟩
  have hprob : ∀ i, IsProbabilityMeasure (baseLaw (K i)) := fun i => base_probability (hk i)
  have hn : ∀ i, ∀ᵐ x ∂baseLaw (K i), 0 ≤ rescale p (width (K i)) x :=
    fun i => (base_ae (hk i).1).mono fun x hx =>
      div_nonneg (width_nonneg (hk i).1 (hs i) x hx) hp.le
  have he (i) : F i = 1 ↔ StraightChords (K i) := by
    have hf := factor_enlarge_eq_one_iff
      (fun j => rescale_memLp (chord_memLp (hk j) (hs j)).1 p)
      hn (mean_total hk hs hp rfl) i
      (rescale_memLp (chord_memLp (hk i) (hs i)).2 p) (base_position (hk i))
    unfold F localFactor StraightChords
    rw [hf,mean_rescale (hk i) (hs i)]
    refine and_congr ?_ ?_
    · simp only [rescale,div_left_inj₀ hp.ne']
    · constructor
      · rintro ⟨l,hl⟩
        refine ⟨p • l,?_⟩
        filter_upwards [hl] with x hx
        change middle _ x / p = l x at hx
        exact (div_eq_iff hp.ne').mp hx |>.trans (mul_comm _ _)
      · rintro ⟨l,hl⟩
        refine ⟨p⁻¹ • l,?_⟩
        filter_upwards [hl] with x hx
        change middle _ x / p = p⁻¹ * l x
        rw [hx,div_eq_inv_mul]
  have hf : ∀ i, 1 ≤ F i := (line_factors k N hk0 d K s hK).1
  have hden : 0 < 1 + ∑ i, (F i - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hf i))
  have hnum : 0 < ∏ i, F i := Finset.prod_pos fun i _ => zero_lt_one.trans_le (hf i)
  dsimp only
  rw [← sub_eq_zero,line_gap_formula k N hk0 d K s hK]
  change log ((∏ i, F i) / (1 + ∑ i, (F i - 1))) = 0 ↔ _
  rw [← log_one, Real.log_injOn_pos.eq_iff (show _ ∈ Ioi (0:ℝ) from div_pos hnum hden)
    (show (1 : ℝ) ∈ Ioi (0:ℝ) from one_pos),div_eq_one_iff_eq hden.ne',prod_equality F hf]
  simp_rw [he]

end Fibers.Sums
