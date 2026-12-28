-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.ParallelScales
public import Fibers.ParallelLaw
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Real

/-- Axial slot zero, singleton block i in slot i.succ. -/
def slots (n : ℕ) : Slots (ones n) ≃ Fin (n+1) :=
  let e : (Σ i : Fin n, Fin (ones n i)) ≃ Fin n :=
    { toFun := Sigma.fst
      invFun := fun i => ⟨i, (0 : Fin 1)⟩
      left_inv := by
        rintro ⟨i,j⟩
        change (⟨i,(0 : Fin 1)⟩ : Σ k, Fin (ones n k)) = ⟨i,j⟩
        have : j = (0 : Fin 1) := Subsingleton.elim _ _
        rw [this]
      right_inv := fun _ => rfl }
  (Equiv.optionCongr e).trans (finSuccEquiv n).symm

theorem slots_none (n : ℕ) : slots n none = 0 := finSuccEquiv_symm_none

theorem slots_some (i : Fin n) (j : Fin (ones n i)) :
    slots n (some ⟨i,j⟩) = i.succ := finSuccEquiv_symm_some i

def raw (b : ℝ) (V : ℝ → ℝ) (f : ℝ → Vec n) (z : Vec (n+1)) : ℝ :=
  if |head z| ∈ Ico 0 b then exp (-shift V |head z|) *
    ∏ i, rho 1 (fun _ => rest z i / f |head z| i)
  else 0

theorem product_eq (b : ℝ) (V : ℝ → ℝ) (f : ℝ → Vec n) :
    productDensity (.finite b) (shift V) f (ones n) (fun _ => rho 1) (slots n) =
    normalize (raw b V f) := by
  unfold productDensity
  apply congrArg normalize
  funext z
  simp only [raw, slots_none, head, rest, slots_some, Length.axis, Length.tail]
  rfl

theorem factor_mem {x r : ℝ} (hr : 0 < r) :
    (fun _ => x / r) ∈ cube 1 ↔ |x| ≤ r := by
  simp [cube, abs_div, abs_of_pos hr, div_le_iff₀ hr]

theorem factors {z w : Vec n} (hw : ∀ i, 0 < w i) :
    (∏ i, rho 1 (fun _ => z i / w i)) =
      if ∀ i, |z i| ≤ w i then ((2:ℝ)^n)⁻¹ else 0 := by
  split
  · next h =>
      have he (i : Fin n) : rho 1 (fun _ => z i / w i) = (2:ℝ)⁻¹ := by
        rw [rho, indicator_of_mem ((factor_mem (hw i)).mpr (h i)), pow_one]
      simp_rw [he]
      simp
  · next h =>
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [rho, indicator_of_notMem (mt (factor_mem (hw i)).mp hi)])

theorem ae_off_ends (n : ℕ) (b : ℝ) : ∀ᵐ z : Vec (n+1), |head z| ≠ b := by
  have h (a : ℝ) : ∀ᵐ z : Vec (n+1), head z ≠ a :=
    Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0 a
  filter_upwards [h b, h (-b)] with z hz hz'
  rcases le_total 0 (head z) with hn | hn
  · rwa [abs_of_nonneg hn]
  rw [abs_of_nonpos hn]
  exact fun he => hz' (by linarith)

theorem head_bound (hK : Axial K b V) {z : Vec (n+1)} (hz : z ∈ K) : |head z| ≤ b :=
  abs_le.mpr (show head z ∈ Icc (-b) b by rw [← hK.projection]; exact mem_image_of_mem _ hz)

variable {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} {f : ℝ → Vec n}

/-- The raw densities agree up to the harmless normalization factor off the
endpoint hyperplanes. The formula also covers points outside the projection. -/
theorem raw_eq (hK : Axial K b V) (h : Rectified K b T f) :
    ∀ᵐ y, K.indicator (fun z => exp (-V |head z|)) y =
      (exp (-V 0) * 2^n) * raw b V f (T.symm y) := by
  filter_upwards [ae_off_ends n b] with y hy
  have ht : head (T.symm y) = head y :=
    (h.axis (T.symm y)).symm.trans (congrArg head (T.apply_symm_apply y))
  rw [raw, ht]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hi : |head y| ∈ Ico 0 b := ⟨abs_nonneg _, hlt⟩
    have hm := h.slices (T.symm y) (by rwa [ht])
    rw [T.apply_symm_apply, ht] at hm
    rw [ite_eq_left hi, factors (fun i => (h.widths i).2.1 _ hi)]
    by_cases hmem : y ∈ K
    · rw [indicator_of_mem hmem, ite_eq_left (hm.mp hmem), shift, neg_sub, exp_sub, exp_neg, exp_neg]
      field_simp
    · rw [indicator_of_notMem hmem, ite_eq_right (mt hm.mpr hmem), mul_zero, mul_zero]
  · have hn : y ∉ K := fun hy => hgt.not_ge (head_bound hK hy)
    have hi : |head y| ∉ Ico 0 b := fun h => hgt.not_ge h.2.le
    rw [indicator_of_notMem hn, ite_eq_right hi, mul_zero]

theorem weighted_transfer (hK : Axial K b V) (h : Rectified K b T f)
    (hf : FiniteLaw (normalize (raw b V f))) :
    FiniteLaw (weighted K V) ∧ G (weighted K V) = G (normalize (raw b V f)) :=
  transfer T (by positivity : exp (-V 0) * 2^n ≠ 0) (raw_eq hK h)
    (indicator_nonneg (fun _ _ => (exp_pos _).le)) hf

theorem weighted_eq_product (hK : Axial K b V) (h : Rectified K b T f) :
    weighted K V =ᵐ[volume] LogConcaveEntropy278.Affine.transform T 0
      (productDensity (.finite b) (shift V) f (ones n) (fun _ => rho 1) (slots n)) := by
  rw [product_eq]
  exact normalize_affine T (by positivity : exp (-V 0) * 2^n ≠ 0) (raw_eq hK h)

theorem blocks (hb : BlocksClaim) (hK : Axial K b V) (h : Rectified K b T f) :
    FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
      (G (weighted K V) = 0 ↔ Shape (.finite b) (shift V) f (ones n)) := by
  have hb' := hb n (n+1) (.finite b) (shift V) f (ones n) (fun _ => rho 1)
    (slots n) (scales hK h) (fun _ => ⟨rho_finite 1, rho_mean 1⟩)
  dsimp only at hb'
  rw [product_eq] at hb'
  simp only [rho_gap, Finset.sum_const_zero] at hb'
  obtain ⟨hw, he⟩ := weighted_transfer hK h hb'.1
  rw [he]
  exact ⟨hw, hb'.2⟩

/-- For constant axial weight a centered parallelepiped has the cube gap.
Endpoint values of V play no role. -/
theorem centered_zero (hK : Axial K b V) (hv : ∀ t ∈ Ico 0 b, V t = V 0)
    (hc : CenteredBox K) : G (weighted K V) = 0 := by
  obtain ⟨A, he⟩ := hc
  have ha : ∀ᵐ y, K.indicator (fun z => exp (-V |head z|)) y =
      (exp (-V 0) * 2^(n+1)) * rho (n+1) (A.symm y) := by
    filter_upwards [ae_off_ends n b] with y hy
    have hm : A.symm y ∈ cube (n+1) ↔ y ∈ K := by
      rw [he]
      constructor
      · exact fun h => ⟨A.symm y, h, A.apply_symm_apply _⟩
      · rintro ⟨z, hz, rfl⟩
        rwa [A.symm_apply_apply]
    rw [rho]
    by_cases h : y ∈ K
    · have ht : |head y| ∈ Ico 0 b := ⟨abs_nonneg _, lt_of_le_of_ne (head_bound hK h) hy⟩
      rw [indicator_of_mem h, indicator_of_mem (hm.mpr h), hv _ ht]
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mp h), mul_zero]
  have ht := (transfer A (by positivity : exp (-V 0) * 2^(n+1) ≠ 0) ha
    (indicator_nonneg (fun _ _ => (exp_pos _).le)) (by rw [rho_normalize]; exact rho_finite _)).2
  rw [rho_normalize] at ht
  exact ht.trans (rho_gap _)

end Fibers.Parallel
