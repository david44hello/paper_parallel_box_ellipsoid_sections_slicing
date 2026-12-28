-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Fibers.TVProduct

def prism {d : ℕ} (j : Fin d) (K : Set (Vec 2)) : Set (Vec (d+1)) :=
  {x | ![head x, rest x j] ∈ K ∧ ∀ i, i ≠ j → |rest x i| ≤ 1}

variable {d : ℕ} (j : Fin d) {K L : Set (Vec 2)}

private theorem cube_pi (n : ℕ) :
    cube n = Set.univ.pi (fun _ : Fin n => Icc (-1:ℝ) 1) := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, abs_le, Set.mem_univ_pi, Set.mem_Icc]

private theorem cube_body (n : ℕ) : Body (cube n) := by
  rw [cube_pi]
  refine ⟨isCompact_univ_pi (fun _ => isCompact_Icc), convex_pi (fun _ _ => convex_Icc _ _),
    0, ?_⟩
  rw [interior_pi_set (finite_univ)]
  simp [interior_Icc]

private theorem cube_volume (n : ℕ) : volume.real (cube n) = 2^n := by
  rw [cube_pi, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, Real.volume_real_Icc]
  norm_num

/-- Extract coordinate zero and then coordinate j of the remaining vector.
The second component lists the other coordinates in their original order. -/
def coords : Vec (d+1) ≃ᵐ Vec 2 × Vec (d-1) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1+1) => ℝ) 0).trans
      (((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j)).trans
        (MeasurableEquiv.prodAssoc.symm.trans
          (MeasurableEquiv.finTwoArrow.symm.prodCongr (MeasurableEquiv.refl (Vec n)))))

theorem coords_preserving : MeasurePreserving (coords j) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1+1) => ℝ) 0
    have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j)
    have h₃ := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Vec n)).symm _
    have h₄ := ((volume_preserving_finTwoArrow ℝ).symm _).prod
      (MeasurePreserving.id (volume : Measure (Vec n)))
    exact (h₄.comp h₃).comp (h₂.comp h₁)

theorem coords_apply {n : ℕ} (i : Fin (n+1)) (x : Vec (n+1+1)) :
    coords i x = (![head x, rest x i], fun k => rest x (i.succAbove k)) := by
  refine Prod.ext ?_ rfl
  ext k
  fin_cases k <;> rfl

/-- Linear structure on the same volume-preserving coordinate permutation. -/
def split : Vec (d+1) ≃ₗ[ℝ] Vec 2 × Vec (d-1) where
  toEquiv := (coords j).toEquiv
  map_add' := by
    cases d with
    | zero => exact Fin.elim0 j
    | succ n =>
      intro x y
      refine Prod.ext ?_ rfl
      ext k
      fin_cases k <;> rfl
  map_smul' := by
    cases d with
    | zero => exact Fin.elim0 j
    | succ n =>
      intro a x
      refine Prod.ext ?_ rfl
      ext k
      fin_cases k <;> rfl

theorem prism_eq_preimage (K : Set (Vec 2)) :
    prism j K = coords j ⁻¹' (K ×ˢ cube (d-1)) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    ext x
    rw [Set.mem_preimage, coords_apply]
    change (_ ∧ ∀ i, i ≠ j → |rest x i| ≤ 1) ↔
      (_ ∧ ∀ k, |rest x (j.succAbove k)| ≤ 1)
    refine and_congr_right fun _ => ⟨fun h k => h _ (j.succAbove_ne k), ?_⟩
    intro h i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    exact h k

theorem prism_body (hK : Body K) : Body (prism j K) := by
  have hc := cube_body (d-1)
  let e := (split j).toContinuousLinearEquiv.toHomeomorph
  rw [prism_eq_preimage]
  change Body (e ⁻¹' (K ×ˢ cube (d-1)))
  refine ⟨e.isCompact_preimage.mpr (hK.1.prod hc.1),
    (hK.2.1.prod hc.2.1).linear_preimage (split j).toLinearMap, ?_⟩
  rw [← e.preimage_interior, interior_prod_eq]
  exact (hK.2.2.prod hc.2.2).preimage e.surjective

theorem prism_volume (K : Set (Vec 2)) :
    volume.real (prism j K) = volume.real K * 2^(d-1) := by
  rw [prism_eq_preimage, measureReal_def, (coords_preserving j).measure_preimage_equiv]
  change ((volume : Measure (Vec 2)).prod volume).real (K ×ˢ cube (d-1)) = _
  rw [measureReal_prod_prod, cube_volume]

theorem mem_prism_split (x : Vec (d+1)) :
    x ∈ prism j K ↔ (split j x).1 ∈ K ∧ (split j x).2 ∈ cube (d-1) := by
  rw [prism_eq_preimage]
  rfl

theorem prism_cube : prism j (cube 2) = cube (d+1) := by
  ext x
  change ((∀ k, |(![head x, rest x j] : Vec 2) k| ≤ 1) ∧
    ∀ i, i ≠ j → |rest x i| ≤ 1) ↔ ∀ i, |x i| ≤ 1
  rw [Fin.forall_fin_two, Fin.forall_fin_succ]
  change ((|head x| ≤ 1 ∧ |rest x j| ≤ 1) ∧ ∀ i, i ≠ j → |rest x i| ≤ 1) ↔
    |head x| ≤ 1 ∧ ∀ i, |rest x i| ≤ 1
  constructor
  · rintro ⟨⟨hx,hj⟩,h⟩
    refine ⟨hx, fun i => ?_⟩
    by_cases hi : i = j
    · exact hi ▸ hj
    · exact h i hi
  · exact fun h => ⟨⟨h.1,h.2 j⟩, fun i _ => h.2 i⟩

/-- Act by A in the distinguished plane and fix the remaining coordinates. -/
def extend (A : Vec 2 ≃ₗ[ℝ] Vec 2) : Vec (d+1) ≃ₗ[ℝ] Vec (d+1) :=
  ((split j).trans (A.prodCongr (LinearEquiv.refl ℝ (Vec (d-1))))).trans (split j).symm

theorem split_extend (A : Vec 2 ≃ₗ[ℝ] Vec 2) (x : Vec (d+1)) :
    split j (extend j A x) = (A (split j x).1, (split j x).2) :=
  (split j).apply_symm_apply _

theorem prism_image (A : Vec 2 ≃ₗ[ℝ] Vec 2) (K : Set (Vec 2)) :
    prism j (A '' K) = extend j A '' prism j K := by
  ext y
  obtain ⟨x, rfl⟩ := (extend j A).surjective y
  rw [(extend j A).injective.mem_set_image, mem_prism_split, split_extend, mem_prism_split]
  exact and_congr A.injective.mem_set_image Iff.rfl

theorem prism_centeredBox (hK : CenteredBox K) : CenteredBox (prism j K) := by
  obtain ⟨A, rfl⟩ := hK
  exact ⟨extend j A, by rw [prism_image, prism_cube]⟩

/-- Product with an independent uniform cube, in the original coordinates. -/
def lift (f : Vec 2 → ℝ) (x : Vec (d+1)) :=
  f (split j x).1 * uniform (cube (d-1)) (split j x).2

theorem uniform_prism (K : Set (Vec 2)) : uniform (prism j K) = lift j (uniform K) := by
  ext x
  by_cases hx : (split j x).1 ∈ K <;> by_cases hy : (split j x).2 ∈ cube (d-1) <;>
    simp [lift, uniform, prism_volume, cube_volume, mem_prism_split, hx, hy, mul_comm]

private theorem cube_integral (n : ℕ) : (∫ x, uniform (cube n) x) = 1 := by
  rw [uniform, integral_indicator_const _ (cube_body n).1.measurableSet,
    smul_eq_mul, cube_volume, mul_inv_cancel₀ (by positivity)]

theorem totalVariation_lift (f g : Vec 2 → ℝ) :
    totalVariation (lift j f) (lift j g) = totalVariation f g := by
  let F := fun y : Vec 2 × Vec (d-1) => |f y.1 - g y.1| * uniform (cube (d-1)) y.2
  have he (x : Vec (d+1)) : |lift j f x - lift j g x| = F (coords j x) := by
    have h : 0 ≤ uniform (cube (d-1)) (split j x).2 :=
      Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) _
    unfold lift
    rw [← sub_mul, abs_mul, abs_of_nonneg h]
    rfl
  unfold totalVariation
  simp_rw [he]
  rw [(coords_preserving j).integral_comp' F]
  have hF : (∫ y, F y) = (∫ x, |f x - g x|) * ∫ z, uniform (cube (d-1)) z :=
    integral_prod_mul (μ := volume) (ν := volume) (fun x => |f x - g x|) (uniform (cube (d-1)))
  rw [hF, cube_integral, mul_one]

theorem totalVariation_prism (K L : Set (Vec 2)) :
    totalVariation (uniform (prism j K)) (uniform (prism j L)) =
      totalVariation (uniform K) (uniform L) := by
  rw [uniform_prism, uniform_prism, totalVariation_lift]

theorem distance_lift_le (f : Vec 2 → ℝ) : distance (lift j f) ≤ distance f := by
  unfold distance
  apply le_csInf
  · refine ⟨_, cube 2, ⟨LinearEquiv.refl ℝ (Vec 2), ?_⟩, rfl⟩
    exact (Set.image_id _).symm
  rintro _ ⟨K, hK, rfl⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨L, _, rfl⟩
    exact div_nonneg (integral_nonneg (fun x => abs_nonneg _)) (by norm_num)
  · exact ⟨prism j K, prism_centeredBox j hK, by rw [uniform_prism, totalVariation_lift]⟩

theorem prism_distance_le (K : Set (Vec 2)) :
    distance (uniform (prism j K)) ≤ distance (uniform K) := by
  rw [uniform_prism]
  exact distance_lift_le j _

end Fibers.TVProduct
