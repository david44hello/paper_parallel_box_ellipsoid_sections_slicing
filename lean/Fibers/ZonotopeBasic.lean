-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurGlue

@[expose] public section
noncomputable section
open Set Module
open scoped Pointwise Classical
namespace Fibers.Zonotope
open Fibers.Sums

variable {ι κ : Type} {d n : ℕ}

/-- Span of the generators, before changing coordinates. -/
def space (v : ι → Vec d) := Submodule.span ℝ (range v)
def rank (v : ι → Vec d) := finrank ℝ (space v)

theorem mem_space (v : ι → Vec d) (i : ι) : v i ∈ space v :=
  Submodule.subset_span (mem_range_self i)

theorem space_le {v : ι → Vec d} {P : Submodule ℝ (Vec d)} :
    space v ≤ P ↔ ∀ i, v i ∈ P :=
  Submodule.span_le.trans range_subset_iff

theorem space_map (v : ι → Vec d) (A : Vec d →ₗ[ℝ] Vec n) :
    space (A ∘ v) = (space v).map A := by
  rw [space, space, Submodule.map_span, range_comp]

theorem space_sum (v : ι → Vec d) (w : κ → Vec d) :
    space (Sum.elim v w) = space v ⊔ space w := by
  apply le_antisymm
  · rw [space_le]
    rintro (i|j)
    · exact Submodule.mem_sup_left (mem_space v i)
    · exact Submodule.mem_sup_right (mem_space w j)
  · exact sup_le (space_le.mpr fun i => mem_space (Sum.elim v w) (.inl i))
      (space_le.mpr fun j => mem_space (Sum.elim v w) (.inr j))

theorem space_equiv (v : ι → Vec d) (e : κ ≃ ι) : space (v ∘ e) = space v := by
  rw [space, space, range_comp, e.surjective.range_eq, image_univ]

theorem dim_formula {v : ι → Vec d} {w : κ → Vec d} (h : space v ⊔ space w = ⊤) :
    d + finrank ℝ ↥(space v ⊓ space w) = rank v + rank w := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (space v) (space w)
  rw [h, finrank_top] at he
  rw [rank, rank]
  simpa only [Vec, finrank_pi, Fintype.card_fin] using he

theorem full_rank {v : ι → Vec d} (h : space v = ⊤) : rank v = d := by
  rw [rank, h, finrank_top]
  simp [Vec]

theorem rank_le (v : ι → Vec d) : rank v ≤ d := by
  rw [rank]
  simpa [Vec] using (space v).finrank_le

/-- Coordinates in the intrinsic span of a family, with its inclusion back into
the original space. -/
theorem chart (v : ι → Vec d) {r : ℕ} (hr : rank v = r) :
    ∃ (a : ι → Vec r) (A : Vec r →ₗ[ℝ] Vec d), space a = ⊤ ∧
      Function.Injective A ∧ LinearMap.range A = space v ∧ A ∘ a = v := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show finrank ℝ (Vec r) = finrank ℝ (space v) by rw [← hr, rank]; simp [Vec])
  let A := (space v).subtype.comp e.toLinearMap
  let a := fun i => e.symm ⟨v i,mem_space v i⟩
  have ha : A ∘ a = v := by funext i; simp [A,a]
  have hi : Function.Injective A := Subtype.val_injective.comp e.injective
  have he : LinearMap.range A = space v := by
    unfold A
    rw [LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  refine ⟨a,A,?_,hi,he,ha⟩
  apply Submodule.map_injective_of_injective hi
  rw [← space_map, ha, Submodule.map_top, he]

variable [Fintype ι] [Fintype κ]

theorem rank_card (v : ι → Vec d) : rank v ≤ Fintype.card ι :=
  finrank_range_le_card v

/-- Minkowski sum of the segments with endpoints ±vᵢ. -/
def zone (v : ι → Vec d) : Set (Vec d) :=
  {z | ∃ t : ι → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • v i = z}

theorem zone_body {v : ι → Vec d} (h : space v = ⊤) : Body (zone v) := by
  let C : Set (ι → ℝ) := univ.pi fun _ => Icc (-1:ℝ) 1
  have hc : Body C := by
    refine ⟨isCompact_univ_pi (fun _ => isCompact_Icc), ?_, ?_⟩
    · intro x hx y hy a b ha hb hab i hi
      exact convex_Icc _ _ (hx i hi) (hy i hi) ha hb hab
    · refine ⟨0, ?_⟩
      unfold C
      rw [interior_pi_set Set.finite_univ]
      exact mem_univ_pi.mpr fun i => by simp [interior_Icc]
  have he : zone v = Fintype.linearCombination ℝ v '' C := by
    ext z
    simp only [zone, mem_ofPred_eq, C, mem_image, mem_univ_pi, abs_le, mem_Icc,
      Fintype.linearCombination_apply]
  rw [he]
  apply body_quotient hc
  rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]

theorem zone_symm (v : ι → Vec d) : Fibers.Symmetric (zone v) := by
  have hn : ∀ x ∈ zone v, -x ∈ zone v := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨-t,fun i => by simpa using ht i,by simp [Finset.sum_neg_distrib]⟩
  exact fun z => ⟨hn z,fun hz => neg_neg z ▸ hn _ hz⟩

theorem zone_map (v : ι → Vec d) (A : Vec d →ₗ[ℝ] Vec n) :
    zone (A ∘ v) = A '' zone v := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,by simp [map_sum]⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp [map_sum]⟩

theorem zone_equiv (v : ι → Vec d) (e : κ ≃ ι) : zone (v ∘ e) = zone v := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t ∘ e.symm,fun i => ht _,?_⟩
    rw [← e.sum_comp]
    simp
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t ∘ e,fun i => ht _,e.sum_comp (fun i => t i • v i)⟩

theorem zone_sum (v : ι → Vec d) (w : κ → Vec d) :
    zone (Sum.elim v w) = zone v + zone w := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [Fintype.sum_sum_type]
    exact ⟨_,⟨fun i => t (.inl i),fun i => ht _,rfl⟩,
      _,⟨fun j => t (.inr j),fun j => ht _,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨Sum.elim t u,?_,by simp [Fintype.sum_sum_type]⟩
    rintro (i | j)
    · exact ht i
    · exact hu j

def addGen (v : ι → Vec d) (u : Vec d) : Option ι → Vec d
  | none => u
  | some i => v i

omit [Fintype ι] in
theorem space_addGen (v : ι → Vec d) (u : Vec d) :
    space (addGen v u) = space v ⊔ Submodule.span ℝ {u} := by
  apply le_antisymm
  · rw [space_le]
    rintro (_|i)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    · exact Submodule.mem_sup_left (mem_space v i)
  exact sup_le (space_le.mpr fun i => mem_space (addGen v u) (some i))
    (Submodule.span_le.mpr (singleton_subset_iff.mpr (mem_space (addGen v u) none)))

omit [Fintype ι] in
theorem addGen_full {v : ι → Vec d} (h : space v = ⊤) (u : Vec d) :
    space (addGen v u) = ⊤ := by rw [space_addGen, h, top_sup_eq]

theorem zone_addGen (v : ι → Vec d) (u : Vec d) {a : ℝ} (ha : 0 < a) :
    zone (addGen v (a • u)) = segmentAdd (zone v) u a := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨_,⟨fun i => t (some i),fun i => ht _,rfl⟩, t none * a, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_left ha.le (ht _)
    · simp [Fintype.sum_option, addGen, add_comm, mul_smul]
  · rintro ⟨_,⟨t,ht,rfl⟩,s,hs,rfl⟩
    refine ⟨fun i => i.elim (s/a) t,?_,?_⟩
    · rintro (_|i)
      · change |s/a| ≤ 1
        rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
      · exact ht i
    simp [Fintype.sum_option, addGen, add_comm, smul_smul, div_mul_cancel₀ _ ha.ne']

end Fibers.Zonotope
