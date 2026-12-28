-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesBounds
@[expose] public section

/-!
# Common edge directions

The entry point is `Fibers.Edges.common_edges`. Use `ι := Fin (finrank ℝ E)`
for an intrinsic choice of the edge index. `DenseBoxes` uses centered cube
images, so independence on the dense set is unnecessary.

* `EdgesBox` and `EdgesBody` pass support values to limits of frames and prove
  full dimension on the interior of the projection.
* `EdgesFrame` uses the symmetrized support to match signed permutations and
  recover local half-edges by finitely many fixed probes.
* `EdgesVariation` compares two touching minorants at a kink, proves that
  the unit directions have zero derivative almost everywhere, and integrates.
* `EdgesBounds` also proves the uniform Hausdorff and support estimates
  directly by interpolation. The limit argument needs only pointwise continuity.
-/

noncomputable section
open NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem width_positive (b d : Basis ι ℝ E) (i : ι) : 0 < width d (b.coord i) := by
  have h : ∃ j, b.coord i (d j) ≠ 0 := by
    by_contra! h
    have hz : b.coord i = 0 := d.ext fun j => h j
    have h1 := width_coord b i
    simp [hz, width] at h1
  obtain ⟨j, hj⟩ := h
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩

omit [FiniteDimensional ℝ E] in
theorem width_aligned (b d : Basis ι ℝ E) (h : Aligned b (width d)) :
    width d = width (fun i => width d (b.coord i) • b i) := by
  obtain ⟨p, hp⟩ := matching b d h (width_positive b d)
  funext v
  unfold width
  rw [← Equiv.sum_comp p (fun j => |v (d j)|)]
  apply Finset.sum_congr rfl
  intro i _
  have hl := congrArg (fun y => |v y|) (hp i).1
  change |v (d (p i))| = |v (width d (b.coord i) • b i)|
  refine hl.trans ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    (hp i).2, abs_of_pos (width_positive b d i)]

def centerCoord (A : Set E) (v : E →ₗ[ℝ] ℝ) : ℝ := (support A v - support A (-v)) / 2

omit [FiniteDimensional ℝ E] in
theorem centerCoord_box (c : E) (a : ι → E) (v : E →ₗ[ℝ] ℝ) :
    centerCoord (box c a) v = v c := by
  rw [centerCoord, support_box, support_box, LinearMap.neg_apply, width_neg]
  ring

/-- The aligned box has exactly the desired coordinates, including its center. -/
theorem coordinates (b d : Basis ι ℝ E) (z : E) (h : Aligned b (width d)) :
    box z d = {y | ∃ s : ι → ℝ, (∀ i, |s i| ≤ 1) ∧
      ∑ i, (centerCoord (box z d) (b.coord i) + s i * halfWidth (box z d) (b.coord i)) • b i = y} := by
  have he : box z d = box z (fun i => width d (b.coord i) • b i) := by
    refine eq_box_of_support (box_compact z d) ⟨z, center_mem _ _⟩ (box_convex z d) ?_
    intro v
    rw [support_box]
    exact congrArg (v z + ·) (congrFun (width_aligned b d h) v)
  ext y
  conv_lhs => rw [he, mem_box]
  simp only [mem_ofPred_eq, centerCoord_box, halfWidth_box, add_smul, Finset.sum_add_distrib,
    Basis.coord_apply, Basis.sum_repr, smul_smul]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {K : Set (X × E)}

/-- Common edge directions (Section 4, Lemma on common edge directions).
The dense hypothesis needs only a cube image with the right number of generators.
The base is the interior of the first projection. -/
theorem common_edges (hk : Convex ℝ K) (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hd : DenseBoxes ι K) (hcard : Fintype.card ι = finrank ℝ E) :
    ∃ (b : Basis ι ℝ E) (c f : ι → X → ℝ),
      (∀ x ∈ base K, fiber K x = {y | ∃ s : ι → ℝ, (∀ i, |s i| ≤ 1) ∧
        ∑ i, (c i x + s i * f i x) • b i = y}) ∧
      (∀ i x, x ∈ base K → 0 < f i x) ∧
      (∀ i, ConcaveOn ℝ (base K) (fun x => f i x + c i x)) ∧
      (∀ i, ConcaveOn ℝ (base K) (fun x => f i x - c i x)) := by
  obtain ⟨x₀, hx₀⟩ := base_nonempty hi
  obtain ⟨b, _, he⟩ := body_frame hk hK hi hd hcard x₀ hx₀
  have hfix := fixed_directions (W := fun x => halfWidth (fiber K x)) isOpen_interior
    (base_convex hk) (concave_halfWidth hk hK) (frameBound_compact hK)
    (body_frame hk hK hi hd hcard) b hx₀ he
  refine ⟨b, fun i x => centerCoord (fiber K x) (b.coord i),
    fun i x => halfWidth (fiber K x) (b.coord i), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, d, hz⟩ := basis_at hk hK hi hd hcard hx
    have h := hfix x hx
    rw [hz, halfWidth_box] at h
    dsimp only
    rw [hz]
    exact coordinates b d z h
  · intro i x hx
    obtain ⟨d, _, h⟩ := body_frame hk hK hi hd hcard x hx
    dsimp only
    rw [h]
    exact width_positive b d i
  · intro i
    refine (concave_support hk hK (b.coord i)).congr ?_
    intro x _
    dsimp [halfWidth, centerCoord]
    ring
  · intro i
    refine (concave_support hk hK (-b.coord i)).congr ?_
    intro x _
    dsimp [halfWidth, centerCoord]
    ring

end Fibers.Edges
