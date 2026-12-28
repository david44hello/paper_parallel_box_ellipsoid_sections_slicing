-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesBox
public import Fibers.EdgesFrame
@[expose] public section

noncomputable section
open NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def fiber (K : Set (X × E)) (x : X) := {y | (x,y) ∈ K}

def base (K : Set (X × E)) := interior (Prod.fst '' K)

variable {K : Set (X × E)}

theorem base_convex (hk : Convex ℝ K) : Convex ℝ (base K) :=
  (hk.linear_image (LinearMap.fst ℝ X E)).interior

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ X] in
theorem base_nonempty (hi : (interior K).Nonempty) : (base K).Nonempty :=
  (hi.image Prod.fst).mono (isOpenMap_fst.image_interior_subset _)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℝ X] in
theorem fiber_nonempty {x : X} (hx : x ∈ base K) : (fiber K x).Nonempty := by
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := interior_subset hx
  exact ⟨y, hy⟩

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ X] in
theorem fiber_compact (hk : IsCompact K) (x : X) : IsCompact (fiber K x) := by
  have hc : IsClosed (fiber K x) :=
    hk.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact (hk.image continuous_snd).of_isClosed_subset hc (fun y hy => ⟨(x,y), hy, rfl⟩)

theorem fiber_convex (hk : Convex ℝ K) (x : X) : Convex ℝ (fiber K x) := by
  intro y hy z hz a b ha hb hab
  have h := hk (show (x,y) ∈ K from hy) (show (x,z) ∈ K from hz) ha hb hab
  change (a • x + b • x, a • y + b • z) ∈ K at h
  rwa [← add_smul, hab, one_smul] at h

/-- Interpolate from an interior point to a point over a base point just past x. -/
theorem interior_fiber {x : X} (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hx : x ∈ base K) : (interior (fiber K x)).Nonempty := by
  obtain ⟨⟨z, y⟩, hz⟩ := hi
  let l (t : ℝ) := (1 + t) • x - t • z
  have ht : Tendsto l (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous l := by unfold l; fun_prop
    simpa [l] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hevent : ∀ᶠ t in 𝓝[>] (0:ℝ), l t ∈ Prod.fst '' K := ht (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t, ht0, ⟨⟨u, w⟩, hw, he⟩⟩ := (hp.and hevent).exists
  change 0 < t at ht0
  change u = l t at he
  subst u
  let a := t / (1+t)
  let b := (1+t)⁻¹
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hcomb : a • z + b • l t = x := by
    have heq : b * t = a := by simp [a, b, div_eq_mul_inv, mul_comm]
    have heq' : b * (1+t) = 1 := inv_mul_cancel₀ (by positivity)
    rw [show l t = (1+t) • x - t • z from rfl, smul_sub, smul_smul, smul_smul,
      heq, heq', one_smul]
    abel
  have hmem : a • (z,y) + b • (l t,w) ∈ interior K :=
    hk.openSegment_interior_self_subset_interior hz hw
      ⟨a, b, by unfold a; positivity, by unfold b; positivity, hab, rfl⟩
  change (a • z + b • l t, a • y + b • w) ∈ interior K at hmem
  rw [hcomb] at hmem
  exact ⟨a • y + b • w, preimage_interior_subset_interior_preimage
    (continuous_const.prodMk continuous_id) hmem⟩

variable [FiniteDimensional ℝ E]

/-- Convexity of the total body gives concavity of every support function. -/
theorem concave_support (hk : Convex ℝ K) (hK : IsCompact K) (v : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ (base K) (fun x => support (fiber K x) v) := by
  refine ⟨base_convex hk, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨z, hz, ez⟩ := (support_max (fiber_compact hK x) (fiber_nonempty hx) v).1
  obtain ⟨w, hw, ew⟩ := (support_max (fiber_compact hK y) (fiber_nonempty hy) v).1
  have hmem : a • z + b • w ∈ fiber K (a • x + b • y) :=
    hk (show (x,z) ∈ K from hz) (show (y,w) ∈ K from hw) ha hb hab
  have h := (support_max (fiber_compact hK _) ⟨_, hmem⟩ v).2 (mem_image_of_mem _ hmem)
  rwa [map_add, map_smul, map_smul, ez, ew] at h

theorem concave_halfWidth (hk : Convex ℝ K) (hK : IsCompact K) (v : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ (base K) (fun x => halfWidth (fiber K x) v) :=
  ((concave_support hk hK v).add (concave_support hk hK (-v))).smul (by norm_num : (0:ℝ) ≤ 2⁻¹)

/-- All centers lie in the second projection and all generators in its difference set. -/
def frameBound (ι : Type*) (K : Set (X × E)) : Set (ι → E) :=
  {a | ∀ i, a i ∈ (fun p : E × E => p.1 - p.2) ''
    ((Prod.snd '' K) ×ˢ (Prod.snd '' K))}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [InnerProductSpace ℝ X] [Fintype ι] in
theorem frameBound_compact (hK : IsCompact K) : IsCompact (frameBound ι K) := by
  have hp := hK.image continuous_snd
  exact isCompact_pi_infinite fun _ => (hp.prod hp).image (continuous_fst.sub continuous_snd)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ X] [NormedAddCommGroup X] in
theorem frame_bound {x : X} {a : ι → E} {c : E} (he : fiber K x = box c a) :
    (c, a) ∈ (Prod.snd '' K) ×ˢ frameBound ι K := by
  have h (y : E) (hy : y ∈ box c a) : y ∈ Prod.snd '' K :=
    ⟨(x,y), show y ∈ fiber K x from he.symm ▸ hy, rfl⟩
  have h0 := h c (center_mem _ _)
  refine ⟨h0, fun i => ⟨(c + a i, c), ⟨h _ (tip_mem _ _ _), h0⟩, ?_⟩⟩
  exact add_sub_cancel_left _ _

/-- The generators in this dense hypothesis can even be dependent. -/
def DenseBoxes (ι : Type*) [Fintype ι] (K : Set (X × E)) : Prop :=
  base K ⊆ closure {x | x ∈ base K ∧ ∃ (c : E) (a : ι → E), fiber K x = box c a}

variable [FiniteDimensional ℝ X]

/-- Take one subsequence of centers and generators. All support values pass to the
limit on this same subsequence, which identifies the entire limiting fiber. -/
theorem box_at (hk : Convex ℝ K) (hK : IsCompact K) (hd : DenseBoxes ι K)
    {x : X} (hx : x ∈ base K) : ∃ (c : E) (a : ι → E), fiber K x = box c a := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp (hd hx)
  choose c a hca using fun n => (hu n).2
  obtain ⟨⟨z, b⟩, _, φ, hφ, hlim⟩ :=
    ((hK.image continuous_snd).prod (frameBound_compact (ι := ι) hK)).tendsto_subseq
      (x := fun n => (c n, a n)) (fun n => frame_bound (hca n))
  refine ⟨z, b, eq_box_of_support (fiber_compact hK x) (fiber_nonempty hx) (fiber_convex hk x) ?_⟩
  intro v
  have hc := ((concave_support hk hK v).continuousOn isOpen_interior).continuousAt
    (isOpen_interior.mem_nhds hx)
  have h₁ : Tendsto (fun n => v (c (φ n))) atTop (𝓝 (v z)) :=
    v.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hlim)
  have h₂ : Tendsto (fun n => width (a (φ n)) v) atTop (𝓝 (width b v)) :=
    (width_continuous v).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hlim)
  apply tendsto_nhds_unique (hc.tendsto.comp (hux.comp hφ.tendsto_atTop))
  apply (h₁.add h₂).congr'
  exact Eventually.of_forall fun n => by
    change v (c (φ n)) + width (a (φ n)) v = support (fiber K (u (φ n))) v
    rw [hca, support_box]

theorem basis_at (hk : Convex ℝ K) (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hd : DenseBoxes ι K) (hcard : Fintype.card ι = finrank ℝ E)
    {x : X} (hx : x ∈ base K) : ∃ (c : E) (b : Basis ι ℝ E), fiber K x = box c b := by
  obtain ⟨c, a, he⟩ := box_at hk hK hd hx
  have h := interior_fiber hk hi hx
  rw [he] at h
  exact ⟨c, basisOfTopLeSpanOfCardEqFinrank a (box_span h) hcard, by simpa using he⟩

theorem body_frame (hk : Convex ℝ K) (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hd : DenseBoxes ι K) (hcard : Fintype.card ι = finrank ℝ E)
    (x : X) (hx : x ∈ base K) :
    ∃ b : Basis ι ℝ E, (b : ι → E) ∈ frameBound ι K ∧ halfWidth (fiber K x) = width b := by
  obtain ⟨c, b, he⟩ := basis_at hk hK hi hd hcard hx
  exact ⟨b, (frame_bound he).2, by rw [he, halfWidth_box]⟩

end Fibers.Edges
