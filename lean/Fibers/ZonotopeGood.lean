-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeDirections

@[expose] public section
noncomputable section
open Set Module
open scoped Classical Pointwise
namespace Fibers.Zonotope
open Fibers.Sums

variable {ι κ : Type} {m n d : ℕ}

def scale (v : ι → Vec d) (c : ι → ℝ) (i : ι) := c i • v i

theorem space_scale (v : ι → Vec d) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    space (scale v c) = space v := by
  refine le_antisymm (space_le.mpr fun i => Submodule.smul_mem _ _ (mem_space v i))
    (space_le.mpr fun i => ?_)
  have he := Submodule.smul_mem (space (scale v c)) (c i)⁻¹ (mem_space (scale v c) i)
  simpa only [scale,inv_smul_smul₀ (hc i).ne'] using he

theorem scale_addGen (v : ι → Vec d) (x : Vec d) (c : Option ι → ℝ) :
    scale (addGen v x) c = addGen (scale v (c ∘ some)) (c none • x) := by
  funext i
  cases i <;> rfl

theorem scale_map (v : ι → Vec d) (A : Vec d →ₗ[ℝ] Vec n) (c : ι → ℝ) :
    scale (A ∘ v) c = A ∘ scale v c := by
  funext i
  simp [scale]

variable [Fintype ι] [Fintype κ] {v : ι → Vec d}

/-- The invariant of the constructive operations in Section 7. -/
structure Good (v : ι → Vec d) : Prop where
  full : space v = ⊤
  lengths : ∀ c : ι → ℝ, (∀ i, 0 < c i) → Sharp (zone (scale v c))

namespace Good

theorem sharp (h : Good v) : Sharp (zone v) := by
  simpa [show scale v (fun _ => 1) = v by funext i; simp [scale]] using
    h.lengths (fun _ => 1) (fun _ => one_pos)

theorem segment (x : Vec 1) (hx : x ≠ 0) : Good (fun _ : Unit => x) := by
  have he : space (fun _ : Unit => x) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [space, Set.range_const, finrank_span_singleton hx]
    simp [Vec]
  refine ⟨he,fun c hc => sharp_one (zone_body ?_) (zone_symm _)⟩
  rw [space_scale _ hc, he]

theorem reindex (h : Good v) (e : κ ≃ ι) : Good (v ∘ e) := by
  refine ⟨(space_equiv v e).trans h.full, fun c hc => ?_⟩
  have he : scale (v ∘ e) c = scale v (c ∘ e.symm) ∘ e := by funext i; simp [scale]
  rw [he, zone_equiv]
  exact h.lengths _ fun i => hc _

theorem change (h : Good v) (A : Vec d ≃ₗ[ℝ] Vec n) : Good (A ∘ v) := by
  change Good (A.toLinearMap ∘ v)
  refine ⟨?_, fun c hc => ?_⟩
  · rw [space_map, h.full, Submodule.map_top, LinearEquiv.range]
  rw [scale_map, zone_map]
  exact (sharp_image_iff A (zone_body ((space_scale v hc).trans h.full))
    (zone_symm _)).mpr (h.lengths c hc)

/-- Direct sum in arbitrary complementary coordinates. -/
theorem direct {a : ι → Vec m} {b : κ → Vec n} (ha : Good a) (hb : Good b)
    (A : Vec m →ₗ[ℝ] Vec d) (B : Vec n →ₗ[ℝ] Vec d) (hd : d = m+n)
    (hr : LinearMap.range A ⊔ LinearMap.range B = ⊤) :
    Good (Sum.elim (A ∘ a) (B ∘ b)) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [space_sum,space_map,space_map,ha.full,hb.full,Submodule.map_top,Submodule.map_top,hr]
  let l := c ∘ Sum.inl
  let r := c ∘ Sum.inr
  have hl (i) : 0 < l i := hc _
  have ht (i) : 0 < r i := hc _
  have he : scale (Sum.elim (A ∘ a) (B ∘ b)) c =
      Sum.elim (scale (A ∘ a) l) (scale (B ∘ b) r) := by funext i; cases i <;> rfl
  rw [he, zone_sum, scale_map, scale_map, zone_map, zone_map, ← join_image]
  exact sharp_direct (zone_body ((space_scale a hl).trans ha.full)) (zone_symm _)
    (zone_body ((space_scale b ht).trans hb.full)) (zone_symm _) hd _ (join_range hr)
    (ha.lengths l hl) (hb.lengths r ht)

/-- An additional slot in an existing direction can have either orientation. -/
theorem parallel (h : Good v) (i : ι) (r : ℝ) : Good (addGen v (r • v i)) := by
  refine ⟨addGen_full h.full _, fun c hc => ?_⟩
  let b := c ∘ some
  let t := c none * r / b i
  have hb (j) : 0 < b j := hc _
  let b' := Function.update b i ((1+|t|)*b i)
  have hb' (j) : 0 < b' j := by
    by_cases hji : j = i
    · subst j
      rw [show b' i = _ from Function.update_self ..]
      exact mul_pos (by positivity) (hb _)
    simp [b', hji, hb j]
  have he : c none • r • v i = t • scale v b i := by
    unfold scale t
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ (hb i).ne']
  have hz : zone (scale (addGen v (r • v i)) c) = zone (scale v b') := by
    rw [scale_addGen,he]
    let e := (Equiv.optionSubtypeNe i).optionCongr
    rw [← zone_equiv _ e, zone_erase (scale v b') i]
    have hl : addGen (scale v (c ∘ some)) (t • scale v b i) ∘ e =
        addGen (addGen (erase (scale v b) i) (scale v b i)) (t • scale v b i) := by
      funext j
      rcases j with _|(_|j) <;> rfl
    have hu : erase (scale v b') i = erase (scale v b) i := by
      funext j
      simp [erase,scale,b',j.property]
    have hi : scale v b' i = (1+|t|) • scale v b i := by
      simp [scale,b',smul_smul]
    rw [hl, zone_parallel, hu, hi]
  rw [hz]
  exact h.lengths _ hb'

end Good
end Fibers.Zonotope
