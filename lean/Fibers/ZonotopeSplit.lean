-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeGood

@[expose] public section
noncomputable section
open Set Module
open scoped Classical Pointwise
namespace Fibers.Zonotope
open Fibers.Sums

variable {ι : Type} {d n : ℕ}

theorem cube_body (d : ℕ) : Body (cube d) := by
  rw [cube_pi]
  refine ⟨isCompact_univ_pi (fun _ => isCompact_Icc), ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i hi
    exact convex_Icc _ _ (hx i hi) (hy i hi) ha hb hab
  refine ⟨0, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  exact mem_univ_pi.mpr fun i => by simp [interior_Icc]

def ray (x : Vec n) : Vec 1 →ₗ[ℝ] Vec n := (LinearMap.proj 0).smulRight x

def pair (x y : Vec n) : Vec 2 →ₗ[ℝ] Vec n :=
  (LinearMap.proj 0).smulRight x + (LinearMap.proj 1).smulRight y

theorem pair_apply (x y : Vec n) (p : Vec 2) : pair x y p = p 0 • x + p 1 • y := rfl

theorem add_ray (S : Set (Vec n)) (x : Vec n) :
    S + (ray x '' cube 1) = segmentAdd S x 1 := by
  ext z
  constructor
  · rintro ⟨y,hy,_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨y,hy,t 0,ht _,rfl⟩
  · rintro ⟨y,hy,a,ha,rfl⟩
    exact ⟨y,hy,_,⟨fun _ => a,fun _ => ha,rfl⟩,rfl⟩

theorem add_pair (S : Set (Vec n)) (x y : Vec n) :
    S + (pair x y '' cube 2) = segmentAdd (segmentAdd S x 1) y 1 := by
  ext z
  constructor
  · rintro ⟨p,hp,_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,t 0,ht _,rfl⟩,t 1,ht _,(add_assoc _ _ _).symm⟩
  · rintro ⟨_,⟨p,hp,a,ha,rfl⟩,b,hb,rfl⟩
    refine ⟨p,hp,_,⟨![a,b],?_,rfl⟩,(add_assoc p (a • x) (b • y)).symm⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb

theorem zone_step [Fintype ι] (v : ι → Vec n) (u : Vec n) :
    zone (addGen v u) = segmentAdd (zone v) u 1 := by
  simpa only [one_smul] using zone_addGen v u one_pos

variable {E : Vec d →ₗ[ℝ] Vec (d+1)} {v : ι → Vec d} {x : Vec d} {u w : Vec (d+1)}

theorem codim_one (hE : Function.Injective E) {P : Submodule ℝ (Vec (d+1))}
    (hle : LinearMap.range E ≤ P) (hu : u ∉ LinearMap.range E) (hp : u ∈ P) : P = ⊤ := by
  have hl : LinearMap.range E < P := lt_of_le_not_ge hle fun h => hu (h hp)
  have hi := Submodule.finrank_lt_finrank_of_lt hl
  rw [LinearMap.finrank_range_of_inj hE] at hi
  apply Submodule.eq_top_of_finrank_eq
  have hq := P.finrank_le
  simp only [Vec, finrank_pi, Fintype.card_fin] at hi hq ⊢
  omega

/-- With the untouched family spanning the old space, use the common direction
x in that space and the two weighted coefficients in the new plane. -/
theorem split_spanning [Fintype ι] (plane : PlaneClaim) (hd : 0 < d)
    (hE : Function.Injective E) (hx : x ≠ 0) (hu : u ∉ LinearMap.range E)
    (he : u+w = E x) (hv : space v = ⊤)
    (ho : ∀ r : ℝ, 0 < r → Sharp (segmentAdd (zone v) x r))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Sharp (zone (addGen (addGen (E ∘ v) (a • u)) (b • w))) := by
  cases d with
  | zero => omega
  | succ n =>
    let B := pair (a • u) (b • w)
    let t : Vec 2 := ![a⁻¹,b⁻¹]
    have ht : t ≠ 0 := by
      intro h
      have hh : a⁻¹ = 0 := congrFun h 0
      exact (inv_ne_zero ha.ne') hh
    have ht' : B t = E x := by
      rw [show B = pair _ _ from rfl,pair_apply]
      change a⁻¹ • a • u + b⁻¹ • b • w = _
      rwa [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne']
    have hu' : u ∈ LinearMap.range B := by
      refine ⟨![a⁻¹,0],?_⟩
      change a⁻¹ • a • u + (0:ℝ) • b • w = u
      rw [inv_smul_smul₀ ha.ne',zero_smul,add_zero]
    have hq : Function.Surjective (E.coprod B) :=
      join_range (codim_one hE le_sup_left hu (Submodule.mem_sup_right hu'))
    have hl : E.coprod B (x,0) = E.coprod B (0,t) := by simp [ht']
    obtain ⟨r,s,hr,hs,h⟩ := line_tests (m := n) (n := 1) rfl _ hq hx ht hl
      ⟨zone_body hv, zone_symm v⟩ ⟨cube_body 2, cube_symm 2⟩
    have hz := h (ho _ hr) (sharp_two plane (segmentAdd_body (cube_body 2) t hs.le)
      (segmentAdd_symm (cube_symm 2) t s))
    rw [join_image, ← zone_map, show B = pair _ _ from rfl, add_pair] at hz
    rw [zone_step,zone_step]
    exact hz

/-- If x splits off, modify the embedding only in its coordinate. The new
product has the entire old zonotope as one factor and one segment as the
other, so no converse assertion about arbitrary product factors is needed. -/
theorem split_complement [Fintype ι] (hE : Function.Injective E)
    (hu : u ∉ LinearMap.range E) (he : u+w = E x) (hx : x ∉ space v)
    {a b : ℝ} (hb : 0 < b) (hv : space (addGen v (a • x)) = ⊤)
    (ho : Sharp (zone (addGen v (a • x)))) :
    Sharp (zone (addGen (addGen (E ∘ v) (a • u)) (b • w))) := by
  have hn : (space v).mkQ x ≠ 0 := by
    rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one ℝ hn
  let f := g.comp (space v).mkQ
  have hf (i : ι) : f (v i) = 0 := by
    have h0 : (space v).mkQ (v i) = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact mem_space v i
    simp [f,h0]
  let A := E - f.smulRight w
  have hA (z : Vec d) : A z = E z - f z • w := rfl
  have hAx : A x = u := by
    rw [hA,show f x = 1 from hg,one_smul,← he,add_sub_cancel_right]
  let B := ray (b • w)
  have hw : w ∈ LinearMap.range B := by
    refine ⟨fun _ => b⁻¹,?_⟩
    exact inv_smul_smul₀ hb.ne' w
  have hq : Function.Surjective (A.coprod B) := by
    apply join_range
    refine codim_one hE ?_ hu (Submodule.mem_sup_left (show u ∈ LinearMap.range A from ⟨x,hAx⟩))
    rintro _ ⟨z,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩,_,Submodule.smul_mem _ (f z) hw,
      by rw [hA,sub_add_cancel]⟩
  have hz := sharp_direct (zone_body hv) (zone_symm _) (cube_body 1) (cube_symm 1)
    rfl (A.coprod B) hq ho (sharp_one (cube_body 1) (cube_symm 1))
  have hmap : A ∘ addGen v (a • x) = addGen (E ∘ v) (a • u) := by
    funext i
    cases i with
    | none => simp [addGen,hAx]
    | some i => simp [addGen,hA,hf]
  rw [join_image,← zone_map,hmap,show B = ray _ from rfl,add_ray] at hz
  rw [zone_step]
  exact hz

theorem split_full (hE : Function.Injective E) (hu : u ∉ LinearMap.range E)
    (he : u+w = E x) (hv : space (addGen v x) = ⊤) :
    space (addGen (addGen (E ∘ v) u) w) = ⊤ := by
  let y := addGen (addGen (E ∘ v) u) w
  have hu' : u ∈ space y := mem_space y (some none)
  have hw' : w ∈ space y := mem_space y none
  have hs : space (addGen v x) ≤ (space y).comap E := by
    apply space_le.mpr
    rintro (_|i)
    · change E x ∈ space y
      rw [← he]
      exact Submodule.add_mem _ hu' hw'
    exact mem_space y (some (some i))
  rw [hv] at hs
  exact codim_one hE (by rintro _ ⟨z,rfl⟩; exact hs (show z ∈ (⊤ : Submodule ℝ (Vec d)) from trivial)) hu hu'

variable [Fintype ι]

/-- Replace x by two out-of-space vectors summing to its image.
The untouched slots may or may not span, and may be empty. -/
theorem Good.split (h : Good (addGen v x)) (plane : PlaneClaim)
    (hE : Function.Injective E) (hx : x ≠ 0) (hu : u ∉ LinearMap.range E)
    (he : u+w = E x) : Good (addGen (addGen (E ∘ v) u) w) := by
  refine ⟨split_full hE hu he h.full, fun c hc => ?_⟩
  let a := c (some none)
  let b := c none
  let t := fun i => c (some (some i))
  have ha : 0 < a := hc _
  have hb : 0 < b := hc _
  have ht (i) : 0 < t i := hc _
  have ho (r : ℝ) (hr : 0 < r) :
      space (addGen (scale v t) (r • x)) = ⊤ ∧
        Sharp (zone (addGen (scale v t) (r • x))) := by
    let q : Option ι → ℝ := fun i => i.elim r t
    have hq (i) : 0 < q i := by cases i; exact hr; exact ht _
    have hp := (space_scale (addGen v x) hq).trans h.full
    have hh := h.lengths q hq
    rw [scale_addGen] at hp hh
    exact ⟨hp,hh⟩
  rw [scale_addGen,scale_addGen,scale_map]
  change Sharp (zone (addGen (addGen (E ∘ scale v t) (a • u)) (b • w)))
  by_cases hv : x ∈ space v
  · have hf := h.full
    rw [space_addGen, sup_eq_left.mpr (Submodule.span_le.mpr (singleton_subset_iff.mpr hv))] at hf
    have hd : 0 < d := by
      by_contra! h0
      have heq : d = 0 := by omega
      subst d
      exact hx (Subsingleton.elim _ _)
    apply split_spanning plane hd hE hx hu he ((space_scale v ht).trans hf) _ ha hb
    intro r hr
    rw [← zone_addGen _ _ hr]
    exact (ho _ hr).2
  exact split_complement hE hu he (by rwa [space_scale v ht]) hb (ho _ ha).1 (ho _ ha).2

theorem Good.split_at (h : Good v) (plane : PlaneClaim) (i : ι)
    (hE : Function.Injective E) (hx : v i ≠ 0) (hu : u ∉ LinearMap.range E)
    (he : u+w = E (v i)) : Good (addGen (addGen (E ∘ erase v i) u) w) := by
  have hi := h.reindex (Equiv.optionSubtypeNe i)
  have heq : v ∘ Equiv.optionSubtypeNe i = addGen (erase v i) (v i) := by
    funext j
    cases j <;> rfl
  rw [heq] at hi
  exact hi.split plane hE hx hu he

end Fibers.Zonotope
