-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeReduction

@[expose] public section
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.Zonotope
open Fibers.Sums

theorem sharp_box {d : ℕ} {K : Set (Vec d)} (h : CenteredBox K) : Sharp K :=
  ⟨(G_centeredBox h).ge, fun _ => h, G_centeredBox⟩

theorem sharp_zero {K : Set (Vec 0)} (hk : Body K) : Sharp K := by
  apply sharp_box
  refine ⟨LinearEquiv.refl _ _, ?_⟩
  obtain ⟨x,hx⟩ := hk.2.2
  ext y
  constructor
  · intro _
    exact ⟨y,fun i => Fin.elim0 i,rfl⟩
  · intro _
    rw [Subsingleton.elim y x]
    exact interior_subset hx

theorem sharp_one {K : Set (Vec 1)} (hk : Body K) (hs : Fibers.Symmetric K) :
    Sharp K := by
  obtain ⟨x,hx,hm⟩ := hk.1.exists_isMaxOn (hk.2.2.mono interior_subset)
    (show ContinuousOn (fun z : Vec 1 => |z 0|) K by fun_prop)
  let A : Vec 1 →ₗ[ℝ] Vec 1 := (x 0) • LinearMap.id
  apply sharp_box
  apply centeredBox_of_linear_cube hk A
  ext z
  constructor
  · intro hz
    have hl : |z 0| ≤ |x 0| := hm hz
    by_cases h : x 0 = 0
    · have h0 : z 0 = 0 := abs_nonpos_iff.mp (by simpa [h] using hl)
      refine ⟨0,by simp [cube],?_⟩
      ext i
      fin_cases i
      simp [h0]
    refine ⟨fun _ => z 0 / x 0,fun i => ?_,?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr h), one_mul]
      exact hl
    ext i
    fin_cases i
    change x 0 * (z 0 / x 0) = z 0
    field_simp
  · rintro ⟨y,hy,rfl⟩
    have hl := abs_le.mp (hy 0)
    have hi := hk.2.1 hx ((hs x).mp hx) (by linarith : 0 ≤ (1+y 0)/2)
      (by linarith : 0 ≤ (1-y 0)/2) (by ring)
    convert hi using 1
    ext i
    fin_cases i
    simp [A]
    ring

theorem sharp_two (plane : PlaneClaim) {K : Set (Vec 2)} (hk : Body K)
    (hs : Fibers.Symmetric K) : Sharp K := by
  obtain ⟨_,_,hp⟩ := plane
  exact (hp K hk hs).1

/-- A two-slot cut suffices even for an unreduced list. In dimension at least
three the total count forces both ranks to be positive and strictly smaller. -/
theorem few_generated (plane : PlaneClaim) (d : ℕ) :
    ∀ {K : Set (Vec d)} {k : ℕ}, Generated K k → k ≤ d+1 → Sharp K := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro K k ⟨I,fi,v,rfl,hv,rfl⟩ hk
    have hb := zone_body hv
    have hs := zone_symm v
    by_cases hd : d ≤ 2
    · interval_cases d
      · exact sharp_zero hb
      · exact sharp_one hb hs
      · exact sharp_two plane hb hs
    have hcard := rank_card v
    rw [full_rank hv] at hcard
    obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
      (show 2 ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
    let P := fun i => i ∈ A
    have ha : Fintype.card {i // P i} = 2 := (Fintype.card_coe A).trans hA
    have hb' : Fintype.card {i // ¬ P i} = Fintype.card I - 2 := by
      rw [Fintype.card_subtype_compl, ha]
    have hl := rank_card (part v P)
    have hr := rank_card (part v (fun i => ¬P i))
    have hf := dim_formula ((space_partition v P).trans hv)
    obtain ⟨S,T,hS,hT,hl',hr',he⟩ := rank_reduction v P hv
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    simp only [← Nat.card_eq_fintype_card] at ha hb' hS hT hk hcard hl hr
    exact he (ih _ hl' hS (by omega)) (ih _ hr' hT (by omega))

theorem few_generators (plane : PlaneClaim) {ι : Type} [Fintype ι] {d : ℕ}
    (v : ι → Vec d) (hv : space v = ⊤) (hc : Fintype.card ι ≤ d+1) :
    Sharp (zone v) :=
  few_generated plane d (generated hv) hc

end Fibers.Zonotope
