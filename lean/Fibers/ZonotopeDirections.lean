-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ZonotopeFew

@[expose] public section
noncomputable section
open Set Module
open scoped Classical
namespace Fibers.Zonotope
open Fibers.Sums

variable {ι κ : Type} {d : ℕ}

def line (x : Vec d) := Submodule.span ℝ {x}

/-- The nonzero unoriented directions, counted without multiplicity. -/
def directions (v : ι → Vec d) := range (line ∘ v) \ {⊥}

def Reduced (v : ι → Vec d) : Prop := (∀ i, v i ≠ 0) ∧ Function.Injective (line ∘ v)

theorem line_eq {x : Vec d} {c : ℝ} (hc : c ≠ 0) : line (c • x) = line x :=
  Submodule.span_singleton_smul_eq hc.isUnit x

variable [Fintype ι] [Fintype κ]

theorem span_zone (v : ι → Vec d) : Submodule.span ℝ (zone v) = space v := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_space v i)
  · rw [space_le]
    intro i
    apply Submodule.subset_span
    refine ⟨fun j => if i = j then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only; split <;> norm_num
    simp [ite_smul]

theorem zone_zero (v : ι → Vec d) : zone (addGen v 0) = zone v := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨fun i => t (some i),fun i => ht _,by simp [Fintype.sum_option, addGen]⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨fun i => i.elim 0 t, ?_,by simp [Fintype.sum_option,addGen]⟩
    rintro (_|i)
    · simp
    exact ht i

/-- Combine two collinear slots, including opposite signs. -/
theorem zone_parallel (v : ι → Vec d) (x : Vec d) (c : ℝ) :
    zone (addGen (addGen v x) (c • x)) = zone (addGen v ((1+|c|) • x)) := by
  rw [zone_addGen v x (by positivity : (0:ℝ) < 1+|c|)]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨_,⟨fun i => t (some (some i)),fun i => ht _,rfl⟩,
      t (some none) + t none * c, ?_, ?_⟩
    · apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (ht _) (mul_le_of_le_one_left (abs_nonneg _) (ht _))
    · simp only [Fintype.sum_option, addGen, add_smul, mul_smul]
      abel
  · rintro ⟨_,⟨t,ht,rfl⟩,s,hs,rfl⟩
    let a := s / (1+|c|)
    have hc : 0 < 1+|c| := by positivity
    have ha : |a| ≤ 1 := by
      unfold a
      rwa [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    let b := if 0 ≤ c then a else -a
    have hb : |b| ≤ 1 := by unfold b; split <;> simpa using ha
    have he : b*c+a = s := by
      have hm : a * (1+|c|) = s := div_mul_cancel₀ _ hc.ne'
      unfold b
      split
      · next h => rw [abs_of_nonneg h] at hm; linarith
      · next h => rw [abs_of_neg (lt_of_not_ge h)] at hm; linarith
    refine ⟨fun i => i.elim b (fun j => j.elim a t), ?_, ?_⟩
    · rintro (_|(_|i))
      · exact hb
      · exact ha
      · exact ht i
    simp only [Fintype.sum_option, Option.elim, addGen, smul_smul]
    rw [← add_assoc, ← add_smul, he, add_comm]

def erase (v : ι → Vec d) (i : ι) (j : {j // j ≠ i}) := v j.val

theorem zone_erase [DecidableEq ι] (v : ι → Vec d) (i : ι) :
    zone v = zone (addGen (erase v i) (v i)) := by
  rw [← zone_equiv v (Equiv.optionSubtypeNe i)]
  congr 1
  funext j
  cases j <;> rfl

theorem erase_card [DecidableEq ι] (i : ι) : Fintype.card {j // j ≠ i} + 1 = Fintype.card ι := by
  simpa using Fintype.card_congr (Equiv.optionSubtypeNe i)

omit [Fintype ι] in
theorem direction_mem (v : ι → Vec d) (i : ι) (hi : v i ≠ 0) :
    line (v i) ∈ directions v :=
  ⟨mem_range_self (f := line ∘ v) i, fun he => hi (Submodule.span_singleton_eq_bot.mp he)⟩

theorem compress (d k : ℕ) :
    ∀ {I : Type} [Fintype I] (v : I → Vec d), Fintype.card I = k →
      ∃ (J : Type) (_ : Fintype J) (w : J → Vec d), Reduced w ∧
        zone w = zone v ∧ directions w ⊆ directions v := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I fi v hk
    by_cases hn : ∀ i, v i ≠ 0
    · by_cases hi : Function.Injective (line ∘ v)
      · exact ⟨I,fi,v,⟨hn,hi⟩,rfl,Subset.rfl⟩
      rw [Function.Injective] at hi
      push Not at hi
      obtain ⟨i,j,he,hij⟩ := hi
      change line (v i) = line (v j) at he
      have hmem : v i ∈ line (v j) := he ▸ Submodule.mem_span_singleton_self (v i)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
      let a : {l // l ≠ i} := ⟨j,Ne.symm hij⟩
      let u := erase (erase v i) a
      let w := addGen u ((1+|c|) • v j)
      have hw : zone v = zone w := by
        rw [zone_erase v i, ← hc]
        have ez := zone_erase (erase v i) a
        have hp : 0 < (1:ℝ) := one_pos
        have hcongr {α β : Type} [Fintype α] [Fintype β] {x : α → Vec d} {y : β → Vec d}
            (heq : zone x = zone y) (z : Vec d) : zone (addGen x z) = zone (addGen y z) := by
          simpa only [one_smul] using (zone_addGen x z hp).trans
            ((congrArg (fun K => segmentAdd K z 1) heq).trans (zone_addGen y z hp).symm)
        rw [hcongr ez]
        exact zone_parallel u (v j) c
      have hs : directions w ⊆ directions v := by
        rintro _ ⟨⟨l,rfl⟩,hl⟩
        cases l with
        | none =>
          change line ((1+|c|) • v j) ∈ directions v
          rw [line_eq (by positivity)]
          exact direction_mem v j (hn j)
        | some l => exact direction_mem v l.val.val (hn _)
      have hlt : Fintype.card (Option {l // l ≠ a}) < k := by
        rw [Fintype.card_option, erase_card a]
        have he' := erase_card i
        omega
      obtain ⟨J,fj,u',hred,hu',hs'⟩ := ih _ hlt w rfl
      exact ⟨J,fj,u',hred,hu'.trans hw.symm,hs'.trans hs⟩
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have he := erase_card i
    have hlt : Fintype.card {j // j ≠ i} < k := by omega
    obtain ⟨J,fj,u,hr,hu,hs⟩ := ih _ hlt (erase v i) rfl
    have hz : zone v = zone (erase v i) := by rw [zone_erase v i, hi, zone_zero]
    refine ⟨J,fj,u,hr,hu.trans hz.symm,hs.trans ?_⟩
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact ⟨⟨j.val,rfl⟩,hj⟩

theorem reduced_card {v : ι → Vec d} (h : Reduced v) :
    (directions v).ncard = Fintype.card ι := by
  have he : directions v = range (line ∘ v) := by
    refine Subset.antisymm sdiff_subset ?_
    rintro _ ⟨i,rfl⟩
    exact direction_mem v i (h.1 i)
  rw [he, ncard_range_of_injective h.2, Nat.card_eq_fintype_card]

/-- Section 7 with the actual number of unoriented nonzero directions.
The list may have arbitrary repetitions, parallel scalings and zero slots. -/
theorem few_directions (plane : PlaneClaim) (v : ι → Vec d) (hv : space v = ⊤)
    (hc : (directions v).ncard ≤ d+1) : Sharp (zone v) := by
  obtain ⟨J,fj,w,hr,he,hs⟩ := compress d _ v rfl
  rw [← he]
  apply few_generators plane w
  · rw [← span_zone,he,span_zone,hv]
  rw [← reduced_card hr]
  exact (ncard_le_ncard hs (finite_range _ |>.sdiff)).trans hc

end Fibers.Zonotope
