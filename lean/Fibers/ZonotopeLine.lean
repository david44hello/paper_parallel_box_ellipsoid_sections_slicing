-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurGlue

@[expose] public section
noncomputable section
open Set
namespace Fibers.Zonotope
open Fibers.Sums

variable {m n N : ℕ} {S : Set (Vec (m+1))} {T : Set (Vec (n+1))}
    {u : Vec (m+1)} {v : Vec (n+1)}

/-- Binary specialization of the line quotient retaining the two actual,
strictly positive extension lengths. Only two smaller tests are needed. -/
theorem line_tests (hN : N = m + n + 1)
    (Q : Vec (m+1) × Vec (n+1) →ₗ[ℝ] Vec N) (hq : Function.Surjective Q)
    (hu : u ≠ 0) (hv : v ≠ 0) (hedge : Q (u,0) = Q (0,v))
    (hS : Body S ∧ Fibers.Symmetric S) (hT : Body T ∧ Fibers.Symmetric T) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (Sharp (segmentAdd S u a) → Sharp (segmentAdd T v b) → Sharp (Q '' (S ×ˢ T))) := by
  let d : Fin 2 → ℕ := ![m,n]
  let W := fun i => Vec (d i + 1)
  let A : Pieces d ≃ₗ[ℝ] Vec (m+1) × Vec (n+1) := LinearEquiv.piFinTwo ℝ W
  let w : Pieces d := Fin.cons (α := W) u (Fin.cons v (fun i => Fin.elim0 i))
  let K : ∀ i, Set (W i) :=
    Fin.cons (α := fun i => Set (W i)) S (Fin.cons T (fun i => Fin.elim0 i))
  have hw (i) : w i ≠ 0 := by fin_cases i; exact hu; exact hv
  have hb (i) : Body (K i) ∧ Fibers.Symmetric (K i) := by fin_cases i; exact hS; exact hT
  let P := Q.comp A.toLinearMap
  have hdir (i : Fin 2) : P (Pi.single i (w i)) = Q (u,0) := by
    change Q ((Pi.single i (w i) : Pieces d) 0, (Pi.single i (w i) : Pieces d) 1) = _
    fin_cases i
    · simp only [Fin.zero_eta, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl
    · rw [hedge]
      rfl
  have hdim : N = (∑ i, d i) + 1 := by simpa [d,Fin.sum_univ_two] using hN
  let s := slotsOfDim d hdim
  obtain ⟨B,L,hB,_,hL⟩ := alongLine_equiv (by decide : 0 < 2) s w hw P
    (hq.comp A.surjective) (fun i j => (hdir i).trans (hdir j).symm)
  let U := fun i => B i '' K i
  have hU (i) : Body (U i) ∧ Fibers.Symmetric (U i) :=
    ⟨body_image (B i) (hb i).1, symm_image (B i) (hb i).2⟩
  let a := fun i => (∑ j, halfChordMean (U j)) - halfChordMean (U i)
  have ha (i) : 0 < a i := extra_pos (by decide : 1 < 2) hU i
  refine ⟨a 0, a 1, ha _, ha _, ?_⟩
  intro hS' hT'
  have hs (i) : Sharp (segmentAdd (K i) (w i) (a i)) := by
    fin_cases i
    · exact hS'
    · exact hT'
  have he : A '' Set.univ.pi K = S ×ˢ T := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Set.mem_univ_pi.mp hx 0, Set.mem_univ_pi.mp hx 1⟩
    · rintro ⟨hz,ht⟩
      obtain ⟨x,rfl⟩ := A.surjective z
      refine ⟨x,Set.mem_univ_pi.mpr ?_,rfl⟩
      intro i
      fin_cases i
      · exact hz
      · exact ht
  rw [← he, Set.image_image]
  change Sharp (P '' Set.univ.pi K)
  rw [hL]
  have hk : 0 < 2 := by decide
  apply (sharp_image_iff L (alongLine_body hk s (fun i => (hU i).1))
    (alongLine_symm s (fun i => (hU i).2))).mpr
  apply sharp_alongLine hk s hU
  intro i
  change Sharp (Fibers.enlarge (B i '' K i) (a i))
  rw [enlarge_image (B i) (hB i)]
  exact (sharp_image_iff (B i) (segmentAdd_body (hb i).1 _ (ha i).le)
    (segmentAdd_symm (hb i).2 _ _)).mpr (hs i)

end Fibers.Zonotope
