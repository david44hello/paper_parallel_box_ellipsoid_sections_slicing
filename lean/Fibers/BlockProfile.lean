-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.WidthRegular
public import Fibers.TangentDiagonal
public import Fibers.Shape

@[expose] public section
noncomputable section

open Matrix Real Set MeasureTheory
namespace Fibers.Scales
open Clock
variable {m d : ℕ} {L : Length} {V : ℝ → ℝ} {f : ℝ → Vec m} {dims : Fin m → ℕ}
  (h : Scales L V f dims) (e : Fin d ≃ Σ i, Fin (dims i))

private theorem reindex_diagonal (g : Fin d → ℝ) :
    reindexAlgEquiv ℝ ℝ e (diagonal g) = diagonal (fun i => g (e.symm i)) := by
  ext i j
  change diagonal g (e.symm i) (e.symm j) = _
  simp [Matrix.diagonal_apply]

include h

theorem shape_of_rigid (hr : (scaleProfile L V f dims e).Rigid) :
    Shape L V f dims := by
  obtain ⟨b,hb,hv,_,hc⟩ := hr
  change L = .finite b at hb
  subst L
  have hb : 0 < b := (show (0 : ℝ) ∈ Ico 0 b from h.length).2
  refine ⟨b,rfl,hv,?_⟩
  let g := fun i t => f t i
  have hmodel : Shape.ProfileCongruence b (Shape.blockMatrix dims g) := by
    let R := reindexAlgEquiv ℝ ℝ e
    have hR (t : ℝ) : R ((scaleProfile (.finite b) V f dims e).M t) = Shape.blockMatrix dims g t := by
      simp only [R,scaleProfile, reindex_diagonal, Equiv.apply_symm_apply,Shape.blockMatrix,g]
    rcases hc with hconst | ⟨C,i,hC,he⟩
    · refine ⟨1,isUnit_one,Or.inl ⟨Shape.blockMatrix dims g 0,?_⟩⟩
      intro t ht
      rw [transpose_one, Matrix.one_mul, Matrix.mul_one, ← hR, hconst t ht, hR]
    · refine ⟨R C,((C.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hC)).map R,
        Or.inr ⟨e i,?_⟩⟩
      intro t ht
      have heq := congrArg R (he t ht)
      rw [map_mul,map_mul,hR] at heq
      change R Cᵀ * _ * R C = _
      rw [heq]
      unfold R Shape.taperMatrix
      rw [reindex_diagonal]
      congr 1
      funext j
      simp only [Equiv.symm_apply_eq]
  have hs := Shape.diagonal_blocks_of_profile_congruence (d := dims) (f := g) hb
    h.dimensions (fun i _ hx => (h.width_mem hx i).1.le)
    (Shape.blockMatrix_zero (fun i => (h.widths i).1)) hmodel
  rcases hs with h0 | ⟨j,hj,hj1,hrest⟩
  · exact Or.inl fun t ht i => h0 i t ht
  · refine Or.inr ⟨j,hj,?_⟩
    intro t ht i
    by_cases hi : i = j
    · subst i
      simpa only [ite_true] using hj1 t ht
    · rw [ite_eq_right hi]
      exact hrest i hi t ht

theorem rigid_of_shape (hs : Shape L V f dims) :
    (scaleProfile L V f dims e).Rigid := by
  obtain ⟨b,hL,hv,hf⟩ := hs
  refine ⟨b,hL,hv,fun _ hx => Profile.D_eq_zero _ (h.regular e)
    (Tangent.diagonal_radial h e) hx,?_⟩
  rcases hf with hc | ⟨i,hd,hi⟩
  · left
    intro t ht
    simp only [scaleProfile,hc t ht,hc 0 h.length]
  let j : Fin d := e.symm ⟨i,⟨0,h.dimensions i⟩⟩
  have hj : (e j).1 = i := by simp [j]
  refine Or.inr ⟨1,j,by simp,?_⟩
  intro t ht
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  unfold scaleProfile
  dsimp only
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [hj,hi t ht]
  · have hn : (e k).1 ≠ i := by
      intro he
      apply hk
      apply e.injective
      simp only [j,Equiv.apply_symm_apply]
      generalize e k = a at he ⊢
      obtain ⟨l,q⟩ := a
      change l = i at he
      subst l
      have : Subsingleton (Fin (dims i)) := by rw [hd]; infer_instance
      exact congrArg (Sigma.mk i) (Subsingleton.elim _ _)
    simp only [hi t ht, ite_eq_right hn, ite_eq_right hk, one_pow]

theorem comparison : (scaleProfile L V f dims e).Comparison :=
  (concave_radii _ _ (h.regular e) (Tangent.diagonal_radial h e)).2

omit h in
theorem avg_matrix :
    let p := scaleProfile L V f dims e
    (p.A 0).det = ∏ i, (p.avg 0 (fun t => (f t i)^2)) ^ dims i := by
  let p := scaleProfile L V f dims e
  have hm : p.A 0 = diagonal (fun j => p.avg 0 (fun x => f x (e j).1 ^ 2)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Profile.A,p,scaleProfile, Matrix.diagonal_apply_eq]
    · simp [Profile.A,p,scaleProfile, Profile.avg, Matrix.diagonal_apply_ne _ hij]
  change (p.A 0).det = _
  rw [hm, Matrix.det_diagonal, e.prod_comp (fun k => p.avg 0 (fun x => f x k.1 ^ 2)),
    Fintype.prod_sigma]
  simp [p]

theorem ratio :
    let p := scaleProfile L V f dims e
    0 < p.lhs ∧ p.lhs ≤ p.rhs ∧ (p.lhs = p.rhs ↔ Shape L V f dims) := by
  let p := scaleProfile L V f dims e
  have hr := h.regular e
  obtain ⟨hi,hle,heq⟩ := h.comparison e
  refine ⟨?_, hle, heq.trans ⟨h.shape_of_rigid e,h.rigid_of_shape e⟩⟩
  have hp := (A_posDef hr hr.interval).det_pos
  have hq : 0 < p.avg 0 (fun t => t^2) := by
    let g : ℝ → ℝ := fun t => if t = 0 then 1 else t^2
    have he : (fun x => p.h x * x^2) =ᵐ[volume.restrict p.L.axis] fun x => p.h x * g x := by
      filter_upwards [Measure.ae_ne _ (0:ℝ)] with x hx
      simp [g,hx]
    have hg : IntegrableOn (fun t => p.h t * g t) p.L.axis := hi.congr he
    have hg' : 0 < p.avg 0 g := Clock.avg_pos hr hr.interval (by
      intro t _
      unfold g
      split
      · norm_num
      · exact sq_pos_of_ne_zero ‹_›) hg
    unfold Profile.avg at hg' ⊢
    exact hg'.trans_eq (congrArg (fun u => u / p.mass 0) (integral_congr_ae he.symm))
  exact mul_pos (mul_pos (by norm_num) hq) hp

end Fibers.Scales
