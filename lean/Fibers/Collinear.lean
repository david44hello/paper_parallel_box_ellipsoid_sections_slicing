-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Results

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Fibers

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ} {f : ℝ → Vec n}

theorem compatible_centered (h : BoxData (.finite b) V f) :
    Compatible (.finite b) f 0 := by
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  have hc := (h.widths i).2.2.1
  have ha := (h.widths i).2.2.2
  have hset : {x : ℝ | |x| ∈ (Length.finite b).axis} = Ioo (-b) b := by
    ext x
    exact (and_iff_right (abs_nonneg x)).trans abs_lt
  have he : ConcaveOn ℝ (Ioo (-b) b) (fun t => f |t| i) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a c h₁ h₂ hsum
    have hx' := hset.symm ▸ hx
    have hy' := hset.symm ▸ hy
    have hm := convex_Ioo (-b) b hx hy h₁ h₂ hsum
    refine (hc.2 hx' hy' h₁ h₂ hsum).trans (ha ⟨abs_nonneg _,abs_lt.mpr hm⟩ (hc.1 hx' hy' h₁ h₂ hsum) ?_)
    simp only [smul_eq_mul]
    simpa only [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂] using abs_add_le (a*x) (c*y)
  simpa [hset] using he

theorem Parallel.rectified_density (hk : Axial K b V)
    {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} (h : Parallel.Rectified K b T f) :
    let W := movingDensity (.finite b) (Parallel.shift V) f 0
    distance (weighted K V) = distance W ∧ (FiniteLaw W → G (weighted K V) = G W) := by
  let w := K.indicator (fun z => exp (-V |head z|))
  let g := (movingSet (.finite b) f 0).indicator (fun z => exp (-Parallel.shift V |head z|))
  have hg : ∀ᵐ y, w y = exp (-V 0) * g (T.symm y) := by
    filter_upwards [Parallel.ae_off_ends n b] with y hy
    have ht : head (T.symm y) = head y :=
      (h.axis (T.symm y)).symm.trans (congrArg head (T.apply_symm_apply y))
    have he : T.symm y ∈ movingSet (.finite b) f 0 ↔ y ∈ K := by
      simp only [movingSet, mem_ofPred_eq, ht, Length.axis, Length.tail, mem_Ico,
        abs_nonneg, true_and, Pi.zero_apply, sub_zero]
      refine ⟨fun hz => ?_,fun hz => ?_⟩
      · simpa only [T.apply_symm_apply] using
          (h.slices (T.symm y) (by rw [ht]; exact hz.1)).mpr (by rw [ht]; exact hz.2)
      · have hl := (Parallel.head_bound hk hz).lt_of_ne hy
        exact ⟨hl,by simpa only [ht] using
          (h.slices (T.symm y) (by rwa [ht])).mp (by simpa)⟩
    unfold w g
    by_cases hmem : y ∈ K
    · rw [indicator_of_mem hmem,indicator_of_mem (he.mpr hmem),ht,Parallel.shift,← exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem hmem,indicator_of_notMem (mt he.mp hmem),mul_zero]
  exact ⟨(distance_congr (Parallel.normalize_affine T (exp_pos _).ne' hg)).trans
    (distance_map T _),fun hfin =>
    (Parallel.transfer T (exp_pos _).ne' hg
      (indicator_nonneg fun _ _ => (exp_pos _).le) hfin).2⟩

/-- The total variation estimate in the original coordinates of Corollary 4.3. -/
theorem collinear_stability (hm : Plane.MeckesSlide) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (B : Set (Vec (d+1))) (L : ℝ) (W : ℝ → ℝ),
      Axial B L W → (∃ c v : Vec d, ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TranslateOf (cube d) (sectionAt B x) (c + x • v)) →
      distance (weighted B W) ≤ C * G (weighted B W) := by
  obtain ⟨C,θ,hC,_,h⟩ := stability hm
  refine ⟨C,hC,?_⟩
  rintro d B L W hk ⟨c,v,hbox⟩
  obtain ⟨T,f,hr⟩ := Parallel.rectify hk hbox
  have hs := Parallel.scales hk hr
  have hd : BoxData (.finite L) (Parallel.shift W) f :=
    ⟨hs.factors,hs.length,hs.weight,hs.origin,hs.widths,by simpa [Parallel.ones] using hs.mass⟩
  obtain ⟨hf,_,htv,_⟩ := h d _ _ _ _ hd (compatible_centered hd)
  obtain ⟨he,hg⟩ := Parallel.rectified_density hk hr
  rw [he,hg hf]
  exact htv

end Fibers
