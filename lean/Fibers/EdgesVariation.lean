-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
@[expose] public section

noncomputable section
open NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The symmetrized support of a box with half-edges a. -/
def width (a : ι → E) (v : E →ₗ[ℝ] ℝ) : ℝ := ∑ i, |v (a i)|

/-- Two differentiable minorants touching a concave function have equal velocities.
Reflecting the second one across the contact parameter turns the claim into Fermat's rule. -/
theorem contact {s : Set ℝ} {t p q : ℝ} {f g H : ℝ → ℝ}
    (ht : s ∈ 𝓝 t) (hc : ConcaveOn ℝ s H)
    (hf : HasDerivAt f p t) (hg : HasDerivAt g q t)
    (lf : ∀ x ∈ s, f x ≤ H x) (lg : ∀ x ∈ s, g x ≤ H x)
    (ef : f t = H t) (eg : g t = H t) : p = q := by
  have hr : HasDerivAt (fun x => 2*t-x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (2*t)
  have he : 2*t-t = t := by ring
  have hm : IsLocalMax (fun x => f x + g (2*t-x)) t := by
    have hn : ∀ᶠ x in 𝓝 t, 2*t-x ∈ s := hr.continuousAt.preimage_mem_nhds (by
      simpa only [he] using ht)
    filter_upwards [ht, hn] with x hx hx'
    change f x + g (2*t-x) ≤ f t + g (2*t-t)
    rw [he, ef, eg]
    have h := hc.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, show 1/2*x + 1/2*(2*t-x) = t by ring] at h
    linarith [lf x hx, lg _ hx']
  have h := hm.hasDerivAt_eq_zero (hf.add (hg.comp_of_eq t hr he.symm))
  linarith

/-- The upward kink of an absolute value cannot vary to first order, even if several
terms vanish at the same time. No derivative of the sum of absolute values is assumed. -/
theorem kink {s : Set ℝ} {t : ℝ} {z : ι → ℝ → ℝ} {d : ι → ℝ}
    (ht : s ∈ 𝓝 t) (hc : ConcaveOn ℝ s (fun x => ∑ j, |z j x|))
    (hd : ∀ j, HasDerivAt (z j) (d j) t) (i : ι) (hi : z i t = 0) : d i = 0 := by
  classical
  let u := Finset.univ.erase i
  let r (j : ι) : ℝ := if 0 ≤ z j t then 1 else -1
  let f (x : ℝ) := ∑ j ∈ u, r j * z j x
  have df : HasDerivAt f (∑ j ∈ u, r j * d j) t :=
    HasDerivAt.fun_sum fun j _ => (hd j).const_mul _
  have le (x : ℝ) : f x ≤ ∑ j ∈ u, |z j x| := by
    apply Finset.sum_le_sum
    intro j _
    dsimp [r]
    split
    · simpa using le_abs_self (z j x)
    · simpa using neg_le_abs (z j x)
  have eq : f t = ∑ j ∈ u, |z j t| := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [r]
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]
  have decomp (x : ℝ) : ∑ j, |z j x| = (∑ j ∈ u, |z j x|) + |z i x| :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have h := contact ht hc (df.add (hd i)) (df.sub (hd i))
    (fun x _ => by rw [decomp]; exact add_le_add (le x) (le_abs_self _))
    (fun x _ => by rw [Pi.sub_apply, decomp, sub_eq_add_neg]; exact add_le_add (le x) (neg_le_abs _))
    (by rw [Pi.add_apply, decomp, eq, hi, abs_zero]) (by rw [Pi.sub_apply, decomp, eq, hi, abs_zero, sub_zero, add_zero])
  linarith

/-- Annihilation of all transverse components is equivalent to parallel velocity. -/
theorem parallel {a d : E} (ha : a ≠ 0)
    (h : ∀ v : E →ₗ[ℝ] ℝ, v a = 0 → v d = 0) : ∃ r : ℝ, d = r • a := by
  let r := ⟪d, a⟫ / ‖a‖ ^ 2
  let w := d - r • a
  have hw : ⟪w, a⟫ = 0 := by
    rw [show w = d - r • a from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show r = ⟪d, a⟫ / ‖a‖ ^ 2 from rfl, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)),
      sub_self]
  have hd : ⟪w, d⟫ = 0 := h (innerSL ℝ w).toLinearMap hw
  refine ⟨r, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  change ⟪w, d - r • a⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, hw, hd, mul_zero, sub_zero]

theorem unit_smooth {a : E} (ha : a ≠ 0) : ContDiffAt ℝ 1 NormedSpace.normalize a :=
  ((contDiffAt_id.norm ℝ ha).inv (norm_ne_zero_iff.mpr ha)).smul contDiffAt_id

/-- A radial velocity differentiates to zero after normalization. -/
theorem unit_deriv {a : ℝ → E} {t r : ℝ} (ha : a t ≠ 0)
    (hd : HasDerivAt a (r • a t) t) : HasDerivAt (fun x => NormedSpace.normalize (a x)) 0 t := by
  have hn := ((unit_smooth ha).differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ NormedSpace.normalize (a t) (a t) = 0 := by
    have dl : HasDerivAt (fun x : ℝ => x • a t) (a t) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (a t)
    have du := hn.comp_hasDerivAt_of_eq 1 dl (one_smul ℝ _).symm
    apply du.unique
    apply (hasDerivAt_const (1 : ℝ) (NormedSpace.normalize (a t))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds zero_lt_one] with x hx using normalize_smul_of_pos hx _
  simpa only [map_smul, he, smul_zero, Function.comp_def] using hn.comp_hasDerivAt t hd

variable [FiniteDimensional ℝ E]

/-- At every common differentiability point all edge velocities are radial. -/
theorem edge_parallel {s : Set ℝ} {t : ℝ} {a : ι → ℝ → E} {d : ι → E}
    (ht : s ∈ 𝓝 t) (hc : ∀ v, ConcaveOn ℝ s (fun x => width (fun j => a j x) v))
    (hd : ∀ j, HasDerivAt (a j) (d j) t) (i : ι) (hi : a i t ≠ 0) :
    ∃ r : ℝ, d i = r • a i t := by
  apply parallel hi
  intro v hv
  exact kink (z := fun j x => v (a j x)) (d := fun j => v (d j)) ht (hc v)
    (fun j => v.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd j)) i hv

/-- Simultaneous a.e. zero derivatives of the unit edge directions. -/
theorem ae_unit_deriv_zero {s : Set ℝ} {a : ι → ℝ → E} (hs : IsOpen s)
    (hc : ∀ v, ConcaveOn ℝ s (fun x => width (fun j => a j x) v))
    (hl : ∀ i, ∃ C, LipschitzOnWith C (a i) s) (hn : ∀ i x, x ∈ s → a i x ≠ 0) :
    ∀ᵐ x : ℝ, x ∈ s → ∀ i, HasDerivAt (fun y => NormedSpace.normalize (a i y)) 0 x := by
  have hdiff : ∀ᵐ x : ℝ, ∀ i, x ∈ s → DifferentiableWithinAt ℝ (a i) s x :=
    ae_all_iff.mpr fun i => (hl i).choose_spec.ae_differentiableWithinAt_of_mem_real
  filter_upwards [hdiff] with t ht hts i
  have hd (j : ι) := ((ht j hts).differentiableAt (hs.mem_nhds hts)).hasDerivAt
  obtain ⟨r, hr⟩ := edge_parallel (hs.mem_nhds hts) hc hd i (hn i _ hts)
  exact unit_deriv (hn i _ hts) (hr ▸ hd i : HasDerivAt (a i) (r • a i t) t)

theorem unit_constant {s : Set ℝ} {a : ι → ℝ → E} (hs : IsOpen s) (hcv : Convex ℝ s)
    (hc : ∀ v, ConcaveOn ℝ s (fun x => width (fun j => a j x) v))
    (hl : ∀ i, ∃ C, LipschitzOnWith C (a i) s) (hn : ∀ i x, x ∈ s → a i x ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (i : ι) :
    NormedSpace.normalize (a i x) = NormedSpace.normalize (a i y) := by
  have sub : uIcc x y ⊆ s := by rw [← segment_eq_uIcc]; exact hcv.segment_subset hx hy
  obtain ⟨C, hC⟩ := hl i
  have hloc : LocallyLipschitzOn s (fun t => NormedSpace.normalize (a i t)) := by
    intro t ht
    obtain ⟨D, u, hu, hD⟩ := (unit_smooth (hn i t ht)).exists_lipschitzOnWith
    refine ⟨D * C, s ∩ a i ⁻¹' u, inter_mem self_mem_nhdsWithin
      (hC.continuousOn t ht hu), hD.comp (hC.mono inter_subset_left) (fun _ h => h.2)⟩
  obtain ⟨_, lip⟩ := (hloc.mono sub).exists_lipschitzOnWith_of_compact isCompact_uIcc
  obtain ⟨_, he⟩ := lip.absolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero
    ((ae_unit_deriv_zero hs hc hl hn).mono fun _ ht h => ht (sub h) i)
  exact (he x left_mem_uIcc).trans (he y right_mem_uIcc).symm

end Fibers.Edges
