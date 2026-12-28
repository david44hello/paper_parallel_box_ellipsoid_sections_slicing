-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendVaryDeriv

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

/-- These are consequences of constrained maximization, valid also at t = 0.
Only the rescaled endpoint variation moves t. It keeps t = 0 fixed there. -/
structure Conditions (d : Data n) : Prop where
  stationary : ∀ i, Interior d i → HasDerivAt (coord d i) 0 (d.b i)
  boundary : ∀ i, d.b i = 1 → 0 ≤ deriv (coord d i) 1
  rescale : (∀ i, Interior d i) → HasDerivAt (endpoint d) 0 1
  curvature : ∀ i j, i ≠ j → Interior d i → Interior d j → d.b i = d.b j →
    deriv (deriv (split d i j)) 0 ≤ 0

theorem conditions_of_max {d : Data n} (h : Maximizes d) : Conditions d :=
  ⟨fun _ hi => coord_stationary h hi, fun _ hi => coord_unit h hi,
    endpoint_stationary h, fun _ _ _ hi hj _ => split_nonpos h hi hj⟩

/-- Once the derivative becomes nonnegative, it is positive at every later
interior point. The case of a strictly negative derivative is allowed. -/
def Crosses (F : ℝ → ℝ) : Prop :=
  ∀ ⦃v w : ℝ⦄, v ∈ Ioo (0:ℝ) 1 → w ∈ Ioo (0:ℝ) 1 →
    v < w → 0 ≤ deriv F v → 0 < deriv F w

theorem crosses_of_weight {F W : ℝ → ℝ} (hp : ∀ v ∈ Ioo (0:ℝ) 1, 0 < W v)
    (hm : StrictMonoOn (fun v => W v * deriv F v) (Ioo (0:ℝ) 1)) : Crosses F := by
  intro v w hv hw hvw h
  exact (mul_pos_iff_of_pos_left (hp w hw)).mp
    ((mul_nonneg (hp v hv).le h).trans_lt (hm hv hw hvw))

theorem crosses_of_weighted_difference {F W f g : ℝ → ℝ}
    (hp : ∀ v ∈ Ioo (0:ℝ) 1, 0 < W v)
    (he : ∀ v ∈ Ioo (0:ℝ) 1, W v * deriv F v = f v - g v)
    (hf : StrictMonoOn f (Ioo (0:ℝ) 1)) (hg : AntitoneOn g (Ioo (0:ℝ) 1)) :
    Crosses F := by
  apply crosses_of_weight hp
  intro v hv w hw hvw
  change W v * deriv F v < W w * deriv F w
  rw [he v hv, he w hw]
  linarith only [hf hv hw hvw, hg hv hw hvw.le]

/-- The univariate information needed after the endpoint and unit-slope tests. -/
structure RootTest (F : ℝ → ℝ) : Prop where
  diff : ∀ v ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F v
  cross : Crosses F
  right : (∀ v ∈ Ioo (0:ℝ) 1, deriv F v < 0) ∨
    (ContinuousWithinAt F (Iic 1) 1 ∧ F 1 ≤ 0)

namespace RootTest
variable {F : ℝ → ℝ} {v w : ℝ}

theorem negative (h : RootTest F) (hv : v ∈ Ioo (0:ℝ) 1) (hz : F v = 0) :
    deriv F v < 0 := by
  rcases h.right with hneg | ⟨hcont, hend⟩
  · exact hneg v hv
  by_contra! hn
  have hc : ContinuousOn F (Icc v 1) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|hlt
    · exact hcont.mono Icc_subset_Iic_self
    exact (h.diff x ⟨hv.1.trans_le hx.1, hlt⟩).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (Ioo v 1) :=
    fun x hx => (h.diff x ⟨hv.1.trans hx.1,hx.2⟩).differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F hv.2 hc hd
  have hp := h.cross hv ⟨hv.1.trans hx.1,hx.2⟩ hx.1 hn
  rw [he, hz, sub_zero] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hend (sub_nonneg.mpr hv.2.le))

private theorem not_lt (h : RootTest F) (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hz : F v = 0) (hz' : F w = 0) : ¬ v < w := by
  intro hvw
  have hd : DifferentiableOn ℝ F (Icc v w) := fun x hx =>
    (h.diff x ⟨hv.1.trans_le hx.1, hx.2.trans_lt hw.2⟩).differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F hvw hd.continuousOn
    (hd.mono Ioo_subset_Icc_self)
  rw [hz,hz',sub_zero,zero_div] at he
  have hp := h.cross ⟨hv.1.trans hx.1,hx.2.trans hw.2⟩ hw hx.2 he.ge
  exact hp.not_ge (h.negative hw hz').le

theorem unique (h : RootTest F) (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hz : F v = 0) (hz' : F w = 0) : v = w :=
  le_antisymm (le_of_not_gt (h.not_lt hw hv hz' hz)) (le_of_not_gt (h.not_lt hv hw hz hz'))

end RootTest

/-- The two derivative identities in terms of the paper's scalar F.
The split identity is needed only at a repeated interior slope. -/
structure Formulas (d : Data n) (F : ℝ → ℝ) : Prop where
  first : ∀ i, deriv (coord d i) (d.b i) = -F (d.b i) / d.A i
  second : ∀ i j, i ≠ j → Interior d i → Interior d j → d.b i = d.b j →
    deriv (deriv (split d i j)) 0 = -2 * deriv F (d.b i) / d.A i

/-- The sign information used in the two endpoint cases. No value at v = 1
is required when all slopes are interior. -/
structure Signs (d : Data n) (F : ℝ → ℝ) : Prop where
  diff : ∀ v ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F v
  free : (∀ i, Interior d i) → deriv (endpoint d) 1 = 0 →
    ∀ v ∈ Ioo (0:ℝ) 1, deriv F v < 0
  fixed : (∃ i, d.b i = 1) → ContinuousWithinAt F (Iic 1) 1 ∧ Crosses F

variable {d : Data n} {F : ℝ → ℝ}

theorem rootTest_of_signs (hb : ∀ i, 0 < d.b i) (hc : Conditions d)
    (he : Formulas d F) (hs : Signs d F) : RootTest F := by
  by_cases hu : ∃ i, d.b i = 1
  · obtain ⟨h₁,h₂⟩ := hs.fixed hu
    obtain ⟨i,hi⟩ := hu
    have h := hc.boundary i hi
    have hf := he.first i
    rw [hi] at hf
    rw [hf, le_div_iff₀ (d.A_pos i), zero_mul, neg_nonneg] at h
    exact ⟨hs.diff, h₂, .inr ⟨h₁,h⟩⟩
  have hint : ∀ i, Interior d i :=
    fun i => ⟨hb i, lt_of_le_of_ne (d.hb i).2 (fun h => hu ⟨i,h⟩)⟩
  have hn := hs.free hint (hc.rescale hint).deriv
  exact ⟨hs.diff, fun v _ hv _ _ h => ((hn v hv).not_ge h).elim, .inl hn⟩

theorem no_two_of_rootTest (hc : Conditions d) (he : Formulas d F) (hr : RootTest F) :
    ¬ TwoInterior d := by
  rintro ⟨i,j,hij,hi,hj⟩
  have hz (k) (hk : Interior d k) : F (d.b k) = 0 := by
    have h := he.first k
    rw [(hc.stationary k hk).deriv, eq_div_iff (d.A_pos k).ne', zero_mul] at h
    exact neg_eq_zero.mp h.symm
  have hEq := hr.unique hi hj (hz i hi) (hz j hj)
  have h := hc.curvature i j hij hi hj hEq
  rw [he.second i j hij hi hj hEq] at h
  exact (div_pos (mul_pos_of_neg_of_neg (by norm_num) (hr.negative hi (hz i hi)))
    (d.A_pos i)).not_ge h

theorem no_two_of_signs (hb : ∀ i, 0 < d.b i) (hc : Conditions d)
    (he : Formulas d F) (hs : Signs d F) : ¬ TwoInterior d :=
  no_two_of_rootTest hc he (rootTest_of_signs hb hc he hs)

end Fibers.BendVary
