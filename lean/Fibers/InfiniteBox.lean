-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.InfiniteBoxLaw

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.InfiniteBox
open MeasureTheory Real
variable {n : ℕ}

/-- The estimate on the normalized ray uses the same constant in every dimension. -/
def constant := exp 1 * Slack.constant / 2

theorem constant_pos : 0 < constant :=
  div_pos (mul_pos (exp_pos _) Slack.constant_pos) two_pos

variable {V : ℝ → ℝ} {f m : ℝ → Vec n}

theorem UnitRay.bound (h : UnitRay V) (hn : 0 < n) :
    FiniteLaw (straight n V) ∧ 0 < G (straight n V) ∧
    distance (straight n V) ≤ constant * G (straight n V) := by
  obtain ⟨hl,hg⟩ := h.law_gap hn
  have hs := h.slack
  rw [← hg] at hs
  have hp : 0 < G (straight n V) :=
    pos_of_mul_pos_right ((mul_pos two_pos h.energy_pos).trans_le hs) Slack.constant_pos.le
  refine ⟨hl,hp,(h.distance_le n).trans ?_⟩
  unfold constant
  linarith only [mul_le_mul_of_nonneg_left hs (exp_pos 1).le]

theorem zero_compatible (h : BoxData .infinite V f) : Compatible .infinite f 0 := by
  refine ⟨fun _ _ => by simp, ?_⟩
  intro i
  have he : {x : ℝ | |x| ∈ Length.infinite.axis} = univ :=
    eq_univ_of_forall fun _ => abs_nonneg _
  simp only [he, Pi.zero_apply, add_zero, sub_zero, flat h (abs_nonneg _)]
  exact ⟨concaveOn_const _ convex_univ, concaveOn_const _ convex_univ⟩

/-- The infinite-axis conclusion holds for arbitrary compatible centers.
The axial frame gives the same normalized straight law for both densities. -/
theorem stability (h : BoxData .infinite V f) (hm : Compatible .infinite f m) :
    let Z := weighted (movingSet .infinite f m) V
    let Z₀ := weighted (movingSet .infinite f 0) V
    FiniteLaw Z ∧ FiniteLaw Z₀ ∧ distance Z ≤ constant * G Z₀ ∧
      G Z = G Z₀ ∧ 0 < G Z := by
  obtain ⟨hl,hp,hd⟩ := (normalize_ray h).bound h.dimension
  obtain ⟨hz,hg⟩ := (transport h hm).2 hl
  obtain ⟨hz₀,hg₀⟩ := (transport h (zero_compatible h)).2 hl
  exact ⟨hz,hz₀, ((transport h hm).1.trans_le hd).trans_eq (congrArg (constant * ·) hg₀.symm),
    hg.trans hg₀.symm, hp.trans_eq hg.symm⟩

theorem infinite_claim :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : ℝ → ℝ) (f m : ℝ → Vec n),
      BoxData .infinite V f → Compatible .infinite f m →
      let Z := weighted (movingSet .infinite f m) V
      let Z₀ := weighted (movingSet .infinite f 0) V
      FiniteLaw Z ∧ FiniteLaw Z₀ ∧ distance Z ≤ C * G Z₀ ∧ G Z = G Z₀ ∧ 0 < G Z :=
  ⟨constant, constant_pos, fun _ _ _ _ h hm => stability h hm⟩

/-- Direct specialization of StabilityClaim for use in the two-case assembly.
Any larger common constant and any curvature threshold work on this branch. -/
theorem stability_case {C θ : ℝ} (hc : constant ≤ C)
    (h : BoxData .infinite V f) (hm : Compatible .infinite f m) :
    let Z := weighted (movingSet .infinite f m) V
    let Z₀ := weighted (movingSet .infinite f 0) V
    FiniteLaw Z ∧ FiniteLaw Z₀ ∧ distance Z ≤ C * G Z₀ ∧
    (Controlled θ .infinite f m →
      G Z₀ / 2 ≤ G Z ∧ distance Z ≤ 2*C*G Z ∧
      (G Z = 0 ↔ Shape .infinite V f (fun _ => 1) ∧ ∃ v : Vec n,
        ∀ x : ℝ, |x| ∈ Length.infinite.axis → m x = x • v)) := by
  obtain ⟨hz,hz₀,hd,he,hp⟩ := stability h hm
  have hp₀ := hp.trans_eq he
  have hb := hd.trans (mul_le_mul_of_nonneg_right hc hp₀.le)
  refine ⟨hz,hz₀,hb, fun _ => ⟨?_, ?_, ?_⟩⟩
  · linarith only [hp,he]
  · rw [he]
    linarith only [hb, mul_nonneg (constant_pos.le.trans hc) hp₀.le]
  · constructor
    · intro hs
      exact (hp.ne' hs).elim
    · rintro ⟨⟨b,hb,_⟩,_⟩
      cases hb

end Fibers.InfiniteBox
