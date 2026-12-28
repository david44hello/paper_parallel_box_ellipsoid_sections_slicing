-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.Stability

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Fibers.MovingLaw

variable {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

theorem axis_eq (b : ℝ) :
    {x : ℝ | |x| ∈ (Length.finite b).axis} = Ioo (-b) b := by
  ext x
  change (0 ≤ |x| ∧ |x| < b) ↔ _
  rw [and_iff_right (abs_nonneg _), abs_lt]
  rfl

theorem compatible_zero (h : Compatible (.finite b) f m) : Compatible (.finite b) f 0 := by
  refine ⟨by simp, fun i => ?_⟩
  have he : ConcaveOn ℝ {x : ℝ | |x| ∈ (Length.finite b).axis} (fun x => f |x| i) := by
    refine ⟨(h.2 i).1.1, ?_⟩
    intro x hx y hy a d ha hd had
    have hp := (h.2 i).1.2 hx hy ha hd had
    have hn := (h.2 i).2.2 hx hy ha hd had
    simp only [smul_eq_mul] at hp hn ⊢
    linarith only [hp, hn]
  simpa using And.intro he he

private theorem cont {g : ℝ → ℝ}
    (h : ConcaveOn ℝ {x : ℝ | |x| ∈ (Length.finite b).axis} g) :
    ContinuousOn g (Ioo (-b) b) := by
  simpa only [axis_eq, isOpen_Ioo.interior_eq] using h.continuousOn_interior

/-- Only the two graphs on the open interval matter for measurability. -/
theorem measurableSet (h : Compatible (.finite b) f m) :
    MeasurableSet (movingSet (.finite b) f m) := by
  classical
  let s := Ioo (-b) b
  let u := fun i => s.piecewise (fun x => f |x| i + m x i) (fun _ => 0)
  let l := fun i => s.piecewise (fun x => f |x| i - m x i) (fun _ => 0)
  have hu (i : Fin n) : Measurable (u i) :=
    (cont (h.2 i).1).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hl (i : Fin n) : Measurable (l i) :=
    (cont (h.2 i).2).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hh : Measurable (head (d := n)) := measurable_pi_apply 0
  have hr (i : Fin n) : Measurable (fun z : Vec (n+1) => rest z i) := measurable_pi_apply i.succ
  have he : movingSet (.finite b) f m = head ⁻¹' s ∩
      ⋂ i, {z : Vec (n+1) | rest z i ≤ u i (head z)} ∩ {z | -rest z i ≤ l i (head z)} := by
    ext z
    have hx : |head z| ∈ (Length.finite b).axis ↔ head z ∈ s := by
      change head z ∈ {x : ℝ | |x| ∈ (Length.finite b).axis} ↔ _
      rw [axis_eq]
    simp only [movingSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, hx]
    refine and_congr_right fun hz => forall_congr' fun i => ?_
    rw [abs_le, show u i (head z) = _ from piecewise_eq_of_mem _ _ _ hz,
      show l i (head z) = _ from piecewise_eq_of_mem _ _ _ hz]
    constructor <;> rintro ⟨a,d⟩ <;> constructor <;> linarith
  rw [he]
  exact (measurableSet_Ioo.preimage hh).inter (MeasurableSet.iInter fun i =>
    (measurableSet_le (hr i) ((hu i).comp hh)).inter
      (measurableSet_le (hr i).neg ((hl i).comp hh)))

/-- Concavity bounds each outer graph by twice its maximum on the middle half
minus its value at zero. This avoids assumptions at the missing endpoints. -/
private theorem upper_bound (hb : 0 < b) {g : ℝ → ℝ}
    (h : ConcaveOn ℝ {x : ℝ | |x| ∈ (Length.finite b).axis} g) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ∈ (Length.finite b).axis → g x ≤ C := by
  have hsub : Icc (-(b/2)) (b/2) ⊆ Ioo (-b) b :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn ((cont h).mono hsub)).bddAbove
  refine ⟨2*M - g 0, fun x hx => ?_⟩
  have h0 : |(0 : ℝ)| ∈ (Length.finite b).axis := by rw [abs_zero]; exact ⟨le_rfl, hb⟩
  have hi := h.2 hx h0 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero] at hi
  have hl := abs_lt.mp hx.2
  have hu : g (1/2*x) ≤ M := hM ⟨_, ⟨by linarith [hl.1], by linarith [hl.2]⟩, rfl⟩
  linarith

theorem subset_compact (hb : 0 < b) (h : Compatible (.finite b) f m) :
    ∃ K, IsCompact K ∧ movingSet (.finite b) f m ⊆ K := by
  choose u hu using fun i => upper_bound hb (h.2 i).1
  choose l hl using fun i => upper_bound hb (h.2 i).2
  refine ⟨Icc (Fin.cons (-b) (-l)) (Fin.cons b u), isCompact_Icc, ?_⟩
  intro z hz
  have hx := abs_lt.mp hz.1.2
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => simpa [head] using hx.1.le
    | succ i =>
      rw [Fin.cons_succ, Pi.neg_apply]
      change -l i ≤ rest z i
      linarith only [(abs_le.mp (hz.2 i)).1, hl i _ hz.1]
  · intro j
    cases j using Fin.cases with
    | zero => simpa [head] using hx.2.le
    | succ i =>
      rw [Fin.cons_succ]
      change rest z i ≤ u i
      linarith only [(abs_le.mp (hz.2 i)).2, hu i _ hz.1]

theorem volume_lt_top (hb : 0 < b) (h : Compatible (.finite b) f m) :
    volume (movingSet (.finite b) f m) < ⊤ := by
  obtain ⟨K,hK,hsub⟩ := subset_compact hb h
  exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top

/-- Integrability for bounded weights restricted to the moving set. -/
theorem integrable_indicator (hb : 0 < b) (h : Compatible (.finite b) f m)
    {w : Vec (n+1) → ℝ} (hw : Measurable w) {C : ℝ}
    (hc : ∀ z ∈ movingSet (.finite b) f m, |w z| ≤ C) :
    Integrable ((movingSet (.finite b) f m).indicator w) := by
  apply IntegrableOn.integrable_indicator _ (measurableSet h)
  apply IntegrableOn.of_bound (volume_lt_top hb h) hw.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (measurableSet h)] with z hz
  exact (Real.norm_eq_abs _).trans_le (hc z hz)

/-- Truncate the potential before composing, since no value outside the
specified half-open interval is required to be measurable. -/
def potential (b : ℝ) (V : ℝ → ℝ) (x : ℝ) :=
  if |x| ∈ Ico 0 b then V |x| else 0

variable (p : Stability.HalfProfile b V (fun i t => f t i))
include p

theorem measurable_potential : Measurable (potential b V) := by
  have ha : Monotone (fun t : Ico 0 b => V t) := fun t u h => p.mono t.property u.property h
  exact (ha.measurable.dite (g := fun _ => (0:ℝ)) measurable_const
    measurableSet_Ico).comp (measurable_id (α := ℝ)).abs

theorem potential_nonneg (x : ℝ) : 0 ≤ potential b V x := by
  unfold potential
  split
  · next hx => exact p.zero ▸ p.mono ⟨le_rfl, p.len⟩ hx (abs_nonneg _)
  · exact le_rfl

end Fibers.MovingLaw
