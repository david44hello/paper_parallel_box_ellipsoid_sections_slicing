-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MovingLawEntropy
public import Fibers.TVScalarMoments

@[expose] public section

noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278

namespace Fibers.PlaneCut
open Stability

variable {n : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

/-! The open base avoids assumptions
on the two endpoint fibers. Convexity makes the closure harmless for volume. -/

/-- The original intervals over the open base. -/
def raw (b : ℝ) (f m : ℝ → Vec n) (j : Fin n) : Set (Vec 2) :=
  {z : Vec 2 | |z 0| < b ∧ |z 1 - m (z 0) j| ≤ f |z 0| j}

/-- The planar comparison body in §5. -/
def cut (b : ℝ) (f m : ℝ → Vec n) (j : Fin n) : Set (Vec 2) :=
  closure {z : Vec 2 | |z 0| < b ∧ |z 1 - m (z 0) j| ≤ f |z 0| j}

/-- Retain just the distinguished coordinate in the moving-box notation. -/
def coord (f : ℝ → Vec n) (j : Fin n) (x : ℝ) : Vec 1 := fun _ => f x j

theorem raw_eq (b : ℝ) (f m : ℝ → Vec n) (j : Fin n) :
    raw b f m j = movingSet (.finite b) (coord f j) (coord m j) := by
  ext z
  change _ ↔ (0 ≤ |z 0| ∧ |z 0| < b) ∧
    ∀ i : Fin 1, |z i.succ - m (z 0) j| ≤ f |z 0| j
  rw [and_iff_right (abs_nonneg _), Fin.forall_fin_one]
  rfl

theorem compatible (h : Compatible (.finite L) f m) (j : Fin n) (hb : b ∈ Ioc 0 L) :
    Compatible (.finite b) (coord f j) (coord m j) := by
  have hs : {x : ℝ | |x| ∈ (Length.finite b).axis} ⊆
      {x : ℝ | |x| ∈ (Length.finite L).axis} :=
    fun _ hx => ⟨hx.1, hx.2.trans_le hb.2⟩
  have hc : Convex ℝ {x : ℝ | |x| ∈ (Length.finite b).axis} := by
    rw [MovingLaw.axis_eq]
    exact convex_Ioo _ _
  refine ⟨?_, fun _ => ⟨(h.2 j).1.subset hs hc, (h.2 j).2.subset hs hc⟩⟩
  intro x hx
  funext i
  exact congrFun (h.1 x (hs hx)) j

theorem convex_raw (h : Compatible (.finite L) f m) (j : Fin n) (hb : b ∈ Ioc 0 L) :
    Convex ℝ (raw b f m j) := by
  obtain ⟨hp, hn⟩ := (compatible h j hb).2 0
  intro x hx y hy a d ha hd had
  have hx' : |x 0| ∈ (Length.finite b).axis := ⟨abs_nonneg _, hx.1⟩
  have hy' : |y 0| ∈ (Length.finite b).axis := ⟨abs_nonneg _, hy.1⟩
  refine ⟨(hp.1 hx' hy' ha hd had).2, ?_⟩
  have hu := hp.2 hx' hy' ha hd had
  have hl := hn.2 hx' hy' ha hd had
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord, abs_le] at hu hl ⊢
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left (abs_le.mp hx.2).1 ha,
      mul_le_mul_of_nonneg_left (abs_le.mp hy.2).1 hd]
  · linarith only [hu, mul_le_mul_of_nonneg_left (abs_le.mp hx.2).2 ha,
      mul_le_mul_of_nonneg_left (abs_le.mp hy.2).2 hd]

theorem cut_ae (h : Compatible (.finite L) f m) (j : Fin n) (hb : b ∈ Ioc 0 L) :
    cut b f m j =ᵐ[volume] raw b f m j :=
  closure_ae_eq_of_null_frontier ((convex_raw h j hb).addHaar_frontier volume)

theorem symmetric (h : Compatible (.finite L) f m) (j : Fin n) (hb : b ∈ Ioc 0 L) :
    Fibers.Symmetric (cut b f m j) := by
  have hs : Fibers.Symmetric (raw b f m j) := by
    rw [raw_eq]
    exact MovingLaw.symmetric (compatible h j hb)
  have hn : MapsTo Neg.neg (raw b f m j) (raw b f m j) := fun z hz => (hs z).mp hz
  have hc : MapsTo Neg.neg (cut b f m j) (cut b f m j) := hn.closure continuous_neg
  exact fun z => ⟨fun hz => hc hz, fun hz => by simpa using hc hz⟩

theorem compact (h : Compatible (.finite L) f m) (j : Fin n) (hb : b ∈ Ioc 0 L) :
    IsCompact (cut b f m j) := by
  obtain ⟨K, hK, hs⟩ := MovingLaw.subset_compact hb.1 (compatible h j hb)
  change IsCompact (closure (raw b f m j))
  rw [raw_eq]
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hs hK.isClosed)

variable (P : HalfProfile L V (fun i x => f x i)) (h : Compatible (.finite L) f m)
  (j : Fin n) (hb : b ∈ Ioc 0 L)
include P h hb

theorem volume_cut : volume.real (cut b f m j) = 4 * TVScalar.s b (fun x => f x j) := by
  rw [measureReal_congr (cut_ae h j hb), raw_eq]
  have hi := MovingLaw.volume_cut_of_nonneg (compatible h j hb) hb.1
    (fun _ t ht => (P.pos j t ⟨ht.1, ht.2.trans_le hb.2⟩).le) MeasurableSet.univ
  simp only [mem_univ, ofPred_true, inter_univ, Fin.prod_univ_one, coord] at hi
  rw [TVScalar.s, prim, intervalIntegral.integral_of_le hb.1.le,
    integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
  norm_num at hi
  exact hi

theorem volume_pos : 0 < volume.real (cut b f m j) := by
  rw [volume_cut P h j hb]
  exact mul_pos (by norm_num) (TVScalar.s_pos P j hb)

theorem body : Body (cut b f m j) := by
  have hc : Convex ℝ (cut b f m j) := (convex_raw h j hb).closure
  refine ⟨compact h j hb, hc, ?_⟩
  have hp := (ENNReal.toReal_pos_iff.mp (volume_pos P h j hb)).1
  rw [← measure_interior_of_null_frontier (hc.addHaar_frontier volume)] at hp
  exact nonempty_of_measure_ne_zero hp.ne'

end Fibers.PlaneCut
