-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterReduce

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

/-- The tail moments are polynomials in the slopes, even outside the admissible cube. -/
def moment (k : ℕ) (b : Vec n) : ℝ :=
  ∫ z in (0:ℝ)..1, z^k * ∏ i, (1-b i*z)

private theorem moment_expansion (k : ℕ) (b : Vec n) :
    moment k b = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ i ∈ s, -b i) * (∫ z in (0:ℝ)..1, z^(k+s.card)) := by
  have e (z : ℝ) : z^k * ∏ i, (1-b i*z) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ i ∈ s, -b i) * z^(k+s.card) := by
    simp_rw [sub_eq_add_neg, ← neg_mul]
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_mul_distrib, Finset.prod_const, pow_add]
    ring
  simp only [moment, e]
  rw [intervalIntegral.integral_finsetSum
    (f := fun s : Finset (Fin n) => fun z : ℝ => (∏ i ∈ s, -b i) * z^(k+s.card))
    (by intro s _; apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul]

@[fun_prop] theorem smooth_moment (k : ℕ) : ContDiff ℝ 2 (moment (n := n) k) := by
  unfold Vec
  simp_rw [show (moment (n := n) k) = _ from funext (moment_expansion (n := n) k)]
  fun_prop

def width (i : Fin n) (b : Vec n) : ℝ :=
  moment 0 b - 2*b i*moment 1 b + b i^2*moment 2 b

theorem moment_zero (d : Data n) : moment 0 d.b = d.P := by
  simp [moment, Data.P, Data.h₀]

theorem moment_one (d : Data n) : moment 1 d.b = d.S₀ := by
  simp [moment, Data.S₀, Data.h₀]

theorem moment_two (d : Data n) : moment 2 d.b = d.T₀ := rfl

theorem width_eq (d : Data n) (i : Fin n) : width i d.b = d.C i := by
  have hs : d.p*d.S = d.S₀ := by
    rw [Data.S, d.p_avg]
    simpa [Data.S₀] using d.raw_z (fun _ => 1) continuous_const
  rw [width, moment_zero, moment_one, moment_two, ← hs, ← d.p_T]
  have h := d.p_A i
  rw [d.A_eq] at h
  linear_combination h - d.p_eq

/-- Homogenize the explicit numerator in t with u as homogenizing variable. -/
def numerator (t u : ℝ) (b : Vec n) : ℝ :=
  3 * (t^3/3 + t^2*u*moment 0 b + 2*t*u^2*moment 1 b + u^3*moment 2 b) *
      (∏ i, (t+u*width i b)) +
  9 * (t^2*((u*moment 0 b+t/3)*u*moment 2 b - (u*moment 1 b)^2)) *
      ∑ i, b i^2 * ∏ j ∈ Finset.univ.erase i, (t+u*width j b)

def ratio (t u : ℝ) (b : Vec n) : ℝ :=
  numerator t u b / (t+u*moment 0 b)^(n+3)

theorem ratio_one (d : Data n) : ratio d.t 1 d.b = d.R d.b := by
  rw [ratio, moment_zero, one_mul, div_eq_iff (pow_ne_zero _ (d.p_eq ▸ d.p_pos.ne' :
    d.t + d.P ≠ 0)), mul_comm (d.R _), d.bendexplicit]
  simp only [numerator, Data.J, Data.delta, Data.prodC, Data.sumC, width_eq,
    moment_zero, moment_one, moment_two, one_pow, one_mul, mul_one]

theorem ratio_infty (b : Vec n) : ratio 1 0 b = 1 := by
  norm_num [ratio, numerator]

private theorem numerator_scale (hn : 1 ≤ n) (t u : ℝ) (b : Vec n) :
    numerator (u*t) u b = u^(n+3) * numerator t 1 b := by
  have hp (s : Finset (Fin n)) :
      (∏ i ∈ s, (u*t+u*width i b)) = u^s.card * (∏ i ∈ s, (t+width i b)) := by
    simp_rw [← mul_add, Finset.prod_mul_distrib, Finset.prod_const]
  have hsum : (∑ i, b i^2 * ∏ j ∈ Finset.univ.erase i, (u*t+u*width j b)) =
      u^(n-1) * ∑ i, b i^2 * ∏ j ∈ Finset.univ.erase i, (t+width j b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    ring
  rw [numerator, hsum, hp, Finset.card_univ, Fintype.card_fin, numerator]
  simp only [one_pow, one_mul, mul_one]
  rw [pow_add, show u^n = u^(n-1)*u by rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

theorem ratio_scale (hn : 1 ≤ n) (t : ℝ) {u : ℝ} (hu : 0 < u) (b : Vec n) :
    ratio (u*t) u b = ratio t 1 b := by
  rw [ratio, numerator_scale hn, ← mul_add, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hu.ne'),
    ratio, one_mul]

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {t u : E → ℝ} {b : E → Vec n}

@[fun_prop] theorem moment_contDiffAt (k : ℕ) (hb : ContDiffAt ℝ 2 b x) :
    ContDiffAt ℝ 2 (fun y => moment k (b y)) x :=
  (smooth_moment k).contDiffAt.comp x hb

theorem ratio_contDiffAt (ht : ContDiffAt ℝ 2 t x) (hu : ContDiffAt ℝ 2 u x)
    (hb : ContDiffAt ℝ 2 b x) (hp : t x + u x * moment 0 (b x) ≠ 0) :
    ContDiffAt ℝ 2 (fun y => ratio (t y) (u y) (b y)) x := by
  unfold ratio
  apply ContDiffAt.div
  · unfold numerator width
    fun_prop
  · fun_prop
  · exact pow_ne_zero _ hp

end Smooth

/-- At finite points use the affine chart u = 1. -/
def objective (t : ℝ) (b : Vec n) := Real.log (ratio t 1 b)

theorem R_pos (d : Data n) : 0 < d.R d.b := by
  have hB : 0 ≤ d.B d.b :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (d.A_pos i).le
  have hQ := d.Q_pos
  have hp := d.p_pos
  have hr := d.r_nonneg
  exact mul_pos (by positivity) (Finset.prod_pos fun i _ => d.A_pos i)

theorem objective_eq (d : Data n) : objective d.t d.b = Real.log (d.R d.b) := by
  rw [objective, ratio_one]

theorem objective_contDiffAt (d : Data n) :
    ContDiffAt ℝ 2 (fun p : ℝ × Vec n => objective p.1 p.2) (d.t, d.b) := by
  apply ContDiffAt.log
  · apply ratio_contDiffAt (by fun_prop) (by fun_prop) (by fun_prop)
    simpa [moment_zero, ← d.p_eq] using d.p_pos.ne'
  · exact (ratio_one d).symm ▸ (R_pos d).ne'

/-- The compact chart u = 1/(1+t). At u = 0 the value is one. -/
def chart (q : ℝ × Vec n) := ratio (1-q.1) q.1 q.2

def domain (n : ℕ) : Set (ℝ × Vec n) := Icc (0:ℝ) 1 ×ˢ Icc 0 1

theorem compact_domain (n : ℕ) : IsCompact (domain n) :=
  isCompact_Icc.prod isCompact_Icc

private theorem chart_continuous (n : ℕ) : ContinuousOn chart (domain n) := by
  intro q hq
  apply ContinuousAt.continuousWithinAt
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 2)
  apply ratio_contDiffAt (t := fun p : ℝ × Vec n => 1-p.1) (u := Prod.fst)
    (b := Prod.snd) (by fun_prop) (by fun_prop) (by fun_prop)
  let d : Data n := ⟨0, q.2, le_rfl, fun i => ⟨hq.2.1 i, hq.2.2 i⟩⟩
  have hp : 0 < moment 0 q.2 := (moment_zero d).symm ▸ d.P_pos
  change 1-q.1 + q.1*moment 0 q.2 ≠ 0
  rcases hq.1.1.eq_or_lt with h|h
  · simp [← h]
  exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq.1.2) (mul_pos h hp)).ne'

theorem in_chart (d : Data n) (hn : 1 ≤ n) :
    ∃ q ∈ domain n, chart q = d.R d.b := by
  let u := 1/(d.t+1)
  have hu : 0 < u := one_div_pos.mpr d.end_pos
  have hle : u ≤ 1 := (div_le_iff₀ d.end_pos).mpr (by linarith [d.ht])
  have ht : 1-u = u*d.t := by unfold u; have := d.end_pos; field_simp; ring
  refine ⟨(u,d.b), ⟨⟨hu.le, hle⟩, fun i => (d.hb i).1, fun i => (d.hb i).2⟩, ?_⟩
  change ratio (1-u) u d.b = _
  rw [ht, ratio_scale hn _ hu, ratio_one]

def Maximizes (d : Data n) : Prop := ∀ e : Data n, e.R e.b ≤ d.R d.b

/-- If a strict improvement on one exists, infinity cannot be a maximizer. -/
theorem exists_max_of_gt (d : Data n) (hn : 1 ≤ n) (h : 1 < d.R d.b) :
    ∃ e : Data n, Maximizes e ∧ 1 < e.R e.b := by
  obtain ⟨q, hq, he⟩ := in_chart d hn
  obtain ⟨⟨u,b⟩, hu, hm⟩ :=
    (compact_domain n).exists_isMaxOn ⟨q,hq⟩ (chart_continuous n)
  have hmax : 1 < chart (u,b) := (h.trans_eq he.symm).trans_le (hm hq)
  have hpos : 0 < u := by
    refine lt_of_le_of_ne hu.1.1 ?_
    rintro rfl
    simp [chart, ratio_infty] at hmax
  let e : Data n := ⟨(1-u)/u, b, div_nonneg (sub_nonneg.mpr hu.1.2) hpos.le,
    fun i => ⟨hu.2.1 i, hu.2.2 i⟩⟩
  have heq : e.R e.b = chart (u,b) := by
    rw [← ratio_one, ← ratio_scale hn e.t hpos]
    change ratio (u*((1-u)/u)) u b = ratio (1-u) u b
    rw [mul_div_cancel₀ _ hpos.ne']
  refine ⟨e, ?_, heq.symm ▸ hmax⟩
  intro a
  obtain ⟨r, hr, ha⟩ := in_chart a hn
  rw [heq, ← ha]
  exact hm hr

end Fibers.BendVary
