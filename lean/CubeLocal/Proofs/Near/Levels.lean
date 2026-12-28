-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CubeLocal.Proofs.Near.Analytic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Near

variable {n : ℕ} {f : Density n} {s r : ℝ}

private theorem level_convex (hf : EvenLaw f) (t : ℝ) : Convex ℝ (level f t) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  let u := Real.exp (-t) * f 0
  have hu : 0 ≤ u := mul_nonneg (Real.exp_pos _).le (hf.nonneg _)
  have hc := hf.concave x y b hb (by linarith)
  rw [show 1 - b = a by linarith] at hc
  change u ≤ f _
  calc
    u = u ^ a * u ^ b := by
      rw [← Real.rpow_add_of_nonneg hu ha.le hb.le, hab, Real.rpow_one]
    _ ≤ f x ^ a * f y ^ b :=
      mul_le_mul (Real.rpow_le_rpow hu hx ha.le) (Real.rpow_le_rpow hu hy hb.le)
        (Real.rpow_nonneg hu _) (Real.rpow_nonneg (hf.nonneg _) _)
    _ ≤ _ := hc

theorem level_mono (hf : EvenLaw f) (hs : s ≤ 1) : level f s ⊆ level f 1 := by
  intro x hx
  exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs))
    (hf.nonneg 0)) hx

/-- If a convex set meets every closed coordinate orthant based at x, it
contains x. Interpolate one more coordinate at a time, retaining the prescribed
inequalities in the remaining coordinates. -/
private theorem fill {K : Set (Space n)} (hc : Convex ℝ K) (x : Space n)
    (hit : ∀ σ : Fin n → Bool, ∃ y ∈ K, ∀ i, if σ i then x i ≤ y i else y i ≤ x i) :
    x ∈ K := by
  have step (S : Finset (Fin n)) : ∀ σ : Fin n → Bool, ∃ y ∈ K, ∀ i,
      if i ∈ S then y i = x i else if σ i then x i ≤ y i else y i ≤ x i := by
    induction S using Finset.induction_on with
    | empty => simpa using hit
    | @insert i S hi ih =>
      intro σ
      obtain ⟨u, hu, hlu⟩ := ih (Function.update σ i false)
      obtain ⟨v, hv, hlv⟩ := ih (Function.update σ i true)
      have h₁ : u i ≤ x i := by simpa [hi] using hlu i
      have h₂ : x i ≤ v i := by simpa [hi] using hlv i
      have hseg : x i ∈ segment ℝ (u i) (v i) := by
        rw [segment_eq_Icc (h₁.trans h₂)]
        exact ⟨h₁, h₂⟩
      obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
      refine ⟨_, hc hu hv ha hb hab, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left (Finset.mem_insert_self _ _)]
        exact he
      have hju := hlu j
      have hjv := hlv j
      simp only [Function.update_of_ne hj, Finset.mem_insert, hj, false_or, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hju hjv ⊢
      have ht : a * x j + b * x j = x j := by rw [← add_mul, hab, one_mul]
      split_ifs at hju hjv ⊢
      · rwa [hju, hjv]
      · exact ht.symm.le.trans (add_le_add (mul_le_mul_of_nonneg_left hju ha)
          (mul_le_mul_of_nonneg_left hjv hb))
      · exact (add_le_add (mul_le_mul_of_nonneg_left hju ha)
          (mul_le_mul_of_nonneg_left hjv hb)).trans ht.le
  obtain ⟨y, hy, hxy⟩ := step Finset.univ (fun _ => true)
  have : y = x := funext fun i => by simpa using hxy i
  exact this ▸ hy

private theorem good_in_cube (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 2 * r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n)
    {y : Space n} (hy : y ∈ cube n)
    (he : |f y - unif (cube n) y| < s / 8 * (vol (cube n))⁻¹) : y ∈ level f s := by
  have hu := inv_pos.mpr (cube_body n).vol_pos
  rw [unif, indicator_of_mem hy] at he
  have h := (abs_lt.mp he).1
  change Real.exp (-s) * f 0 ≤ f y
  calc
    _ ≤ Real.exp (-s) * (Real.exp (s / 2) * (vol (cube n))⁻¹) :=
      mul_le_mul_of_nonneg_left (peak_le hf hs hs' hr hr' hd) (Real.exp_pos _).le
    _ ≤ Real.exp (-(s / 4)) * (vol (cube n))⁻¹ := by
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hu.le
    _ ≤ (1 - s / 8) * (vol (cube n))⁻¹ :=
      mul_le_mul_of_nonneg_right (exp_cut hs hs') hu.le
    _ ≤ _ := by linarith

/-- The small level contains the cube inset by twice the test radius. -/
theorem inner (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 2 * r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n) :
    dilate (1 - 2 * r) (cube n) ⊆ level f s := by
  rintro _ ⟨x, hx, rfl⟩
  apply fill (level_convex hf s)
  intro σ
  let c := fun i => if σ i then 1 - r else -1 + r
  obtain ⟨y, hy, he⟩ := box_point hf hr hd c
  have hyQ : y ∈ cube n := by
    constructor <;> intro i <;> have h := abs_le.mp (hy i)
    · change -1 ≤ y i
      unfold c at h
      split_ifs at h <;> linarith
    · change y i ≤ 1
      unfold c at h
      split_ifs at h <;> linarith
  refine ⟨y, good_in_cube hf hs hs' hr hr' hd hyQ he, fun i => ?_⟩
  have h := abs_le.mp (hy i)
  have h₀ : 0 ≤ 1 - 2 * r := by linarith
  have hl := mul_le_mul_of_nonneg_left (show -1 ≤ x i from hx.1 i) h₀
  have hu := mul_le_mul_of_nonneg_left (show x i ≤ 1 from hx.2 i) h₀
  simp only [c, Pi.smul_apply, smul_eq_mul] at h ⊢
  split_ifs at h ⊢ <;> linarith

/-- Throughout the large level the density alone is at least the error
tolerance in the box estimate. -/
private theorem level_floor (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n)
    {z : Space n} (hz : z ∈ level f 1) :
    s / 8 * (vol (cube n))⁻¹ ≤ f z := by
  obtain ⟨y, hy, he⟩ := box_point hf hr hd 0
  have hy' (i : Fin n) : |y i| ≤ 1 := by
    simpa using (hy i).trans hr'
  have hyQ : y ∈ cube n :=
    ⟨fun i => (abs_le.mp (hy' i)).1, fun i => (abs_le.mp (hy' i)).2⟩
  rw [unif, indicator_of_mem hyQ] at he
  have h := (abs_lt.mp he).1
  have hu := inv_pos.mpr (cube_body n).vol_pos
  have hsU := mul_le_mul_of_nonneg_right hs' hu.le
  have hexp := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
    (show 0 ≤ s / 8 * (vol (cube n))⁻¹ by positivity)
  refine le_trans ?_ (show Real.exp (-1) * f 0 ≤ f z from hz)
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  linarith [hf.maximum y]

private theorem mem_scaled {a : ℝ} (ha : 0 < a) {x : Space n}
    (h : ∀ i, -a ≤ x i ∧ x i ≤ a) : x ∈ dilate a (cube n) := by
  refine ⟨a⁻¹ • x, ?_, smul_inv_smul₀ ha.ne' x⟩
  constructor <;> intro i
  · change -1 ≤ a⁻¹ * x i
    rw [inv_mul_eq_div, le_div_iff₀ ha, neg_one_mul]
    exact (h i).1
  · change a⁻¹ * x i ≤ 1
    rw [inv_mul_eq_div, div_le_iff₀ ha, one_mul]
    exact (h i).2

/-- Take weight 3/4 on a candidate large-level point and 1/4 on a box
in the inner cube. The resulting box has radius r, and must meet Q. -/
private theorem outer_upper (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 8 * r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n)
    (hin : dilate (1 - 2 * r) (cube n) ⊆ level f s)
    {x : Space n} (hx : x ∈ level f 1) (i : Fin n) : x i ≤ 1 + 4 * r := by
  let c : Space n := fun j => 3 / 4 * x j + (1 - 6 * r) / 4
  obtain ⟨z, hz, he⟩ := box_point hf hr hd c
  let y : Space n := fun j => 4 * z j - 3 * x j
  have hy : y ∈ dilate (1 - 2 * r) (cube n) := by
    refine mem_scaled (by linarith) (fun j => ?_)
    have h := abs_le.mp (hz j)
    unfold c at h
    unfold y
    constructor <;> linarith
  have hz' : z ∈ level f 1 := by
    have hzy : (3 / 4 : ℝ) • x + (1 / 4 : ℝ) • y = z := by
      ext j
      change 3 / 4 * x j + 1 / 4 * (4 * z j - 3 * x j) = z j
      ring
    rw [← hzy]
    exact level_convex hf 1 hx (level_mono hf hs' (hin hy)) (by norm_num) (by norm_num)
      (by norm_num)
  have hzQ : z ∈ cube n := by
    by_contra h
    rw [unif, indicator_of_notMem h, sub_zero, abs_of_nonneg (hf.nonneg _)] at he
    exact (level_floor hf hs hs' hr (by linarith) hd hz').not_gt he
  have hi := (abs_le.mp (hz i)).1
  unfold c at hi
  linarith [show z i ≤ 1 from hzQ.2 i]

/-- The large level is contained in a cube expanded by four test radii. -/
theorem outer (hf : EvenLaw f) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 8 * r ≤ 1)
    (hd : tv f (unif (cube n)) < s / 16 * r ^ n)
    (hin : dilate (1 - 2 * r) (cube n) ⊆ level f s) :
    level f 1 ⊆ dilate (1 + 4 * r) (cube n) := by
  intro x hx
  have hneg : -x ∈ level f 1 := by
    change Real.exp (-1) * f 0 ≤ f (-x)
    rw [hf.even]
    exact hx
  apply mem_scaled (by positivity)
  intro i
  refine ⟨?_, outer_upper hf hs hs' hr hr' hd hin hx i⟩
  have h : -x i ≤ 1 + 4 * r := outer_upper hf hs hs' hr hr' hd hin hneg i
  linarith

end Near
end CubeLocal
