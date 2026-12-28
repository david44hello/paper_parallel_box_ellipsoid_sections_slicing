-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeLaw
public import Fibers.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

theorem symmetric_mean {D : Set (Vec n)} (hs : Symmetric D) :
    Affine.mean (Fibers.uniform D) = 0 := by
  funext i
  have he (z : Vec n) : Fibers.uniform D (-z) = Fibers.uniform D z := by
    simp only [Fibers.uniform, Set.indicator, ← hs z]
  have hn := integral_neg_eq_self (fun z => z i * Fibers.uniform D z) volume
  simp only [Pi.neg_apply, he, neg_mul, integral_neg] at hn
  change (∫ z, z i * Fibers.uniform D z) = 0
  linarith

theorem box_center {B : Set (Vec n)} {m : Vec n} (hb : Body B)
    (h : TranslateOf (cube n) B m) : Affine.mean (Fibers.uniform B) = m := by
  obtain ⟨A,ha⟩ := h
  let D := A '' cube n
  have hs : Symmetric D := by
    have hh : ∀ y ∈ D, -y ∈ D := by
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨-y,fun i => ?_,map_neg _ _⟩
      simpa only [Pi.neg_apply,abs_neg] using hy i
    exact fun y => ⟨hh y,fun hy => neg_neg y ▸ hh (-y) hy⟩
  have he : D = (fun y => -m + y) '' B := by
    rw [ha,image_image]
    simp only [neg_add_cancel_left]
    rfl
  have hm := symmetric_mean hs
  have hl := uniform_finite hb
  rw [(translated he).1, Affine.mean_transform _ _ hl.1 hl.2.1,
    LinearEquiv.refl_apply,← sub_eq_add_neg,sub_eq_zero] at hm
  exact hm

/-- Every one-dimensional convex body is a nondegenerate closed interval. -/
theorem interval {B : Set (Vec 1)} (hb : Body B) :
    TranslateOf (cube 1) B (Affine.mean (Fibers.uniform B)) := by
  have hne := hb.2.2.mono interior_subset
  let p := fun y : Vec 1 => y 0
  obtain ⟨l,hl,hmin⟩ := hb.1.exists_isMinOn hne (continuous_apply 0).continuousOn
  obtain ⟨u,hu,hmax⟩ := hb.1.exists_isMaxOn hne (continuous_apply 0).continuousOn
  have inj : Function.Injective p := by
    intro y z he
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  have mem (y : Vec 1) : y ∈ B ↔ l 0 ≤ y 0 ∧ y 0 ≤ u 0 := by
    constructor
    · exact fun hy => ⟨hmin hy,hmax hy⟩
    · intro hy
      have hh : (p '' B).OrdConnected :=
        isPreconnected_iff_ordConnected.mp (hb.2.1.isPreconnected.image p
          (continuous_apply 0).continuousOn)
      have hy' : p y ∈ p '' B := hh.out (mem_image_of_mem p hl) (mem_image_of_mem p hu) hy
      obtain ⟨z,hz,hzy⟩ := hy'
      exact inj hzy ▸ hz
  have hlt : l 0 < u 0 := by
    refine (show l 0 ≤ u 0 from hmin hu).lt_of_ne ?_
    intro he
    have hsub : B ⊆ {l} := by
      intro y hy
      exact inj ((((mem y).mp hy).2.trans_eq he.symm).antisymm ((mem y).mp hy).1)
    have hv := (ENNReal.toReal_pos_iff.mp (body_pos hb)).1.trans_le (measure_mono hsub)
    rw [measure_singleton] at hv
    exact lt_irrefl _ hv
  let r := (u 0 - l 0)/2
  have hr : 0 < r := by unfold r; linarith
  let m : Vec 1 := fun _ => (u 0 + l 0)/2
  have he (y : Vec 1) : y ∈ B ↔ |y 0 - m 0| ≤ r := by
    rw [mem,abs_le]
    unfold m r
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have ht : TranslateOf (cube 1) B m := by
    refine ⟨LinearEquiv.smulOfNeZero ℝ (Vec 1) r hr.ne',?_⟩
    ext y
    rw [he]
    constructor
    · intro hy
      refine ⟨r⁻¹ • (y-m), fun i => ?_, ?_⟩
      · rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
        exact hy
      · change m + r • (r⁻¹ • (y-m)) = y
        rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
    · rintro ⟨z,hz,rfl⟩
      change |m 0 + r * z 0 - m 0| ≤ r
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (hz 0)
  rwa [box_center hb ht]

theorem dimension_one {K : Set (Vec (1+1))} {c v : Vec 1}
    (hk : Axial K b V) (hm : Centroids K b c v) :
    FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
    (G (weighted K V) = 0 ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧ CenteredBox K) := by
  apply parallel_sections 1 K b V hk
  refine ⟨c,v,ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_)⟩
  rw [← hm x hx]
  exact interval (section_body hk hx)

end Fibers.Volume
