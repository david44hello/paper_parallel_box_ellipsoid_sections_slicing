-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityMatrix
public import Fibers.StabilityLaw

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-! The infinite-interval case is independent of the positive base density. -/

theorem flat_ray {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) f) (ha : AntitoneOn f (Ici 0))
    (hp : ∀ x ∈ Ici (0 : ℝ), 0 < f x) (h0 : f 0 = 1) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
    f x = 1 := by
  have hx0 : 0 ≤ x := hx
  have hl := ha ((show (0 : ℝ) ∈ Ici 0 from le_rfl)) hx hx0
  rw [h0] at hl
  by_contra h
  have hd := sub_pos.mpr (lt_of_le_of_ne hl h)
  have hx' : 0 < x := lt_of_le_of_ne hx0 (by rintro rfl; exact h h0)
  let z := x + x / (1 - f x)
  have hz : x < z := lt_add_of_pos_right _ (div_pos hx' hd)
  have hz' : z ∈ Ici (0 : ℝ) := hx0.trans hz.le
  have hs := hc.slope_anti_adjacent (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz' hx' hz
  rw [h0, sub_zero, div_le_div_iff₀ (sub_pos.mpr hz) hx'] at hs
  have he : (f x - 1) * (z - x) = -x := by
    unfold z
    rw [add_sub_cancel_left, ← neg_sub 1 (f x), neg_mul, mul_div_cancel₀ _ hd.ne']
  rw [he] at hs
  nlinarith [mul_pos (hp z hz') hx', mul_le_of_le_one_left hx0 hl]

theorem linear_ray {θ : ℝ} {f m : ℝ → ℝ} (hf : ∀ x ∈ Ici (0 : ℝ), f x = 1)
    (hm : m 0 = 0) (hp : ConvexOn ℝ (Ici 0) (fun x => θ * deficit f x + m x))
    (hn : ConvexOn ℝ (Ici 0) (fun x => θ * deficit f x - m x)) :
    ∀ x ∈ Ici (0 : ℝ), m x = m 1 * x := by
  intro x hx
  have h1 : (1 : ℝ) ∈ Ici 0 := zero_le_one
  have h := cross_sq_le (g := deficit f) (m := m) (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (by simp [deficit, hf 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)]) hm hp hn hx h1 hx zero_le_one
  simp only [deficit, hf x hx, hf 1 h1, sub_self, mul_zero, zero_mul, one_mul,
    zero_pow (by decide : 2 ≠ 0)] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- For any base law of finite positive second moment supported on the ray,
all centers are shears and both the width losses and the log determinant cost vanish. -/
theorem infinite_cost {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure ℝ}
    {θ : ℝ} {f m : ι → ℝ → ℝ} {v : ι → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Ici (0 : ℝ)) (hx : MemLp id 2 μ) (hq : 0 < square μ id)
    (hv : ∀ i, 0 < v i) (hc : ∀ i, ConcaveOn ℝ (Ici 0) (f i))
    (ha : ∀ i, AntitoneOn (f i) (Ici 0)) (hf : ∀ i, ∀ x ∈ Ici (0 : ℝ), 0 < f i x)
    (h0 : ∀ i, f i 0 = 1) (hm : ∀ i, m i 0 = 0)
    (hp : ∀ i, ConvexOn ℝ (Ici 0) (fun x => θ * deficit (f i) x + m i x))
    (hn : ∀ i, ConvexOn ℝ (Ici 0) (fun x => θ * deficit (f i) x - m i x)) :
    (∀ i, ∀ x ∈ Ici (0 : ℝ), m i x = m i 1 * x) ∧
    (∑ i, loss μ (deficit (f i))) = 0 ∧ cost μ v m = 0 := by
  have hflat (i : ι) := flat_ray (hc i) (ha i) (hf i) (h0 i)
  have hlin (i : ι) := linear_ray (hflat i) (hm i) (hp i) (hn i)
  have hmem (i : ι) : MemLp (m i) 2 μ := by
    apply (hx.const_mul (m i 1)).ae_eq
    exact hs.mono (fun x ht => (hlin i x ht).symm)
  have hz (i : ι) : loss μ (m i) = 0 := by
    apply le_antisymm _ (loss_nonneg _ _)
    apply (loss_le hx hq (hmem i) (m i 1)).trans
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x ht
    simp [hlin i x ht]
  refine ⟨hlin, Finset.sum_eq_zero ?_, ?_⟩
  · intro i _
    have hd : MemLp (deficit (f i)) 2 μ := by
      apply (hx.const_mul 0).ae_eq
      filter_upwards [hs] with x ht
      simp [deficit, hflat i x ht]
    apply le_antisymm _ (loss_nonneg _ _)
    apply (loss_le hx hq hd 0).trans
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x ht
    simp [deficit, hflat i x ht]
  have hb := cost_bound hx hq hmem hv
  exact le_antisymm (by simpa [hz] using hb.2) hb.1

end Fibers.Stability
