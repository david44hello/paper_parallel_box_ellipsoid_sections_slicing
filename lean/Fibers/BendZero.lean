-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterMoments
public import Fibers.BlockProfile

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Fibers.BendVary
open BendCenter

variable {n : ℕ} (d : Data n)

namespace ZeroTime

private def widths (x : ℝ) : Vec n := fun i => 1 - d.b i * x

private def slots (n : ℕ) : Fin n ≃ Σ _ : Fin n, Fin 1 where
  toFun i := ⟨i, 0⟩
  invFun j := j.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, j⟩
    exact congrArg (Sigma.mk i) (Subsingleton.elim _ _)

private def profile : Profile n :=
  scaleProfile (.finite 1) (fun _ => 0) (widths d) (fun _ => 1) (slots n)

private theorem scales (hn : 0 < n) :
    Scales (.finite 1) (fun _ => 0) (widths d) (fun _ => 1) := by
  refine ⟨hn, fun _ => Nat.zero_lt_one, ⟨le_rfl, zero_lt_one⟩, ?_, rfl, ?_, ?_⟩
  · refine ⟨⟨convex_Ico _ _, ?_⟩, fun _ _ _ _ _ => le_rfl⟩
    intro x hx y hy a b ha hb hab
    simp
  · intro i
    refine ⟨by simp [widths], ?_, ⟨convex_Ico _ _, ?_⟩, ?_⟩
    · intro x hx
      exact sub_pos.mpr ((mul_le_of_le_one_left hx.1 (d.hb i).2).trans_lt hx.2)
    · intro x hx y hy a b ha hb hab
      simp only [widths, smul_eq_mul]
      linarith only [hab]
    · intro x hx y hy hxy
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (d.hb i).1) _
  · change IntegrableOn _ (Ico (0 : ℝ) 1)
    apply IntegrableOn.mono_set _ Ico_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold widths
    fun_prop

private theorem not_shape (hn : 2 ≤ n) (hp : ∀ i, 0 < d.b i) :
    ¬ Shape (.finite 1) (fun _ => 0) (widths d) (fun _ => 1) := by
  have hx : (1/2 : ℝ) ∈ (Length.finite 1).axis := by
    change (1/2 : ℝ) ∈ Ico (0 : ℝ) 1
    constructor <;> norm_num
  have hw (i : Fin n) : widths d (1/2) i < 1 := by
    unfold widths
    linarith [hp i]
  rintro ⟨b, _, _, hc | ⟨j, _, hj⟩⟩
  · let i : Fin n := ⟨0, by omega⟩
    exact (hw i).ne (hc _ hx i)
  · have : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
    obtain ⟨i, hi⟩ := exists_ne j
    exact (hw i).ne (by simpa only [ite_eq_right hi] using hj _ hx i)

/-- Pass from the half-open profile axis to the interval integral in Data.raw. -/
private theorem integral_eq (ht : d.t = 0) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    (∫ x in (profile d).L.tail 0, (profile d).h x * f x) = d.raw g := by
  change (∫ x in Ico (0 : ℝ) 1, (profile d).h x * f x) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    Data.raw, ht, zero_add]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  have hz : d.z x = x := by simp [Data.z, ht, max_eq_left hx.1]
  have hh : (profile d).h x = d.h₀ x := by
    simp [profile, scaleProfile, axialDensity, widths, Data.h₀]
  change (profile d).h x * f x = g x * d.h x
  rw [hh, hfg x hx, Data.h, hz, mul_comm]

private theorem mass_eq (ht : d.t = 0) : (profile d).mass 0 = d.p := by
  simpa only [Profile.mass, Data.p, mul_one] using
    integral_eq d ht (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)

private theorem avg_eq (ht : d.t = 0) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    (profile d).avg 0 f = d.avg g := by
  rw [Profile.avg, Data.avg, mass_eq d ht, integral_eq d ht f g hfg]

private theorem det_eq (ht : d.t = 0) : ((profile d).A 0).det = ∏ i, d.A i := by
  have hm : ((profile d).A 0).det =
      ∏ i, ((profile d).avg 0 (fun x => (widths d x i)^2)) ^ (1 : ℕ) :=
    Scales.avg_matrix (L := .finite 1) (V := fun _ => 0) (f := widths d)
      (dims := fun _ => 1) (slots n)
  rw [hm]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_one, Data.A]
  apply avg_eq d ht
  intro x hx
  simp [widths, Data.w, Data.z, ht, max_eq_left hx.1]

private theorem lhs_eq (ht : d.t = 0) :
    (profile d).lhs = 3 * d.Q * ∏ i, d.A i := by
  have hq : (profile d).avg 0 (fun t => t^2) = d.Q :=
    avg_eq d ht _ _ (fun _ _ => rfl)
  rw [Profile.lhs, hq, det_eq d ht]

private theorem rhs_eq (ht : d.t = 0) : (profile d).rhs = d.p ^ 2 := by
  have hv : (profile d).avg 0 (profile d).V = 0 := by
    change (profile d).avg 0 (fun _ => 0) = 0
    simp [Profile.avg]
  rw [Profile.rhs, hv, mul_zero, Real.exp_zero, mul_one, mass_eq d ht]

private theorem strict (hn : 2 ≤ n) (hp : ∀ i, 0 < d.b i) :
    (profile d).lhs < (profile d).rhs := by
  obtain ⟨_, hle, heq⟩ := (scales d (by omega)).ratio (slots n)
  exact lt_of_le_of_ne hle (fun he => not_shape d hn hp (heq.mp he))

end ZeroTime

/-- At zero bend time the one-dimensional blocks have affine widths.
Two positive slopes rule out both equality shapes in the profile comparison. -/
theorem zero_t (hn : 2 ≤ n) (hp : ∀ i, 0 < d.b i) (ht : d.t = 0) : d.R d.b < 1 := by
  have h := ZeroTime.strict d hn hp
  rw [ZeroTime.lhs_eq d ht, ZeroTime.rhs_eq d ht] at h
  have hr : d.r = 0 := by simp [Data.r_eq, Data.delta, ht]
  rw [Data.R, hr, mul_zero, zero_mul, add_zero, mul_one, div_mul_eq_mul_div]
  exact (div_lt_one (pow_pos d.p_pos _)).mpr h

end Fibers.BendVary
