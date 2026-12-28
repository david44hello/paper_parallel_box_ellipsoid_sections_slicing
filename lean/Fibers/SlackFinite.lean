-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SlackPath
public import Fibers.Stability

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.Slack

open Fibers.Global Fibers.Clock
open scoped Topology Matrix

variable {d : ℕ} {L x y : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

namespace Box
variable (P : Stability.HalfProfile L V f) (j : Fin d)

include P j

theorem avg_zero (g : ℝ → ℝ) :
    (box L V f).avg 0 g = ∫ t, g t ∂Stability.base L V f := by
  have hw := P.profile.width j
  have he : (∫ t, g t ∂Stability.base L V (Stability.completed L f)) =
      Stability.prim (fun t => g t * Stability.density V (Stability.completed L f) t) L :=
    hw.expectation g
  rw [Stability.HalfProfile.base_eq] at he
  rw [he, Profile.avg, mass P, div_one, Stability.prim,
    intervalIntegral.integral_of_le P.len.le, integral_Ioc_eq_integral_Ioo]
  change (∫ t in Ico (0:ℝ) L, Stability.density V f t * g t) = _
  rw [integral_Ico_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Stability.HalfProfile.density_eq ht, mul_comm]

theorem delta_zero (i : Fin d) :
    (curve L V f).δ 0 i = Stability.delta (Stability.base L V f) (f i) := by
  change increments L V f 0 i = _
  rw [increments, clock_zero (regular P j), deltaAt, P.init, one_pow, avg_zero P j]
  rfl

theorem star_zero :
    (curve L V f).Dstar 0 = 2 * (∫ t, V t ∂Stability.base L V f) := by
  rw [star_eq P j le_rfl, clock_zero (regular P j), avg_zero P j, P.zero, sub_zero]

theorem xi_zero : (curve L V f).ξ 0 = Stability.xi (Stability.base L V f) V f := by
  simp only [Path.ξ, Path.η, delta_zero P j, star_zero P j, Stability.xi, add_comm]

theorem second_zero : (curve L V f).q 0 = Stability.square (Stability.base L V f) id := by
  have he : (box L V f).z 0 = 1 := by
    rw [Profile.z, mass P]
    simp [box, Stability.density, P.init, P.zero]
  simp only [curve, Tail.path, Profile.tailData, Function.comp_apply, clock_zero (regular P j),
    he, zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_pow, div_one,
    avg_zero P j]
  rfl

theorem log_zero : log ((curve L V f).P 0 / (3 * (curve L V f).q 0)) =
    Stability.centeredGap (Stability.base L V f) V f := by
  simp only [prod_formula (diagonal P j).reg le_rfl, star_zero P j, delta_zero P j,
    second_zero P j, Stability.centeredGap, Stability.v]

end Box

/-- Section 5, equation (stabinitial) for the normalized half-open profile.
The only condition on the distinguished index is maximality at time zero. -/
theorem stabinitial (P : Stability.HalfProfile L V f) (j : Fin d)
    (hmax : ∀ i, Stability.delta (Stability.base L V f) (f i) ≤
      Stability.delta (Stability.base L V f) (f j)) :
    Stability.initial (Stability.xi (Stability.base L V f) V f)
        (Stability.delta (Stability.base L V f) (f j)) ≤
      constant * Stability.centeredGap (Stability.base L V f) V f := by
  have hq : 0 < (curve L V f).q 0 := by
    rw [Box.second_zero P j]
    exact P.square_id j
  have h := initial_slack (Box.diagonal P j) hq (j := j) (fun i => by
    rw [Box.delta_zero P j i, Box.delta_zero P j j]
    exact hmax i)
  rwa [Box.xi_zero P j, Box.delta_zero P j, Box.log_zero P j] at h

theorem max_exists (hd : 0 < d) (μ : Measure ℝ) (f : Fin d → ℝ → ℝ) :
    ∃ j, ∀ i, Stability.delta μ (f i) ≤ Stability.delta μ (f j) := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => Stability.delta μ (f i))
    ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  exact ⟨j,fun i => h i (Finset.mem_univ i)⟩

theorem stabres (hd : 0 < d) (P : Stability.HalfProfile L V f) :
    ∑ i, (⨅ c : ℝ, ∫ x, (1 - f i x - c * x) ^ 2 ∂Stability.base L V f) ≤
      3 * constant * Stability.centeredGap (Stability.base L V f) V f := by
  obtain ⟨j, hj⟩ := max_exists hd (Stability.base L V f) f
  exact P.stabres j (stabinitial P j hj)

variable {θ : ℝ} {m : Fin d → ℝ → ℝ}

theorem center_cost (hd : 0 < d) (P : Stability.HalfProfile L V f)
    (C : Stability.Curvature L θ f m) :
    Stability.centeredGap (Stability.base L V f) V f -
      Stability.gap (Stability.base L V f) V f m ∈
    Icc 0 (6 * (3 * constant) * θ ^ 2 * Stability.centeredGap (Stability.base L V f) V f) := by
  obtain ⟨j, hj⟩ := max_exists hd (Stability.base L V f) f
  exact P.comparison C j (stabinitial P j hj)

/-- One common curvature threshold for every finite length and dimension. -/
theorem stability :
    ∃ θ ∈ Ioc (0:ℝ) 1, ∀ {d : ℕ} {L : ℝ} {V : ℝ → ℝ} {f m : Fin d → ℝ → ℝ},
      0 < d → Stability.HalfProfile L V f → Stability.Curvature L θ f m →
      0 ≤ Stability.centeredGap (Stability.base L V f) V f ∧
      Stability.centeredGap (Stability.base L V f) V f / 2 ≤
        Stability.gap (Stability.base L V f) V f m ∧
      (Stability.gap (Stability.base L V f) V f m = 0 ↔ Stability.Extremal L V f m) := by
  obtain ⟨th,ha,hb⟩ := Stability.exists_threshold constant constant_pos
  refine ⟨th, ha, ?_⟩
  intro n b W g c hn P C
  obtain ⟨j,hj⟩ := max_exists hn (Stability.base b W g) g
  have hs := stabinitial P j hj
  obtain ⟨h1,h2⟩ := P.half_gap C j constant_pos hs hb
  exact ⟨h1,h2,P.gap_eq_zero_iff C j constant_pos hs hb⟩

end Fibers.Slack
