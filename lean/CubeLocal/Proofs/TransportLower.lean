-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Rates

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

/-!
## Sharp lower bounds after optimizing over rotations

On the unscaled cube the deficit D(x) = n - ∑ᵢ xᵢ² lies between the sum of the
coordinate deficits 1 - |xᵢ| and twice that sum. Thus D detects every corner at
once. Pulling the marginals of an arbitrary coupling back to the cut and the
cube, `radial_control` bounds the squared difference of D using the original
transport cost and a squared rescaling error of order a², where a = εⁿ/n!.
Orthogonal maps drop out of this estimate. `test_w2` and `test_transport`
pass it through the two real infima.

For n ≥ 3, the caps of size ε/4 contribute order a ε². In the plane, each
dyadic ramp of width between 4ε and 1/4 detects order a in expectation. The
sum of m ramps has a quadratic penalty of order m by `weight_square` and
`plane_weight`. Using the sum as a single test gives order m a² in squared
cost. Choosing m by `find_scale` gives the logarithm for all small ε.
-/

/-- Rate constants and a radius on which the same example works against
every orientation. They depend on dimension alone. -/
def rateConst (n : ℕ) := if n = 2 then planarConst else highConst n
def window (n : ℕ) := if n = 2 then cutSize start else 1 / geomConst n

theorem rateConst_pos (hn : 2 ≤ n) : 0 < rateConst n := by
  unfold rateConst
  split
  · exact planarConst_pos
  · exact highConst_pos hn

theorem window_pos (hn : 2 ≤ n) : 0 < window n := by
  unfold window
  split
  · exact cutSize_pos _
  · exact one_div_pos.mpr (geomConst_pos hn)

/-- Both arguments of φ will lie in this single interval. -/
theorem rate (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < window n) {v : ℝ} (hl : loss n ε / 24 ≤ v) (hh : v ≤ 3 * n * loss n ε) :
    phi n v ≤ rateConst n * transportSq (unif (iso i ε)) := by
  have hv := (div_pos (loss_pos n he) (by norm_num : (0 : ℝ) < 24)).trans_le hl
  by_cases h : n = 2
  · subst n
    rw [window, ite_eq_left rfl] at hs
    rw [rateConst, ite_eq_left rfl]
    apply plane_rate i he hu hs hv hl
    norm_num at hh
    exact hh
  · rw [window, ite_eq_right h] at hs
    rw [rateConst, ite_eq_right h]
    exact high_rate (by omega) i he hu hs hv hh

theorem iso_gap_bounds (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64) :
    (n : ℝ) / 2 * loss n ε ≤ gap (unif (iso i ε)) ∧
    gap (unif (iso i ε)) ≤ 3 * n * loss n ε := by
  rw [iso_gap hn i he hu]
  exact (estimates hn he (by linarith)).gapBounds hn he hu

/-- Only the TV comparison uses the assumed converse inequality. -/
theorem iso_dist_lower (hU : UpperBound) (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε)
    (hu : ε < 1 / 64) : loss n ε / 24 ≤ distCube (unif (iso i ε)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : distCube (unif (iso i ε)) < 1 / (6 * n : ℝ) := by
    apply ((iso_dist hn i he hu).trans (loss_le_div hn he (by linarith))).trans_lt
    rw [div_lt_div_iff₀ hn' (by positivity)]
    nlinarith
  have hg := (hU n hn _ (iso_body hn i he hu).evenLaw
    (hd.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)))).2 hd.le
  apply le_of_mul_le_mul_left _ hn'
  linarith [(iso_gap_bounds hn i he hu).1]

theorem gap_rate (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < window n) :
    (rateConst n)⁻¹ * phi n (gap (unif (iso i ε))) ≤ transportSq (unif (iso i ε)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := loss_pos n he
  obtain ⟨hl, hh⟩ := iso_gap_bounds hn i he hu
  rw [inv_mul_le_iff₀ (rateConst_pos hn)]
  exact rate hn i he hu hs (by nlinarith) hh

theorem tv_rate (hU : UpperBound) (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (hs : ε < window n) :
    (rateConst n)⁻¹ * phi n (distCube (unif (iso i ε))) ≤ transportSq (unif (iso i ε)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := loss_pos n he
  rw [inv_mul_le_iff₀ (rateConst_pos hn)]
  exact rate hn i he hu hs (iso_dist_lower hU hn i he hu) ((iso_dist hn i he hu).trans
    (by nlinarith))

end TransportLower

open TransportLower in
/-- Sharpness in §9.4, with both rates realized by the same isotropic corner cut.
The comparison holds uniformly over orthogonal images of the cube. -/
theorem transportSharp (hU : UpperBound) : TransportSharp := by
  intro n hn
  refine ⟨(rateConst n)⁻¹, inv_pos.mpr (rateConst_pos hn), ?_⟩
  intro r hr
  let i : Fin n := ⟨0, by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw := window_pos hn
  have ht : 0 < threshold n := by unfold threshold smallLevel eta radius; positivity
  obtain ⟨e, he, hsmall⟩ := exists_between (show (0 : ℝ) <
    min (1 / 64) (min (window n) (min (min r (threshold n)) (r / (3 * n : ℝ)))) by positivity)
  obtain ⟨hu, hsmall'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hs, hsmall''⟩ := lt_min_iff.mp hsmall'
  obtain ⟨hd, hg⟩ := lt_min_iff.mp hsmall''
  have hK := iso_body hn i he hu
  have ha := Sharp.loss_pos n he
  have ha' := Sharp.loss_le hn he (by linarith)
  have hd' := (iso_dist hn i he hu).trans ha'
  obtain ⟨hl, hh⟩ := iso_gap_bounds hn i he hu
  refine ⟨_, hK, hK.evenLaw, iso_cov hn i he hu,
    (div_pos ha (by norm_num)).trans_le (iso_dist_lower hU hn i he hu),
    hd'.trans_lt hd, (mul_pos (by positivity) ha).trans_le hl, ?_,
    tv_rate hU hn i he hu hs, gap_rate hn i he hu hs⟩
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * n)] at hg
  exact hh.trans_lt ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans_lt
    (by linarith))

end CubeLocal
