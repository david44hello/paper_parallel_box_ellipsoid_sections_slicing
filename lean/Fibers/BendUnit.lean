-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.BendUnit

-- Starting from the displayed factorization of R in §6.
noncomputable section

def P (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

def d (n : ℕ) : ℝ :=
  2 / ((n : ℝ) + 3)

def B₀ (n : ℕ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) - 1) /
    (((n : ℝ) + 2) * ((n : ℝ) + 3))

def H (n : ℕ) (v : ℝ) : ℝ :=
  1 + 4 * ((n : ℝ) - 1) * v /
      (((n : ℝ) + 2) * ((n : ℝ) + 3)) +
    3 * (n : ℝ) * ((n : ℝ) - 1) * v ^ 2 /
      ((n : ℝ) + 2) ^ 2 +
    B₀ n * ((n : ℝ) - 1) / ((n : ℝ) + 2) *
      (v ^ 3 - v ^ 4 / (2 * ((n : ℝ) + 3)))

def R (n : ℕ) (v : ℝ) : ℝ :=
  (1 - d n * v) ^ (n - 1) * H n v

def H' (n : ℕ) (v : ℝ) : ℝ :=
  4 * ((n : ℝ) - 1) /
      (((n : ℝ) + 2) * ((n : ℝ) + 3)) +
    3 * (n : ℝ) * ((n : ℝ) - 1) * (2 * v) /
      ((n : ℝ) + 2) ^ 2 +
    B₀ n * ((n : ℝ) - 1) / ((n : ℝ) + 2) *
      (3 * v ^ 2 - 4 * v ^ 3 / (2 * ((n : ℝ) + 3)))

def F (n : ℕ) (v : ℝ) : ℝ :=
  -1 + (2 + 3 / ((n : ℝ) + 2) - 4 / ((n : ℝ) + 3)) * v +
    ((n : ℝ) - 1) * v ^ 2 * (2 * (n : ℝ) + 5 - v) /
      (((n : ℝ) + 2) * ((n : ℝ) + 3))

def weight (n : ℕ) (v : ℝ) : ℝ :=
  B₀ n * (1 - d n * v) ^ (n - 2) * (1 - v)

@[simp]
theorem R_zero (n : ℕ) : R n 0 = 1 := by
  simp [R, H]

theorem hasDerivAt_H (n : ℕ) (v : ℝ) :
    HasDerivAt (H n) (H' n v) v := by
  have h₂ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v :=
    (hasDerivAt_pow 2 v).congr_deriv (by norm_num)
  have h₃ : HasDerivAt (fun x : ℝ => x ^ 3) (3 * v ^ 2) v :=
    (hasDerivAt_pow 3 v).congr_deriv (by norm_num)
  have h₄ : HasDerivAt (fun x : ℝ => x ^ 4) (4 * v ^ 3) v :=
    (hasDerivAt_pow 4 v).congr_deriv (by norm_num)
  have hlin :=
    ((hasDerivAt_const_mul (x := v) (4 * ((n : ℝ) - 1))).div_const
      (((n : ℝ) + 2) * ((n : ℝ) + 3))).const_add (1 : ℝ)
  have hquad :=
    (h₂.const_mul (3 * (n : ℝ) * ((n : ℝ) - 1))).div_const
      (((n : ℝ) + 2) ^ 2)
  have htail :=
    (h₃.sub (h₄.div_const (2 * ((n : ℝ) + 3)))).const_mul
      (B₀ n * ((n : ℝ) - 1) / ((n : ℝ) + 2))
  exact (hlin.add hquad).add htail

set_option maxHeartbeats 1000000 in
theorem derivative_factor_identity (n : ℕ) (v : ℝ) :
    ((n : ℝ) - 1) * (-d n) * H n v +
      (1 - d n * v) * H' n v =
    B₀ n * (1 - v) * F n v := by
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
  unfold H H' F B₀ d
  field_simp [h₂, h₃]
  ring

theorem hasDerivAt_R {n : ℕ} (hn : 2 ≤ n) (v : ℝ) :
    HasDerivAt (R n) (weight n v * F n v) v := by
  have hbase :
      HasDerivAt (fun x : ℝ => 1 - d n * x) (-d n) v :=
    (hasDerivAt_const_mul (x := v) (d n)).const_sub 1
  have hpow :
      HasDerivAt (fun x : ℝ => (1 - d n * x) ^ (n - 1))
        (((n : ℝ) - 1) * (1 - d n * v) ^ (n - 2) * (-d n)) v := by
    refine (hbase.pow (n - 1)).congr_deriv ?_
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one,
      show n - 1 - 1 = n - 2 by omega]
  have he :
      (1 - d n * v) ^ (n - 1) =
        (1 - d n * v) ^ (n - 2) * (1 - d n * v) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  refine (hpow.mul (hasDerivAt_H n v)).congr_deriv ?_
  change
    ((n : ℝ) - 1) * (1 - d n * v) ^ (n - 2) * (-d n) * H n v +
      (1 - d n * v) ^ (n - 1) * H' n v =
    weight n v * F n v
  rw [he]
  calc
    _ = (1 - d n * v) ^ (n - 2) *
        (((n : ℝ) - 1) * (-d n) * H n v +
          (1 - d n * v) * H' n v) := by ring
    _ = weight n v * F n v := by
      rw [derivative_factor_identity]
      unfold weight
      ring

theorem deriv_R {n : ℕ} (hn : 2 ≤ n) (v : ℝ) :
    deriv (R n) v = weight n v * F n v :=
  (hasDerivAt_R hn v).deriv

theorem B₀_pos {n : ℕ} (hn : 2 ≤ n) : 0 < B₀ n := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  unfold B₀
  exact div_pos
    (mul_pos (mul_pos (by norm_num) hn₀) hn₁)
    (by positivity)

theorem base_pos {n : ℕ} {v : ℝ} (hv : v ≤ 1) :
    0 < 1 - d n * v := by
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hn₃ : 0 < (n : ℝ) + 3 := by positivity
  apply sub_pos.mpr
  unfold d
  rw [div_mul_eq_mul_div, div_lt_one hn₃]
  linarith

theorem weight_pos {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : v < 1) :
    0 < weight n v := by
  unfold weight
  exact mul_pos
    (mul_pos (B₀_pos hn) (pow_pos (base_pos (n := n) hv.le) _))
    (sub_pos.mpr hv)

theorem deriv_R_div {n : ℕ} (hn : 2 ≤ n) {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (R n) v /
        (B₀ n * (1 - d n * v) ^ (n - 2) * (1 - v)) =
      -1 + (2 + 3 / ((n : ℝ) + 2) - 4 / ((n : ℝ) + 3)) * v +
        ((n : ℝ) - 1) * v ^ 2 * (2 * (n : ℝ) + 5 - v) /
          (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  change deriv (R n) v / weight n v = F n v
  rw [deriv_R hn v]
  exact mul_div_cancel_left₀ _ (weight_pos hn hv.2).ne'

theorem strictMonoOn_F {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (F n) (Set.Icc (0 : ℝ) 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 0 ≤ (n : ℝ) - 1 := by linarith
  have hn₃ : 0 < (n : ℝ) + 3 := by positivity
  have hfour : 4 / ((n : ℝ) + 3) < 1 := by
    rw [div_lt_one hn₃]
    linarith
  have hthree : 0 < 3 / ((n : ℝ) + 2) := by positivity
  have hlin :
      0 < 2 + 3 / ((n : ℝ) + 2) - 4 / ((n : ℝ) + 3) := by
    linarith only [hthree, hfour]
  intro x hx y hy hxy
  have hrem : 0 ≤ 2 * (n : ℝ) + 5 - x - y := by
    linarith only [hnR, hx.2, hy.2]
  have hquad :
      x ^ 2 * (2 * (n : ℝ) + 5 - x) ≤
        y ^ 2 * (2 * (n : ℝ) + 5 - y) := by
    apply sub_nonneg.mp
    calc
      0 ≤ (y - x) *
          ((x + y) * (2 * (n : ℝ) + 5 - x - y) + x * y) :=
        mul_nonneg (sub_nonneg.mpr hxy.le)
          (add_nonneg
            (mul_nonneg (add_nonneg hx.1 hy.1) hrem)
            (mul_nonneg hx.1 hy.1))
      _ = y ^ 2 * (2 * (n : ℝ) + 5 - y) -
          x ^ 2 * (2 * (n : ℝ) + 5 - x) := by ring
  unfold F
  apply add_lt_add_of_lt_of_le
  · exact add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left hxy hlin)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc ((n : ℝ) - 1) (x ^ 2),
      mul_assoc ((n : ℝ) - 1) (y ^ 2)]
    exact mul_le_mul_of_nonneg_left hquad hn₁

theorem continuous_R {n : ℕ} (hn : 2 ≤ n) :
    Continuous (R n) :=
  continuous_iff_continuousAt.mpr fun v =>
    (hasDerivAt_R hn v).continuousAt

theorem R_mean_value {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      weight n c * F n c = (R n b - R n a) / (b - a) :=
  exists_hasDerivAt_eq_slope
    (R n) (fun x => weight n x * F n x) hab
    (continuous_R hn).continuousOn
    (fun x _ => hasDerivAt_R hn x)

-- If the left secant has nonnegative slope, strict increase of F
-- forces the right secant to have strictly positive slope.
theorem R_lt_endpoint {n : ℕ} (hn : 2 ≤ n) {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    R n v < R n 0 ∨ R n v < R n 1 := by
  by_cases hleft : R n v < R n 0
  · exact Or.inl hleft
  refine Or.inr ?_
  obtain ⟨x, hx, ex⟩ := R_mean_value hn hv.1
  obtain ⟨y, hy, ey⟩ := R_mean_value hn hv.2
  have hx₁ : x < 1 := hx.2.trans hv.2
  have hy₀ : 0 < y := hv.1.trans hy.1
  have hFx : 0 ≤ F n x := by
    apply (mul_nonneg_iff_of_pos_left (weight_pos hn hx₁)).mp
    rw [ex]
    exact div_nonneg
      (sub_nonneg.mpr (le_of_not_gt hleft))
      (sub_nonneg.mpr hv.1.le)
  have hFxy : F n x < F n y :=
    strictMonoOn_F hn
      ⟨hx.1.le, hx₁.le⟩
      ⟨hy₀.le, hy.2.le⟩
      (hx.2.trans hy.1)
  have hFy : 0 < F n y := lt_of_le_of_lt hFx hFxy
  have hright : 0 < weight n y * F n y :=
    mul_pos (weight_pos hn hy.2) hFy
  rw [ey] at hright
  exact sub_pos.mp
    ((div_pos_iff_of_pos_right (sub_pos.mpr hv.2)).mp hright)

theorem R_lt_one {n : ℕ} (hn : 2 ≤ n)
    (h₁ : R n 1 < 1) {v : ℝ}
    (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    R n v < 1 := by
  rcases lt_or_eq_of_le hv.2 with hv₁ | hv₁
  · rcases R_lt_endpoint hn (v := v) ⟨hv.1, hv₁⟩ with hl | hr
    · simpa only [R_zero] using hl
    · exact hr.trans h₁
  · rw [hv₁]
    exact h₁

def vOfT (n : ℕ) (t : ℝ) : ℝ :=
  P n / (t + P n)

theorem vOfT_mem_Ioc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    vOfT n t ∈ Set.Ioc (0 : ℝ) 1 := by
  have hp : 0 < P n := by
    unfold P
    positivity
  have hs : 0 < t + P n := add_pos_of_nonneg_of_pos ht hp
  unfold vOfT
  exact ⟨div_pos hp hs, (div_le_one hs).mpr (by linarith)⟩

theorem R_vOfT_lt_one {n : ℕ} (hn : 2 ≤ n)
    (h₁ : R n 1 < 1) {t : ℝ} (ht : 0 ≤ t) :
    R n (vOfT n t) < 1 :=
  R_lt_one hn h₁ (vOfT_mem_Ioc n ht)

/-- A fourth-order binomial bound certifies the endpoint without any
dependence on the stability theorem. -/
private def partialSum (a x : ℝ) : ℝ :=
  1+a*x + a*(a-1)*x^2/2 + a*(a-1)*(a-2)*x^3/6 + a*(a-1)*(a-2)*(a-3)*x^4/24

private theorem binomial_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    partialSum n x ≤ (1+x)^n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [Nat.cast_succ,← sub_nonneg,
      show partialSum n x*(1+x) - partialSum ((n:ℝ)+1) x =
        (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)*x^5/24 by unfold partialSum; ring]
    by_cases h : 3 ≤ n
    · have h3 : (3:ℝ) ≤ n := by exact_mod_cast h
      have h2 : (2:ℝ) ≤ n := by linarith
      have h1 : (1:ℝ) ≤ n := by linarith
      positivity
    interval_cases n <;> norm_num

set_option maxHeartbeats 800000 in
private theorem endpoint_poly (m : ℝ) (hm : 0 ≤ m) :
    6 * (m+3)^2 / ((m+4)*(m+5)) < partialSum (m+2) (2/(m+3)) := by
  unfold partialSum
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

theorem endpoint {n : ℕ} (hn : 2 ≤ n) : R n 1 < 1 := by
  have he : H n 1 = (1-d n)*(6*((n:ℝ)+1)^2/((n+2:ℝ)*(n+3:ℝ))) := by
    unfold H d B₀
    field_simp
    ring
  have hb : 1-d n = (1+2/((n:ℝ)+1))⁻¹ := by
    unfold d
    field_simp
    ring
  rw [R, mul_one, he, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n),
    hb, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
  refine lt_of_lt_of_le ?_ (binomial_lower n (by positivity))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast
  convert endpoint_poly m (by positivity) using 1 <;> ring_nf

theorem unit_slope {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    R n (vOfT n t) < 1 :=
  R_vOfT_lt_one hn (endpoint hn) ht

end
end Fibers.BendUnit
