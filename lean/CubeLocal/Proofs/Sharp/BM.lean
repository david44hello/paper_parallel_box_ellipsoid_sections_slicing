-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.Body

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

private def axis (j : Fin n) : Space n := fun i => if i = j then 1 else 0

private theorem both {a b : ℝ} (hp : |a + b| ≤ 1) (hm : |a - b| ≤ 1) :
    |a| + |b| ≤ 1 := by
  obtain ⟨_, _⟩ := abs_le.mp hp
  obtain ⟨_, _⟩ := abs_le.mp hm
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> linarith

private theorem test_axis (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4)
    {y z : Space n} (hy : y ∈ cube n) (hz : z ∈ cube n) (hs : ∑ i, |z i| ≤ 1) :
    (1 - ε) • y + ε • z ∈ cornerCut n ε := by
  refine ⟨(cube_body n).convex hy hz (by linarith) he.le (by ring), ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ∑ i, ((1 - ε) * |y i| + ε * |z i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [abs_mul, abs_of_pos he, abs_of_pos (show 0 < 1 - ε by linarith)]
        using abs_add_le ((1 - ε) * y i) (ε * z i)
    _ ≤ (1 - ε) * n + ε * 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_cube hy) (by linarith))
        (mul_le_mul_of_nonneg_left hs he.le)
    _ ≤ _ := by nlinarith

/-- A frame whose inverse cube lies in the r-fold cut must have a large entry
in each column. -/
private theorem large_entry {A : Frame n} {r t : ℝ}
    (h : dilate r⁻¹ (cube n) ⊆ A '' cornerCut n ε) (ht : 0 < t) (ht' : t < r⁻¹)
    (j : Fin n) : ∃ i, t < |A (axis j) i| := by
  by_contra! hall
  have hm : t⁻¹ • A (axis j) ∈ cube n := by
    apply mem_cube.mpr
    intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht, mul_one]
    exact hall i
  obtain ⟨x, hx, hx'⟩ := h ⟨_, hm, rfl⟩
  have heq : x = r⁻¹ • t⁻¹ • axis j := A.injective (by rw [map_smul, map_smul]; exact hx')
  have hb := (abs_le.mp (mem_cube.mp hx.1 j)).2
  rw [heq] at hb
  simp [axis] at hb
  exact (not_le.mpr ht') ((mul_inv_le_iff₀ ht).mp hb |>.trans_eq (one_mul _))

private theorem distinct_rows (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4)
    {A : Frame n} (h : A '' cornerCut n ε ⊆ cube n)
    {f : Fin n → Fin n} (hf : ∀ j, 3 / 4 < |A (axis j) (f j)|) :
    Function.Injective f := by
  intro j k hjk
  by_contra hne
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 1 - ε := by linarith
  have test (x : Space n) (hx : x ∈ cube n) : |(1 - ε) * A x (f k)| ≤ 1 := by
    have hm := inner (ε := ε) hx ht.le (by linarith) (by nlinarith)
    simpa using mem_cube.mp (h ⟨_, hm, rfl⟩) (f k)
  have hp := test (axis j + axis k) (mem_cube.mpr (by
    intro i
    by_cases hij : i = j
    · subst i; simp [axis, hne]
    · by_cases hik : i = k <;> simp [axis, hij, hik, Ne.symm hne]))
  have hm := test (axis j - axis k) (mem_cube.mpr (by
    intro i
    by_cases hij : i = j
    · subst i; simp [axis, hne]
    · by_cases hik : i = k <;> simp [axis, hij, hik, Ne.symm hne]))
  rw [map_add, Pi.add_apply, mul_add] at hp
  rw [map_sub, Pi.sub_apply, mul_sub] at hm
  have hab := both hp hm
  rw [abs_mul, abs_mul, abs_of_pos ht, ← mul_add] at hab
  have hj := hf j
  rw [hjk] at hj
  nlinarith [hf k]

/-- The point with all coordinates t belongs to the inverse cube. -/
private theorem row_test (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4)
    {A : Frame n} (h : A '' cornerCut n ε ⊆ cube n) {t : ℝ} (ht : 3 / 4 < t)
    (ht' : t ≤ 1) (hl : ∀ j, ∃ i, t < |A (axis j) i|) :
    A (fun _ => t) ∈ cube n := by
  choose f hf using hl
  have hinj := distinct_rows hn he hu h (fun j => ht.trans (hf j))
  apply mem_cube.mpr
  intro i
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hinj i
  let y : Space n := fun _ => 1
  have hy : y ∈ cube n := mem_cube.mpr (by simp [y])
  have hj : axis j ∈ cube n := mem_cube.mpr (by intro i; unfold axis; split <;> norm_num)
  have hs : ∑ i, |axis j i| ≤ 1 := by simp [axis, apply_ite (abs : ℝ → ℝ)]
  have hp := mem_cube.mp (h ⟨_, test_axis hn he hu hy hj hs, rfl⟩) (f j)
  have hm := mem_cube.mp (h ⟨_, test_axis hn he hu hy ((cube_body _).symm _ hj)
    (by simpa using hs), rfl⟩) (f j)
  simp only [map_add, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, mul_neg, ← sub_eq_add_neg] at hp hm
  have hb := both hp hm
  rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos (by linarith : 0 < 1 - ε)] at hb
  rw [show (fun _ : Fin n => t) = t • y by ext; simp [y], map_smul, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < t)]
  have hb' : (1 - ε) * |A y (f j)| ≤ 1 - ε * t := by nlinarith [hf j]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - ε by linarith)
  have hh : ε * (1 + t) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ t by linarith),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hh)]

theorem bm_lower (hn : 2 ≤ n) (he : 0 < ε) (hu : ε < 1 / 4) :
    ε / (3 * n) ≤ bm (cornerCut n ε) - 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let s := ε / (3 * (n : ℝ))
  have hs : 0 < s := by unfold s; positivity
  have hse : 3 * n * s = ε := mul_div_cancel₀ _ (by positivity)
  have hsu : s < 1 / 4 := by nlinarith
  rw [le_sub_iff_add_le, bm]
  apply le_csInf ⟨_, cut_feasible hn he hu⟩
  rintro r ⟨hr, A, h₁, h₂⟩
  change s + 1 ≤ r
  by_contra! hr'
  have ht : 3 / 4 < 1 - s := by linarith
  have ht' : 1 - s < r⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by linarith : 0 < r)]
    nlinarith
  have hm := row_test hn he hu h₂ ht (by linarith)
    (large_entry h₁ (by linarith) ht')
  obtain ⟨x, hx, hx'⟩ := h₁ ⟨_, hm, rfl⟩
  have heq : x = r⁻¹ • (fun _ => 1 - s : Space n) := A.injective (by rw [map_smul]; exact hx')
  have hb := hx.2
  rw [heq] at hb
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hb
  have hl : (n : ℝ) * ((1 - s) * (1 - s)) ≤ n - ε := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn0.le) hb
    exact (mul_le_mul_of_nonneg_right ht'.le (by linarith)).trans (le_abs_self _)
  nlinarith [mul_nonneg hn0.le (sq_nonneg s)]

end Sharp
end CubeLocal
