-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites
public import Fibers.CubicPoly

@[expose] public section

namespace Fibers.Cubic

open Real

/- Retain two terms of the odd logarithm series. The polynomial bounds below
   determine equality, so weak estimates suffice for both series. -/
private theorem log_lower {l : ℝ} (hl : 0 ≤ l) :
    2 * (l / (2 + l)) + 2 / 3 * (l / (2 + l)) ^ 3 ≤ log (1 + l) := by
  have hs := Real.hasSum_log_one_add hl
  have h := hs.summable.sum_le_tsum (Finset.range 2) (by intro i _; positivity)
  rw [hs.tsum_eq, add_comm l 2] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem exp_lower {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 + b + b ^ 2 / 2 + b ^ 3 / 6 + c ≤ exp (b + c) := by
  have h := Real.sum_le_exp_of_nonneg (add_nonneg hb hc) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h₂ : b ^ 2 ≤ (b + c) ^ 2 := by gcongr; linarith
  have h₃ : b ^ 3 ≤ (b + c) ^ 3 := by gcongr; linarith
  linarith

private theorem power_lower {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) :
    (1 + l) * exp (2 * (x - l) / (2 + l) + 2 * (x - l) * l ^ 2 / (3 * (2 + l) ^ 3)) ≤
      if l = 0 then exp x else (1 + l) ^ (x / l) := by
  split_ifs with h
  · subst l
    norm_num
  have hp : 0 < l := lt_of_le_of_ne hl (Ne.symm h)
  have hone : 0 < 1 + l := by positivity
  have hlog := mul_le_mul_of_nonneg_left (log_lower hl) (div_nonneg (sub_nonneg.mpr hlx) hl)
  rw [Real.rpow_def_of_pos hone, ← Real.exp_log hone, ← Real.exp_add, Real.log_exp,
    Real.exp_le_exp]
  calc
    _ = log (1 + l) + (x - l) / l *
        (2 * (l / (2 + l)) + 2 / 3 * (l / (2 + l)) ^ 3) := by field_simp
    _ ≤ log (1 + l) + (x - l) / l * log (1 + l) := add_le_add_right hlog _
    _ = _ := by field_simp; ring

/- With m = 1 the paper's F₀ has numerator C and denominator 3(2+l)³. -/
private theorem F_lower {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) :
    C 1 l x / (3 * (2 + l) ^ 3) ≤
      if l = 0 then exp x else (1 + l) ^ (x / l) := by
  have hw := sub_nonneg.mpr hlx
  let b := 2 * (x - l) / (2 + l)
  let c := 2 * (x - l) * l ^ 2 / (3 * (2 + l) ^ 3)
  have h := exp_lower (b := b) (c := c) (by unfold b; positivity) (by unfold c; positivity)
  refine le_trans ?_ (power_lower hl hlx)
  calc
    _ = (1 + l) * (1 + b + b ^ 2 / 2 + b ^ 3 / 6 + c) := by
      unfold C Y b c
      rw [mul_one]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem vanish {u v d : ℝ} (h : u ^ 12 + v ^ 12 ≤ d) (hd : d = 0) :
    u = 0 ∧ v = 0 := by
  have hu : 0 ≤ u ^ 12 := by positivity
  have hv : 0 ≤ v ^ 12 := by positivity
  exact ⟨eq_zero_of_pow_eq_zero (show u ^ 12 = 0 by linarith),
    eq_zero_of_pow_eq_zero (show v ^ 12 = 0 by linarith)⟩

/- Barycentric coordinates on the three closed triangles, with m = 1.
   On the first triangle, B = 0 forces x - l = 0 and l(1-x)¹¹ = 0.
   On either upper triangle it forces u = v = 0. -/
private theorem cert_bounds {x l : ℝ} (hx : 0 < x) (hx₂ : x ≤ 2)
    (hl : 0 ≤ l) (hl₁ : l ≤ 1) (hlx : l ≤ x) :
    0 < A 1 l x ∧ 0 ≤ B 1 l x ∧ (B 1 l x = 0 → x = 1 ∧ l = 1) := by
  have hx₆ : 0 < x ^ 6 := by positivity
  rcases le_total x 1 with h | h
  · have ht := sub_nonneg.mpr h
    have hv := sub_nonneg.mpr hlx
    have p := lower_cert ht hl hv
    rw [show 1 - x + l + (x - l) = 1 by ring, show l + (x - l) = x by ring] at p
    refine ⟨hx₆.trans_le p.1, le_trans (by positivity) p.2, fun hz ↦ ?_⟩
    have hxl : l = x := by
      by_contra hn
      have hv' := sub_pos.mpr (lt_of_le_of_ne hlx hn)
      exact (lt_irrefl (0 : ℝ)) ((lt_of_lt_of_le (by positivity) p.2).trans_eq hz)
    subst l
    have hx₁ : x = 1 := by
      by_contra hn
      have ht' := sub_pos.mpr (lt_of_le_of_ne h hn)
      exact (lt_irrefl (0 : ℝ)) ((lt_of_lt_of_le (by positivity) p.2).trans_eq hz)
    exact ⟨hx₁, hx₁⟩
  rcases le_total (x + l) 2 with hs | hs
  · have p := middle_cert hl (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
    dsimp only at p
    rw [show l + (x - 1) + (2 - (x + l)) = 1 by ring, show 1 + (x - 1) = x by ring] at p
    refine ⟨hx₆.trans_le p.1, le_trans (by positivity) p.2, fun hz ↦ ?_⟩
    obtain ⟨hu, hv⟩ := vanish p.2 hz
    constructor <;> linarith
  · have p := upper_cert (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hs)
    dsimp only at p
    rw [show 2 - x + (1 - l) + (x + l - 2) = 1 by ring,
        show 1 + (1 - l) + (x + l - 2) = x by ring,
        show 2 - x + (x + l - 2) = l by ring] at p
    refine ⟨hx₆.trans_le p.1, le_trans (by positivity) p.2, fun hz ↦ ?_⟩
    obtain ⟨hu, hv⟩ := vanish p.2 hz
    constructor <;> linarith

private theorem root_bound {x l T : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (hT : 0 < T) (hp : 0 ≤ T * (T - x + 1) - x * l) :
    (x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 ≤ T ∧
    ((x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 = T → T * (T - x + 1) - x * l = 0) := by
  have h₁ : 0 ≤ T - x + 1 :=
    nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hx.le hl]) hT
  have hs : √((x - 1) ^ 2 + 4 * x * l) ≤ 2 * T - (x - 1) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨by linarith, fun h ↦ ?_⟩
  have he : √((x - 1) ^ 2 + 4 * x * l) = 2 * T - (x - 1) := by linarith
  have hh := Real.sq_sqrt (show 0 ≤ (x - 1) ^ 2 + 4 * x * l by positivity)
  rw [he] at hh
  linarith

private theorem div_add_T_le {x l : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hC : 0 < C 1 l x) :
    6 / (if l = 0 then exp x else (1 + l) ^ (x / l)) + A 1 l x / C 1 l x ≤
      6 - 4 * x + x ^ 2 + x * l := by
  have hA : A 1 l x = (6 - 4 * x + x ^ 2 + x * l) * C 1 l x - 18 * (2 + l) ^ 3 := by
    unfold A C
    rw [mul_one]
    ring
  calc
    _ ≤ 6 / (C 1 l x / (3 * (2 + l) ^ 3)) + A 1 l x / C 1 l x :=
      add_le_add_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (F_lower hl hlx)) _
    _ = _ := by
      rw [hA]
      field_simp
      ring

/-- Lemma 2.2. The scalar estimate, with both directions of the equality criterion. -/
theorem cubic {x l : ℝ} (hx : 0 ≤ x) (hx₂ : x ≤ 2) (hl : 0 ≤ l)
    (hl₁ : l ≤ 1) (hlx : l ≤ x) :
    let F := if l = 0 then exp x else (1 + l) ^ (x / l)
    6 / F + (x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 ≤ 6 - 4 * x + x ^ 2 + x * l ∧
    (6 / F + (x - 1 + √((x - 1) ^ 2 + 4 * x * l)) / 2 = 6 - 4 * x + x ^ 2 + x * l ↔
      (x = 0 ∧ l = 0) ∨ (x = 1 ∧ l = 1)) := by
  dsimp only
  rcases hx.eq_or_lt with h | hp
  · have hl0 : l = 0 := by linarith
    subst x l
    norm_num
  obtain ⟨hA, hB, hzero⟩ := cert_bounds hp hx₂ hl hl₁ hlx
  have hC : 0 < C 1 l x := by
    have hw := sub_nonneg.mpr hlx
    unfold C Y
    positivity
  let T := A 1 l x / C 1 l x
  have hpoly : T * (T - x + 1) - x * l = B 1 l x / C 1 l x ^ 2 := by
    unfold T B
    field_simp
    ring
  have hT : 0 < T := div_pos hA hC
  have hnonneg : 0 ≤ T * (T - x + 1) - x * l := by
    rw [hpoly]
    exact div_nonneg hB (sq_nonneg _)
  obtain ⟨hroot, heq⟩ := root_bound hp hl hT hnonneg
  have hsum : 6 / (if l = 0 then exp x else (1 + l) ^ (x / l)) + T ≤
      6 - 4 * x + x ^ 2 + x * l := div_add_T_le hl hlx hC
  refine ⟨le_trans (add_le_add_right hroot _) hsum, ?_, ?_⟩
  · intro h
    have hz := heq (by linarith only [h, hroot, hsum])
    rw [hpoly] at hz
    exact Or.inr (hzero ((div_eq_zero_iff.mp hz).resolve_right (by positivity)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Fibers.Cubic
