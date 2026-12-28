-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.TVScalarLaw

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Real

namespace Fibers.TVScalar

open Stability

variable {d : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

private theorem cube_flow (L : ℝ) {u w : ℝ → ℝ} (hu : Flow L u w) :
    Flow L (fun x => u x ^ 2 * u x) (fun x => 2 * u x * w x * u x + u x ^ 2 * w x) :=
  hu.sq.mul hu

/-- A density bounded by one has second moment at least 1/3. -/
theorem original_id (P : HalfProfile L V f) (j : Fin d) :
    1 / 3 ≤ square (Stability.base L V f) id := by
  have W := width P j
  have hu := Flow.integral W.int
  have hv := Flow.integral (W.int.continuousOn_mul (show
    ContinuousOn (fun x : ℝ => x ^ 2) (uIcc 0 L) by fun_prop))
  have hd := (cube_flow L hu).le (hv.scale 3) le_rfl P.len.le le_rfl fun x hx => by
    have hl := hu.mono le_rfl hx.1.le hx.2.le fun t ht =>
      (W.density_pos t ⟨ht.1,ht.2.trans hx.2⟩).le
    have hr := hu.le (Flow.ident L) le_rfl hx.1.le hx.2.le fun _ ht =>
      density_le P ⟨ht.1.le,ht.2.trans hx.2⟩
    simp only [prim_zero,sub_zero] at hl hr
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hr 2) (W.density_pos x hx).le]
  simp only [P.mass,prim_zero] at hd
  unfold square Stability.base
  rw [W.expectation]
  simp only [id_eq]
  linarith only [hd]

theorem original_f (P : HalfProfile L V f) (j : Fin d) :
    1 / 2 ≤ square (Stability.base L V f) (f j) := by
  rw [Width.sq_eq]
  exact one_div_le_one_div_of_le (by linarith [(delta_bounds P j).1])
    (by linarith [(delta_bounds P j).2])

private theorem id_range (x : ℝ) (hx : x ∈ Ioo 0 L) :
    x ^ 2 ∈ Icc (0:ℝ) (L ^ 2) :=
  ⟨sq_nonneg _, pow_le_pow_left₀ hx.1.le hx.2.le 2⟩

private theorem f_range (P : HalfProfile L V f) (j : Fin d) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    f j x ^ 2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (P.pos j x (Ioo_subset_Ico_self hx)).le
    (f_le_one P j (Ioo_subset_Ico_self hx))⟩

private theorem f_cont (P : HalfProfile L V f) (j : Fin d) :
    ContinuousOn (fun x => f j x ^ 2) (Ioo 0 L) := by
  have hc := (P.conc j).continuousOn_interior
  rw [interior_Ico] at hc
  exact hc.pow 2

variable {j : Fin d}

theorem id_error (P : HalfProfile L V f) (C : Cut L V f j b) :
    |square (B b (f j)) id - square (Stability.base L V f) id| ≤ 2 * L ^ 2 * Δ L V f j :=
  expectation_error (g := fun x => x ^ 2) P C (by fun_prop) id_range

theorem f_error (P : HalfProfile L V f) (C : Cut L V f j b) :
    |square (B b (f j)) (f j) - square (Stability.base L V f) (f j)| ≤ 2 * Δ L V f j := by
  simpa only [square,mul_one] using expectation_error P C (f_cont P j) (f_range P j)

/-- Uniform lower bounds at the actual scale b. They remain useful even if Δ
is too large for the additive moment comparison to give positivity. -/
theorem slice_id (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    b ^ 2 / 48 ≤ square (B b (f j)) id := by
  have hf := Flow.integral ((int_width P j).continuousOn_mul (show
    ContinuousOn (fun x : ℝ => x ^ 2) (uIcc 0 L) by fun_prop))
  have ha := (cube_flow L (Flow.ident L)).le (hf.scale 6) le_rfl
    (half_pos hb.1).le ((half_lt_self hb.1).le.trans hb.2) fun x hx => by
      linarith only [mul_le_mul_of_nonneg_left (half_le_f P j hb hx) (sq_nonneg x)]
  have hc := hf.mono (half_pos hb.1).le (half_lt_self hb.1).le hb.2 fun x hx =>
    mul_nonneg (sq_nonneg x) (P.pos j x
      ⟨(half_pos hb.1).le.trans hx.1.le,hx.2.trans_le hb.2⟩).le
  rw [square,B_expectation P j hb,le_div_iff₀ (s_pos P j hb)]
  simp only [id_eq]
  simp only [prim_zero] at ha
  linarith only [ha,hc,mul_le_mul_of_nonneg_left (s_bounds P j hb).2 (sq_nonneg b)]

theorem slice_f (P : HalfProfile L V f) (j : Fin d) (hb : b ∈ Ioc 0 L) :
    1 / 16 ≤ square (B b (f j)) (f j) := by
  have hf := weighted_flow P.len (int_width P j) (f_cont P j) (f_range P j)
  have ha := (Flow.ident L).le (hf.scale 8) le_rfl (half_pos hb.1).le
    ((half_lt_self hb.1).le.trans hb.2) fun x hx => by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (half_le_f P j hb hx) 3]
  have hc := hf.mono (half_pos hb.1).le (half_lt_self hb.1).le hb.2 fun x hx =>
    mul_nonneg (sq_nonneg (f j x)) (P.pos j x
      ⟨(half_pos hb.1).le.trans hx.1.le,hx.2.trans_le hb.2⟩).le
  rw [square,B_expectation P j hb,le_div_iff₀ (s_pos P j hb)]
  simp only [prim_zero] at ha
  linarith only [ha,hc,(s_bounds P j hb).2]

end Fibers.TVScalar
