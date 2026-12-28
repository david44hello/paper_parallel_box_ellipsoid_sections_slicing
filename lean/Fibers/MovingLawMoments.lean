-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.MovingLawEntropy
public import Fibers.BlocksLawCov

@[expose] public section
noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278

namespace Fibers.MovingLaw

variable {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

local notation "Z" => weighted (movingSet (Length.finite b) f m) V
local notation "μ" => Stability.base b V (fun i t => f t i)
local notation "v" => Stability.v μ (fun i t => f t i)
local notation "M" => (fun (i : Fin n) (t : ℝ) => m t i)

/-- Reindex to match the analytic block matrix, with a singleton axial block. -/
def slots (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩ | i) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

variable (p : Stability.HalfProfile b V (fun i t => f t i))
  (h : Compatible (.finite b) f m)

include p in
theorem width_mem (i : Fin n) : MemLp (fun t => f t i) 2 μ := by
  have hi : MemLp (Stability.completed b (fun i t => f t i) i) 2
      (Stability.base b V (Stability.completed b (fun i t => f t i))) :=
    (p.profile.width i).mem_width
  rw [Stability.HalfProfile.base_eq] at hi
  apply hi.ae_eq
  filter_upwards [p.supp i] with t ht
  exact Stability.HalfProfile.completed_eq i (Ioo_subset_Ico_self ht)

include p in
theorem v_pos (i : Fin n) : 0 < v i := by
  have hi := p.profile.v_pos i
  rwa [Stability.HalfProfile.base_eq, Stability.v, p.delta_eq] at hi

include p h

theorem curvature : Stability.Curvature b 1 (fun i t => f t i) M := by
  apply Stability.Curvature.of_concavity
  · intro i
    have he := congrFun (h.1 0 (by rw [abs_zero]; exact ⟨le_rfl, p.len⟩)) i
    simp only [neg_zero, Pi.neg_apply] at he
    linarith
  · intro i
    have hs : Ico 0 b ⊆ {x : ℝ | |x| ∈ (Length.finite b).axis} :=
      fun x hx => by rw [mem_ofPred_eq, abs_of_nonneg hx.1]; exact hx
    apply ((h.2 i).1.subset hs (convex_Ico _ _)).congr
    intro x hx
    simp [abs_of_nonneg hx.1]
  · intro i
    have hs : Ico 0 b ⊆ {x : ℝ | |x| ∈ (Length.finite b).axis} :=
      fun x hx => by rw [mem_ofPred_eq, abs_of_nonneg hx.1]; exact hx
    apply ((h.2 i).2.subset hs (convex_Ico _ _)).congr
    intro x hx
    simp [abs_of_nonneg hx.1]

theorem center_mem (i : Fin n) : MemLp (fun t => m t i) 2 μ := by
  have hi := p.profile.center_mem (Stability.HalfProfile.curvature (curvature p h)) i
  rwa [Stability.HalfProfile.base_eq] at hi

theorem cov_entry (i j : Fin (n+1)) :
    Affine.cov Z i j = ∫ z, z i * z j * Z z := by
  rw [Affine.cov, Matrix.of_apply, mean_zero p h]
  simp only [sub_zero]

theorem cov_axis : Affine.cov Z 0 0 = Stability.square μ id := by
  rw [cov_entry p h]
  have hi := Affine.integrable_coord_mul (law p h) (second_moments p h) 0 0
  have he := integral_head p h (fun t => t^2) (by simpa only [head, sq_abs, ← sq] using hi)
  simp only [head, sq_abs] at he
  simpa only [id_eq, sq, Stability.square] using he

theorem cov_cross (i : Fin n) :
    Affine.cov Z 0 i.succ = Stability.moment μ (fun t => m t i) := by
  rw [cov_entry p h]
  have hi := Affine.integrable_coord_mul (law p h) (second_moments p h) 0 i.succ
  rw [integral_eq_base p hi (1/2) (fun t => t * m t i)]
  · rw [Stability.moment]
    ring
  · intro x hx
    have he : x * m x i = |x| * m |x| i := by
      rcases le_total 0 x with hx' | hx'
      · rw [abs_of_nonneg hx']
      · rw [abs_of_nonpos hx', h.1 x hx, Pi.neg_apply, neg_mul_neg]
    simp only [Fin.cons_zero, Fin.cons_succ, weighted_slice p h hx, mul_assoc x,
      integral_const_mul, box_first _ _ _ (fun j => (p.pos j _ hx).le) i,
      mass_factor]
    rw [← mul_assoc, he]
  · intro x hx y
    rw [weighted_out p h hx, mul_zero]

theorem cov_fiber (i j : Fin n) :
    Affine.cov Z i.succ j.succ = (Stability.noise v + Stability.gram μ M) i j := by
  rw [cov_entry p h]
  have hi := Affine.integrable_coord_mul (law p h) (second_moments p h) i.succ j.succ
  rw [integral_eq_base p hi (1/2) (fun t => (if i = j then f t i ^ 2 / 3 else 0) + m t i * m t j)]
  · rw [show (2:ℝ) * (1/2) = 1 by norm_num, one_mul, Matrix.add_apply, Stability.noise,
      Matrix.diagonal_apply, Stability.gram, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      have hm : Integrable (fun t => m t i * m t j) μ :=
        (center_mem p h i).integrable_mul (center_mem p h j)
      rw [integral_add ((width_mem p i).integrable_sq.div_const _) hm, integral_div]
      change Stability.square μ (fun t => f t i) / 3 + _ = _
      rw [Stability.Width.sq_eq μ (fun t => f t i), Stability.v]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    · simp [hij]
  · intro x hx
    have he : m x i * m x j = m |x| i * m |x| j := by
      rcases le_total 0 x with hx' | hx'
      · rw [abs_of_nonneg hx']
      · rw [abs_of_nonpos hx', h.1 x hx, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
    simp only [Fin.cons_succ, weighted_slice p h hx,
      box_second _ _ _ (fun k => (p.pos k _ hx).le) i j, mass_factor, he]
  · intro x hx y
    rw [weighted_out p h hx, mul_zero]

theorem cov_eq :
    (Affine.cov Z).submatrix (slots n) (slots n) = Stability.covariance μ v M := by
  ext a d
  rcases a with ⟨⟩ | i <;> rcases d with ⟨⟩ | j
  · exact cov_axis p h
  · exact cov_cross p h j
  · change Affine.cov Z i.succ 0 = Stability.moment μ (fun t => m t i)
    rw [← cov_cross p h i, cov_entry p h, cov_entry p h]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [mul_comm (z i.succ) (z 0)])
  · exact cov_fiber p h i j

theorem det_eq :
    (Affine.cov Z).det = (Stability.covariance μ v M).det := by
  rw [← Matrix.det_submatrix_equiv_self (slots n), cov_eq p h]

theorem finite (hn : 0 < n) : FiniteLaw Z := by
  have hl := law p h
  have hm := second_moments p h
  refine ⟨hl, hm, (BlocksLaw.cov_psd hl hm).posDef_iff_det_ne_zero.mpr ?_⟩
  let j : Fin n := ⟨0,hn⟩
  have hx := p.mem_id j
  have hp := p.square_id j
  rw [det_eq p h, Stability.covariance_det hx hp (center_mem p h)]
  have hd : (Stability.noise v).PosDef :=
    Matrix.PosDef.diagonal fun i => by have := v_pos p i; positivity
  have hg := Stability.gram_psd fun i => Stability.residual_mem hx (center_mem p h i)
  exact (mul_pos hp (hd.add_posSemidef hg).det_pos).ne'

end Fibers.MovingLaw
