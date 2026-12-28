-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterCov
public import Fibers.BendCenterAttain
public import Fibers.BendCenterExplicit

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

open LogConcaveEntropy278

theorem entropy_uniform {K : Set (Vec n)} (hk : IsCompact K) (hV : 0 < volume.real K) :
    entropy volume (uniform K) = Real.log (volume.real K) := by
  let c := (volume.real K)⁻¹
  have e (x : Vec n) : uniform K x * Real.log (uniform K x) =
      K.indicator (fun _ => c * Real.log c) x := by
    by_cases hx : x ∈ K <;> simp [uniform,c,hx]
  unfold entropy
  simp_rw [e]
  rw [integral_indicator_const _ hk.measurableSet, smul_eq_mul]
  unfold c
  rw [Real.log_inv, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul, neg_neg]

theorem exp_gap {K : Set (Vec n)} (hk : IsCompact K) (hV : 0 < volume.real K)
    (hd : 0 < (Affine.cov (uniform K)).det) :
    Real.exp (-G (uniform K)) = 12^n * (Affine.cov (uniform K)).det / volume.real K ^ 2 := by
  unfold G gap
  rw [entropy_uniform hk hV, Fintype.card_fin,
    show -(2 * Real.log (volume.real K) - (n:ℝ) * Real.log 12 -
      Real.log (Affine.cov (uniform K)).det) = n * Real.log 12 +
        Real.log (Affine.cov (uniform K)).det - 2 * Real.log (volume.real K) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 12),
    Real.exp_log hd, two_mul, Real.exp_add, Real.exp_log hV, sq]

namespace Data
variable (d : Data n) {m : ℝ → Vec n}

theorem exp_eq (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m))
    {a η : Vec n} (hf : d.Form m a η) : Real.exp (-G (uniform (d.K m))) = d.R η := by
  have hv := d.volume_eq hk hs
  have hp := d.p_pos
  have hd : (Affine.cov (uniform (d.K m))).det = (d.blocks a η).det := by
    rw [← Matrix.det_submatrix_equiv_self splitFin, d.covariance hk hs hf]
  rw [exp_gap hk (by rw [hv]; positivity) (by rw [hd]; exact d.det_pos a η),
    hd, det_blocks, hv, R, show (12:ℝ) = 2^2 * 3 by norm_num, mul_pow,
    mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2, pow_succ (3:ℝ)]
  field_simp

theorem exp_center (η : Vec n) (hη : ∀ i, |η i| ≤ d.b i) :
    Real.exp (-G (uniform (d.K (d.center η)))) = d.R η :=
  d.exp_eq (d.center_compact η hη) (d.center_symm η) (d.center_form η)

theorem bendmax (ho : d.Odd m) (hk : Body (d.K m)) (hs : Symmetric (d.K m)) :
    Real.exp (-G (uniform (d.K m))) ≤ d.R d.b := by
  obtain ⟨a,η,hf,hη⟩ := d.form_exists hk.2.1 ho
  rw [d.exp_eq hk.1 hs hf]
  exact d.R_le η hη

theorem maximum :
    IsGreatest {r | ∃ m, d.Odd m ∧ Body (d.K m) ∧ Symmetric (d.K m) ∧
      Real.exp (-G (uniform (d.K m))) = r} (d.R d.b) := by
  have hb (i : Fin n) : |d.b i| ≤ d.b i := (abs_of_nonneg (d.hb i).1).le
  refine ⟨⟨d.center d.b, d.center_odd _, d.center_body _ hb, d.center_symm _,
    d.exp_center _ hb⟩, ?_⟩
  rintro _ ⟨m, ho, hk, hs, rfl⟩
  exact d.bendmax ho hk hs

theorem strict {a η : Vec n} (hf : d.Form m a η) (hη : ∀ i, |η i| ≤ d.b i)
    (hk : IsCompact (d.K m)) (hs : Symmetric (d.K m)) (ht : 0 < d.t)
    {i : Fin n} (hi : |η i| < d.b i) :
    Real.exp (-G (uniform (d.K m))) < d.R d.b := by
  rw [d.exp_eq hk hs hf]
  exact d.R_lt η ht hη hi

theorem gap_pos_last (hn : 2 ≤ n) (i : Fin n) (hi : d.b i ∈ Ioo (0:ℝ) 1)
    (hh : ∀ j, j ≠ i → d.b j = 1) (ho : d.Odd m)
    (hk : Body (d.K m)) (hs : Symmetric (d.K m)) : 0 < G (uniform (d.K m)) := by
  have h := (d.bendmax ho hk hs).trans_lt (d.last_case hn i hi hh)
  simpa using Real.exp_lt_one_iff.mp h

end Data

end Fibers.BendCenter
