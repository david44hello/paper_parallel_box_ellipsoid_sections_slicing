-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.TVBound
public import Fibers.FiniteStability
public import Fibers.PlaneCutGeometry

@[expose] public section
noncomputable section

open Set Real MeasureTheory
namespace Fibers.Stability

variable {n : ℕ} {L b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}
local notation "w" => (fun (i : Fin n) (x : ℝ) => f x i)

theorem distance_cube_zero (d : ℕ) : distance (uniform (cube d)) = 0 := by
  rw [Plane.dist_eq,Plane.ref_eq,Plane.uniform_eq]
  exact CubeLocal.cube_dist_zero d

theorem cube_body (d : ℕ) : Body (cube d) := by
  rw [Plane.ref_eq]
  exact (Plane.body_iff.mp (CubeLocal.cube_body d)).1

theorem small_distance (hn : 0 < n) (P : HalfProfile L V w)
    (h : Compatible (.finite L) f m)
    (hh : ∀ x ∈ movingSet (.finite L) f m, ∀ i, |rest x i| ≤ 1) :
    distance (movingDensity (.finite L) V f m) ≤ TVScalar.p L V w 1 := by
  have he := cut_distance hn P h (cube (n+1)) (cube_body _)
    (b := 1) (s := 1) zero_le_one (by rw [Sums.cube_volume,one_mul])
  have hsub : ∀ x ∈ movingSet (.finite L) f m, |head x| < 1 → x ∈ cube (n+1) := by
    intro x hx hx' i
    cases i using Fin.cases with
    | zero => exact hx'.le
    | succ i => exact hh x hx i
  have ht := he hsub
  rw [distance_cube_zero, sub_self,abs_zero] at ht
  linarith

/-- Moment comparison for the truncated planar body, including the
possible extra variance of its moving chord center. -/
def SliceEstimate : Prop :=
  ∀ {d : ℕ} {a b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec d},
    HalfProfile a V (fun i x => f x i) → Compatible (.finite a) f m →
    ∀ j, b ∈ Ioc 0 a →
      G (uniform (PlaneCut.cut b f m j)) ≤ TVScalar.sliceGap b (fun x => f x j)

theorem dominant_distance (hn : 0 < n) (P : HalfProfile L V w)
    (h : Compatible (.finite L) f m)
    (hh : ∀ x ∈ movingSet (.finite L) f m, ∀ i, |rest x i| ≤ 1)
    (j : Fin n) (hb : b ∈ Ioc 0 L) :
    distance (movingDensity (.finite L) V f m) ≤
      (TVScalar.s b (w j) - 1 + 2*TVScalar.p L V w b + |TVScalar.s b (w j)-1|)/2 +
      distance (uniform (PlaneCut.cut b f m j)) := by
  let B := PlaneCut.cut b f m j
  have hp := TVProduct.prism_body j (PlaneCut.body P h j hb)
  have hv : volume.real (TVProduct.prism j B) = TVScalar.s b (w j)*2^(n+1) := by
    rw [TVProduct.prism_volume,show volume.real B = _ from PlaneCut.volume_cut P h j hb,
      show n+1 = n-1+2 by omega,pow_add]
    ring
  refine (cut_distance hn P h _ hp hb.1.le hv ?_).trans
    (add_le_add_right (TVProduct.prism_distance_le j B) _)
  intro x hx hxb
  refine ⟨subset_closure ?_,fun i _ => hh x hx i⟩
  change |(![head x, rest x j]) 0| < b ∧
    |(![head x, rest x j]) 1 - m ((![head x, rest x j]) 0) j| ≤ f |(![head x, rest x j]) 0| j
  exact ⟨hxb,hx.2 j⟩

def linearCost (C : ℝ) := 2 * Slack.constant + C*(1+3300*Slack.constant)

theorem finite_bound (hs : SliceEstimate) {C : ℝ} (hc : 0 < C)
    (hplane : ∀ K : Set (Vec 2), Body K → Symmetric K →
      distance (uniform K) ≤ C * G (uniform K)) : FiniteBound (linearCost C) := by
  intro n L V f m hn P hm
  let v := TVScalar.shearSlope (.finite L) f m
  let m' := sheared 1 v m
  have h := shear_compatible hm v
  have hh : ∀ x ∈ movingSet (.finite L) f m', ∀ i, |rest x i| ≤ 1 := by
    intro x hx i
    have hs' := TVScalar.shear hm ⟨le_rfl,P.len⟩ P.init i hx.1
    have he : |m' (head x) i| ≤ 1 - f |head x| i := by
      simpa only [m',sheared,one_mul,mul_one,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,v] using hs'
    have ha := abs_sub_le (rest x i) (m' (head x) i) 0
    rw [sub_zero,sub_zero] at ha
    linarith only [ha,he,hx.2 i]
  rw [dist_shear v]
  change distance (movingDensity (.finite L) V f m') ≤
    linearCost C * G (weighted (movingSet (.finite L) f 0) V)
  rw [MovingLaw.G_centered_eq P hm hn]
  obtain ⟨j,_,ha | hb⟩ := TVScalar.slicing hn P
  · have hnn := TVScalar.centered_nonneg P j
    exact (small_distance hn P h hh).trans
      (ha.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show 0 ≤ C*(1+3300*Slack.constant) by have := Slack.constant_pos; positivity)) hnn))
  · obtain ⟨_,_,_,b,hb,_,_,_,h₁,h₂⟩ := hb
    have ht := hplane _ (PlaneCut.body P h j hb) (PlaneCut.symmetric h j hb)
    have hg := ht.trans (mul_le_mul_of_nonneg_left ((hs P h j hb).trans h₂) hc.le)
    refine (dominant_distance hn P h hh j hb).trans ((add_le_add h₁ hg).trans ?_)
    unfold linearCost
    exact le_of_eq (by ring)

end Fibers.Stability
