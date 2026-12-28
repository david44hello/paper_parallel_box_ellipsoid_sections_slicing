-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.PlaneNear
public import Fibers.Transport
public import Fibers.MovingLaw
public import Fibers.TVScalar
public import Fibers.TVProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Fibers.Stability
open LogConcaveEntropy278

variable {n : ℕ}

theorem distance_triangle {f g : Vec n → ℝ} (hf : Integrable f) (hg : Integrable g) :
    distance f ≤ totalVariation f g + distance g := by
  rw [Plane.dist_eq,Plane.dist_eq,← sub_le_iff_le_add']
  refine le_ciInf fun A => ?_
  have ht := Plane.triangle hf hg (CubeLocal.frame_cube A).evenLaw.integrable
  unfold totalVariation
  exact sub_le_iff_le_add'.mpr ((CubeLocal.distCube_le f A).trans ht)

/-- A reference law dominates a probability density outside the discarded tail
after multiplication by the volume factor s. Normalizing costs (s-1)₊. -/
theorem tv_domination {f g : Vec n → ℝ} (hf : Law volume f) (hg : Law volume g)
    {B : Set (Vec n)} (hB : MeasurableSet B) {s : ℝ} (hs : ∀ x ∉ B, f x ≤ s*g x) :
    totalVariation f g ≤ (s-1 + 2*(∫ x in B, f x) + |s-1|)/2 := by
  have hfg : Integrable (fun x => |f x-g x|) := (hf.integrable.sub hg.integrable).abs
  have hu : Integrable (fun x => g x-f x) := hg.integrable.sub hf.integrable
  have hv : Integrable (fun x => 2*(B.indicator f x)) := (hf.integrable.indicator hB).const_mul _
  have hw : Integrable (fun x => (s-1+|s-1|)*g x) := hg.integrable.const_mul _
  unfold totalVariation
  refine div_le_div_of_nonneg_right ((integral_mono hfg ((hu.add hv).add hw) ?_).trans_eq ?_) (by norm_num)
  · intro x
    simp only [Pi.add_apply]
    have hp := mul_nonneg (show 0 ≤ s-1+|s-1| by linarith [neg_le_abs (s-1)]) (hg.nonneg x)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      apply abs_le.mpr
      constructor <;> linarith only [hp,hg.nonneg x,hf.nonneg x]
    · rw [indicator_of_notMem hx]
      have ht := mul_le_mul_of_nonneg_right (le_abs_self (s-1)) (hg.nonneg x)
      apply abs_le.mpr
      constructor <;> linarith only [hp,ht,hs x hx]
  · simp only [Pi.add_apply]
    have huv : Integrable (fun x => g x - f x + 2 * B.indicator f x) := hu.add hv
    rw [integral_add huv hw,integral_add hu hv,integral_sub hg.integrable hf.integrable,
      integral_const_mul,integral_const_mul,integral_indicator hB,hf.mass,hg.mass]
    ring

variable {L : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

theorem shear_compatible (h : Compatible (.finite L) f m) (v : Vec n) :
    Compatible (.finite L) f (sheared 1 v m) := by
  constructor
  · intro x hx
    simp [sheared, h.1 x hx]
    abel
  intro i
  constructor
  · refine ⟨(h.2 i).1.1,?_⟩
    intro x hx y hy a c ha hc he
    have hh := (h.2 i).1.2 hx hy ha hc he
    simp only [sheared, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,one_mul] at hh ⊢
    linarith only [hh]
  · refine ⟨(h.2 i).2.1,?_⟩
    intro x hx y hy a c ha hc he
    have hh := (h.2 i).2.2 hx hy ha hc he
    simp only [sheared, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,one_mul] at hh ⊢
    linarith only [hh]

theorem dist_shear (v : Vec n) :
    distance (movingDensity (.finite L) V f m) =
      distance (movingDensity (.finite L) V f (sheared 1 v m)) := by
  have eV : rescale 1 V = V := by funext x; simp [rescale]
  have ef : rescale 1 f = f := by funext x; simp [rescale]
  simpa only [Length.scale,div_one,eV,ef] using (moving_change zero_lt_one v (.finite L) V f m).1

local notation "w" => (fun (i : Fin n) (t : ℝ) => f t i)
theorem cut_distance (hn : 0 < n) (P : HalfProfile L V w) (hm : Compatible (.finite L) f m)
    (K : Set (Vec (n+1))) (hb : Body K) {b s : ℝ} (hb0 : 0 ≤ b)
    (hvol : volume.real K = s*2^(n+1))
    (hs : ∀ x ∈ movingSet (.finite L) f m, |head x| < b → x ∈ K) :
    distance (movingDensity (.finite L) V f m) ≤
      (s - 1 + 2 * TVScalar.p L V w b + |s - 1|) / 2 + distance (Fibers.uniform K) := by
  let Z := movingDensity (.finite L) V f m
  have hZ : Law volume Z := (MovingLaw.finite P hm hn).1
  have hK := (Sums.uniform_law hb.1 (Sums.body_volume_pos hb)).1
  refine (distance_triangle hZ.integrable hK.integrable).trans (add_le_add_left ?_ _)
  have hB : MeasurableSet {x : Vec (n+1) | |head x| ∈ Ici b} :=
    measurableSet_Ici.preimage (measurable_pi_apply (0 : Fin (n+1))).abs
  have he : (∫ x in {x | |head x| ∈ Ici b}, Z x) = TVScalar.p L V w b := by
    rw [show Z = weighted (movingSet (.finite L) f m) V by rfl, MovingLaw.marginal_cut P hm measurableSet_Ici]
    have hi : Ico 0 L ∩ Ici b = Ico b L := by ext; simp; grind
    rw [hi]
    rfl
  rw [← he]
  refine tv_domination hZ hK hB ?_
  intro x hx
  have hp := Sums.body_volume_pos hb
  have hs0 : 0 < s := pos_of_mul_pos_left (hvol ▸ hp) (by positivity)
  by_cases hy : x ∈ movingSet (.finite L) f m
  · have hmem := hs x hy (lt_of_not_ge hx)
    rw [Fibers.uniform, indicator_of_mem hmem,hvol]
    refine (MovingLaw.weighted_le P hm x).trans_eq ?_
    field_simp
  · have hz : Z x = 0 := by
      change weighted (movingSet (.finite L) f m) V x = _
      rw [MovingLaw.weighted_eq P hm,indicator_of_notMem hy]
    rw [hz]
    exact mul_nonneg hs0.le (hK.nonneg _)

end Fibers.Stability
