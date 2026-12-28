-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.SumsSchurBox
public import Fibers.ParallelLaw
public import Fibers.WidthRegular
public import Fibers.Stability

@[expose] public section
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278
open scoped Classical

namespace Fibers

variable {n : ℕ}

/-- Total variation is invariant under an invertible linear change of coordinates. -/
theorem totalVariation_map (A : Vec n ≃ₗ[ℝ] Vec n) (f g : Vec n → ℝ) :
    totalVariation (Affine.transform A 0 f) (Affine.transform A 0 g) = totalVariation f g := by
  have he : (fun x => |Affine.transform A 0 f x - Affine.transform A 0 g x|) =
      Affine.transform A 0 (fun x => |f x - g x|) := by
    funext x
    simp only [Affine.transform, ← sub_div, abs_div,abs_abs]
  rw [totalVariation, he, Affine.integral_transform, totalVariation]

theorem distance_map (A : Vec n ≃ₗ[ℝ] Vec n) (f : Vec n → ℝ) :
    distance (Affine.transform A 0 f) = distance f := by
  unfold distance
  congr 1
  ext c
  constructor
  · rintro ⟨K,⟨B,rfl⟩,hc⟩
    refine ⟨(B.trans A.symm) '' cube n, ⟨_,rfl⟩,?_⟩
    have he : A '' ((B.trans A.symm) '' cube n) = B '' cube n := by
      rw [image_image]
      simp
    rw [← he,Sums.uniform_image,totalVariation_map] at hc
    exact hc
  · rintro ⟨K,⟨B,rfl⟩,hc⟩
    exact ⟨A '' (B '' cube n),⟨B.trans A,by rw [image_image]; rfl⟩,by
      rw [Sums.uniform_image,totalVariation_map,hc]⟩

theorem distance_congr {f g : Vec n → ℝ} (he : f =ᵐ[volume] g) : distance f = distance g := by
  have h (k : Vec n → ℝ) : totalVariation f k = totalVariation g k := by
    unfold totalVariation
    congr 1
    exact integral_congr_ae (he.mono fun x hx => by simp only [hx])
  unfold distance
  simp_rw [h]

def axialFrame (r : ℝ) (hr : 0 < r) (v : Vec n) : Vec (n+1) ≃ₗ[ℝ] Vec (n+1) where
  toFun x := Fin.cons (r * head x) (rest x + head x • v)
  invFun y := Fin.cons (head y / r) (rest y - (head y / r) • v)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [head, rest, mul_add,add_mul]
    ring
  map_smul' a x := by
    funext i
    cases i using Fin.cases <;> simp [head, rest, mul_add] <;> ring
  left_inv x := by
    funext i
    cases i using Fin.cases <;> simp [head,rest,mul_div_cancel_left₀ _ hr.ne']
  right_inv y := by
    funext i
    cases i using Fin.cases <;> simp [head,rest,mul_div_cancel₀ _ hr.ne']

def Length.scale (L : Length) (r : ℝ) : Length :=
  match L with
  | .finite b => .finite (b/r)
  | .infinite => .infinite

theorem Length.mem_scale {r : ℝ} (hr : 0 < r) (L : Length) (x : ℝ) :
    x ∈ (L.scale r).axis ↔ r*x ∈ L.axis := by
  cases L with
  | finite b =>
    change 0 ≤ x ∧ x < b/r ↔ 0 ≤ r*x ∧ r*x < b
    rw [lt_div_iff₀' hr,mul_nonneg_iff_of_pos_left hr]
  | infinite => exact (mul_nonneg_iff_of_pos_left hr).symm

def rescale (r : ℝ) {E : Type} (g : ℝ → E) := fun x => g (r*x)
def sheared (r : ℝ) (v : Vec n) (m : ℝ → Vec n) := fun x => m (r*x) - x • v
def movingDensity (L : Length) (V : ℝ → ℝ) (f m : ℝ → Vec n) := weighted (movingSet L f m) V

theorem moving_change {r : ℝ} (hr : 0 < r) (v : Vec n) (L : Length)
    (V : ℝ → ℝ) (f m : ℝ → Vec n) :
    let Z := movingDensity L V f m
    let W := movingDensity (L.scale r) (rescale r V) (rescale r f) (sheared r v m)
    distance Z = distance W ∧ (FiniteLaw W → FiniteLaw Z ∧ G Z = G W) := by
  let T := axialFrame r hr v
  let w := (movingSet L f m).indicator (fun x => exp (-V |head x|))
  let g := (movingSet (L.scale r) (rescale r f) (sheared r v m)).indicator
    (fun x => exp (-rescale r V |head x|))
  have hhead (x) : head (T x) = r * head x := by simp [T, axialFrame, head]
  have hrest (x) : rest (T x) = rest x + head x • v := by
    funext i
    simp [T,axialFrame,rest]
  have hm (x) : T x ∈ movingSet L f m ↔
      x ∈ movingSet (L.scale r) (rescale r f) (sheared r v m) := by
    simp only [movingSet,Set.mem_ofPred_eq,hhead,hrest,abs_mul,abs_of_pos hr,
      Length.mem_scale hr, rescale,sheared,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [sub_sub_eq_add_sub]
  have he : ∀ᵐ y, w y = 1 * g (T.symm y) := by
    apply ae_of_all
    intro y
    obtain ⟨x,rfl⟩ := T.surjective y
    simp only [one_mul,T.symm_apply_apply,w,g,indicator,hm,hhead,abs_mul,abs_of_pos hr,rescale]
  refine ⟨(distance_congr (Parallel.normalize_affine T one_ne_zero he)).trans (distance_map _ _),
    fun hg => Parallel.transfer T one_ne_zero he ?_ hg⟩
  intro x
  exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

end Fibers
