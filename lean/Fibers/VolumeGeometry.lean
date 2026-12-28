-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.ParallelDensity
public import Fibers.EllipsoidGeometry
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

/-- The nth root of Lebesgue volume in the section space. -/
def root (B : Set (Vec n)) := volume.real B ^ ((n : ℝ)⁻¹)

def blend (a d : ℝ) (B D : Set (Vec n)) :=
  (fun p : Vec n × Vec n => a • p.1 + d • p.2) '' (B ×ˢ D)

/-- Standard Brunn–Minkowski inequality for convex bodies. -/
def BrunnMinkowski (n : ℕ) : Prop :=
  ∀ B D : Set (Vec n), Body B → Body D → ∀ a d : ℝ, 0 ≤ a → 0 ≤ d → a+d = 1 →
    a * root B + d * root D ≤ root (blend a d B D)

/-- Equal-volume midpoint case of the standard Brunn–Minkowski equality theorem. -/
def BrunnMinkowskiEquality (n : ℕ) : Prop :=
  ∀ B D : Set (Vec n), Body B → Body D → volume.real B = volume.real D →
    volume.real (blend (1/2) (1/2) B D) = volume.real B →
    ∃ w : Vec n, D = (fun y => w + y) '' B

def width (K : Set (Vec (n+1))) (x : ℝ) := root (sectionAt K x)
def rho (K : Set (Vec (n+1))) (x : ℝ) := Fibers.uniform (sectionAt K x)

def Centroids (K : Set (Vec (n+1))) (b : ℝ) (c v : Vec n) : Prop :=
  ∀ x ∈ Ioo (-b) b, Affine.mean (rho K x) = c + x • v

/-- The cylinder includes both end sections. -/
def Cylinder (K : Set (Vec (n+1))) (b : ℝ) (v : Vec n) : Prop :=
  ∀ x ∈ Icc (-b) b, sectionAt K x = (fun y => x • v + y) '' sectionAt K 0

theorem body_pos {D : Set (Vec n)} (h : Body D) : 0 < volume.real D :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le (isOpen_interior.measure_pos volume h.2.2) (measure_mono interior_subset),
      h.1.measure_lt_top⟩

theorem section_body (hk : Axial K b V) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    Body (sectionAt K x) := by
  let D := Parallel.straight K 0
  let e := Edges.vecMap n
  have h := Parallel.straight_body hk.body 0
  have hbase : x ∈ Edges.base D := by
    rw [show D = Parallel.straight K 0 from rfl, Parallel.straight_base hk]
    exact hx
  have he : sectionAt K x = e '' Edges.fiber D x := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change x • (0 : Vec n) + e (e.symm y) ∈ sectionAt K x
      simpa
    · rintro ⟨z,hz,rfl⟩
      change x • (0 : Vec n) + e z ∈ sectionAt K x at hz
      simpa using hz
  rw [he]
  refine ⟨(Edges.fiber_compact h.1 x).image e.continuous,
    (Edges.fiber_convex h.2.1 x).linear_image e.toLinearMap, ?_⟩
  exact ((Edges.interior_fiber h.2.1 h.2.2 hbase).image e).mono
    (e.toHomeomorph.isOpenMap.image_interior_subset _)

theorem blend_subset (hk : Convex ℝ K) (s t : ℝ) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a+d=1) :
    blend a d (sectionAt K s) (sectionAt K t) ⊆ sectionAt K (a*s+d*t) := by
  rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
  have he : Fin.cons (a*s+d*t) (a • y + d • z) =
      a • (Fin.cons s y : Vec (n+1)) + d • Fin.cons t z := by
    funext i
    cases i using Fin.cases <;> simp
  change Fin.cons _ (a • y + d • z) ∈ K
  rw [he]
  exact hk hy hz ha hd had

theorem width_pow (hn : 0 < n) (K : Set (Vec (n+1))) (x : ℝ) :
    width K x ^ n = volume.real (sectionAt K x) :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

theorem width_pos (hk : Axial K b V) {x : ℝ} (hx : x ∈ Ioo (-b) b) : 0 < width K x :=
  Real.rpow_pos_of_pos (body_pos (section_body hk hx)) _

theorem width_even (hk : Symmetric K) (x : ℝ) : width K (-x) = width K x := by
  have he : sectionAt K (-x) = Neg.neg ⁻¹' sectionAt K x := by
    ext y
    simpa only [mem_preimage, neg_neg] using Ellipsoid.slice_neg hk (-x) y
  rw [width, width, he, root, root, Measure.real_def, Measure.measure_preimage_neg]
  rfl

theorem width_abs (hk : Symmetric K) (x : ℝ) : width K |x| = width K x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, width_even hk]

theorem width_concave (bm : BrunnMinkowski n) (hk : Axial K b V) :
    ConcaveOn ℝ (Ioo (-b) b) (width K) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro s hs t ht a d ha hd had
  apply (bm _ _ (section_body hk hs) (section_body hk ht) a d ha hd had).trans
  exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono
    (blend_subset hk.body.2.1 s t ha hd had)
    (section_body hk (convex_Ioo _ _ hs ht ha hd had)).1.measure_lt_top.ne) (by positivity)

theorem decreasing (bm : BrunnMinkowski n) (hk : Axial K b V) :
    AntitoneOn (width K) (Ico 0 b) :=
  Parallel.even_antitone (width_concave bm hk) (width_even hk.symmetric)

theorem translated {B D : Set (Vec n)} {w : Vec n} (he : D = (fun y => w + y) '' B) :
    Fibers.uniform D = Affine.transform (LinearEquiv.refl ℝ _) w (Fibers.uniform B) ∧
    volume.real D = volume.real B := by
  have he' : D = (fun y => y + -w) ⁻¹' B := by
    rw [he, image_add_left]
    ext y
    simp only [mem_preimage, add_comm (-w)]
  have hv : volume.real D = volume.real B := by
    rw [he', Measure.real_def, measure_preimage_add_right]
    rfl
  refine ⟨?_,hv⟩
  rw [Affine.transform_refl, Fibers.uniform, Fibers.uniform, hv, he']
  funext y
  simp only [Set.indicator, mem_preimage, sub_eq_add_neg]

end Fibers.Volume
