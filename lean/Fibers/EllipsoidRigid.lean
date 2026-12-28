-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EllipsoidProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Ellipsoid

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

variable {A : ℝ → Frame n}

theorem scaled (P Q : Frame n) {r : ℝ} (hr : 0 < r) :
    disk P = (fun y => r • y) '' disk Q ↔ shape P = r^2 • shape Q := by
  constructor
  · intro he
    have hs (u : Vec n) : supp P u = r * supp Q u := by
      apply (support P u).unique
      rw [he]
      obtain ⟨⟨y,hy,e⟩,hb⟩ := support Q u
      refine ⟨⟨_,mem_image_of_mem _ hy, ?_⟩, ?_⟩
      · change u ⬝ᵥ (r • y) = _
        change u ⬝ᵥ y = _ at e
        rw [dotProduct_smul, smul_eq_mul, e]
      · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
        change u ⬝ᵥ (r • z) ≤ _
        rw [dotProduct_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hb (mem_image_of_mem _ hz)) hr.le
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, polarization, polarization Q]
    simp_rw [hs]
    ring
  · intro he
    let : Invertible (r^2) := invertibleOfNonzero (pow_ne_zero _ hr.ne')
    have hh (y : Vec n) : r • y ∈ disk P ↔ y ∈ disk Q := by
      rw [disk_iff, disk_iff, he, Matrix.inv_smul _ _ (shape_pos Q).det_pos.ne'.isUnit,
        invOf_eq_inv, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    ext y
    constructor
    · intro hy
      exact ⟨r⁻¹ • y, (hh _).mp (by rwa [smul_inv_smul₀ hr.ne']), smul_inv_smul₀ hr.ne' _⟩
    · rintro ⟨z,hz,rfl⟩
      exact (hh z).mpr hz

theorem same (P Q : Frame n) : disk P = disk Q ↔ shape P = shape Q := by
  simpa using scaled P Q (r := 1) one_pos

def model (i : Fin n) (t b : ℝ) : Mat n :=
  Matrix.diagonal (fun j => if j = i then (1-t/b)^2 else 1)

theorem model_one (i : Fin 1) (t b : ℝ) : model i t b = (1-t/b)^2 • (1 : Mat 1) := by
  ext j k
  have hj := Subsingleton.elim j i
  have hk := Subsingleton.elim k i
  simp [hj, hk, model]

theorem mixed_support (i j : Fin n) (hij : i ≠ j) (P : Frame n) (C : Mat n)
    (t b : ℝ) (hC : Cᵀ * shape P * C = model i t b) :
    supp P (C *ᵥ (axisVec i + axisVec j))^2 = (1-t/b)^2 + 1 := by
  let w := axisVec i + axisVec j
  have he : (C *ᵥ w) ⬝ᵥ (shape P *ᵥ (C *ᵥ w)) = w ⬝ᵥ (model i t b *ᵥ w) := by
    rw [← hC, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  rw [supp_sq, he]
  simp [w, model, axisVec, mulVec_add, hij, Ne.symm hij]

/-- In two distinct coordinates the exceptional matrix gives a support value
strictly below the chord joining heights zero and b/2. -/
theorem only_one (hn : 0 < n) (hb : 0 < b) (hK : Convex ℝ K) (h : Sliced K b A)
    (C : Mat n) (i : Fin n) (hC : ∀ t ∈ Ico 0 b, Cᵀ * shape (A t) * C = model i t b) :
    n = 1 := by
  by_contra hne
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  let u := C *ᵥ (axisVec i + axisVec j)
  let f (t : ℝ) := supp (A t) u
  have h0 : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,hb⟩
  have h2 : b/2 ∈ Ico 0 b := ⟨by linarith,by linarith⟩
  have h4 : b/4 ∈ Ico 0 b := ⟨by linarith,by linarith⟩
  have hs (t : ℝ) (ht : t ∈ Ico 0 b) : f t ^ 2 = (1 - t/b)^2 + 1 :=
    mixed_support i j hj.symm _ _ _ _ (hC t ht)
  have hpos (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
  have he0 : f 0 ^ 2 = 2 := by rw [hs _ h0]; norm_num
  have he2 : f (b/2)^2 = 5/4 := by
    rw [hs _ h2, show b/2/b = 1/2 by field_simp]
    norm_num
  have he4 : f (b/4)^2 = 25/16 := by
    rw [hs _ h4, show b/4/b = 1/4 by field_simp]
    norm_num
  have hmid := (support_concave hK h u).2 h0 h2
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change 1/2 * f 0 + 1/2 * f (b/2) ≤ f (1/2 * 0 + 1/2 * (b/2)) at hmid
  rw [show 1/2 * (0:ℝ) + 1/2 * (b/2) = b/4 by ring] at hmid
  have hl : 141/100 ≤ f 0 := by nlinarith only [hpos 0,he0]
  have hr : 111/100 ≤ f (b/2) := by nlinarith only [hpos (b/2),he2]
  nlinarith only [he4,hmid,hl,hr]

def Forms (A : ℝ → Frame n) (b : ℝ) : Prop :=
  (∀ t ∈ Ico 0 b, disk (A t) = disk (A 0)) ∨
  (n = 1 ∧ ∀ t ∈ Ico 0 b, disk (A t) = (fun y => (1-t/b) • y) '' disk (A 0))

/-- Characterize rigidity on the positive half-axis before undoing the shear. -/
theorem rigid_iff (hn : 0 < n) (hb : 0 < b) (hK : Convex ℝ K) (h : Sliced K b A)
    (hw : Weight (.finite b) V) :
    (profile A b V).Rigid ↔ (∀ t ∈ Ico 0 b, V t = V 0) ∧ Forms A b := by
  have hp (t : ℝ) (ht : t ∈ Ico 0 b) : 0 < 1 - t/b :=
    sub_pos.mpr ((div_lt_one hb).mpr ht.2)
  constructor
  · rintro ⟨a,he,hv,_,hs⟩
    change Length.finite b = Length.finite a at he
    cases he
    refine ⟨hv, ?_⟩
    rcases hs with hc | ⟨C,i,hdet,hC⟩
    · exact Or.inl fun t ht => (same _ _).mpr (hc t ht)
    · have ho := only_one hn hb hK h C i hC
      subst n
      refine Or.inr ⟨rfl,fun t ht => (scaled _ _ (hp t ht)).mpr ?_⟩
      have hu := (Matrix.isUnit_iff_isUnit_det C).mpr hdet.isUnit
      apply ((Matrix.isUnit_transpose C).mpr hu).mul_left_cancel
      apply hu.mul_right_cancel
      have he (x : ℝ) (hx : x ∈ Ico 0 b) :
          Cᵀ * shape (A x) * C = (1-x/b)^2 • (1 : Mat 1) :=
        (hC x hx).trans (model_one i x b)
      have h0 : Cᵀ * shape (A 0) * C = 1 := by simpa using he 0 ⟨le_rfl,hb⟩
      rw [he t ht, Matrix.mul_smul, Matrix.smul_mul, h0]
  · rintro ⟨hv,hs⟩
    refine ⟨b,rfl,hv,fun _ ht => Profile.D_eq_zero _ (regular hn hb hK h hw)
      (radial hK h hw) ht, ?_⟩
    rcases hs with hc | ⟨rfl,hd⟩
    · exact Or.inl fun t ht => (same _ _).mp (hc t ht)
    · have hM := shape_pos (A 0)
      obtain ⟨C,_,hC,_,_⟩ := Spectral.exists_congruence hM hM
        (by rw [sub_self]; exact PosSemidef.zero)
        (by rw [two_smul, add_sub_cancel_right]; exact hM.posSemidef)
      have hdet : C.det ≠ 0 := by
        have hh := congrArg Matrix.det hC
        intro hz
        rw [det_mul, hz, mul_zero, det_one] at hh
        exact zero_ne_one hh
      refine Or.inr ⟨C,0,hdet,fun t ht => ?_⟩
      change Cᵀ * shape (A t) * C = model 0 t b
      rw [(scaled _ _ (hp t ht)).mp (hd t ht), Matrix.mul_smul, Matrix.smul_mul,
        hC, model_one]

theorem original_slice {v : Vec n} (h : Sliced (shear v ⁻¹' K) b A)
    (x : ℝ) (hx : x ∈ Ioo (-b) b) :
    sectionAt K x = (fun y => x • v + y) '' disk (A |x|) := by
  rw [← h x hx]
  ext y
  constructor
  · intro hy
    refine ⟨y - x • v, ?_, add_sub_cancel _ _⟩
    change shear v (Fin.cons x (y - x • v)) ∈ K
    rw [shear_cons, add_sub_cancel]
    exact hy
  · rintro ⟨z,hz,rfl⟩
    change shear v (Fin.cons x z) ∈ K at hz
    rw [shear_cons] at hz
    exact hz

theorem restore {v : Vec n} (hb : 0 < b) (h : Sliced (shear v ⁻¹' K) b A)
    (r : ℝ → ℝ) :
    (∀ t ∈ Ico 0 b, disk (A t) = (fun y => r t • y) '' disk (A 0)) ↔
    (∀ x ∈ Ioo (-b) b, sectionAt K x =
      (fun y => x • v + r |x| • y) '' sectionAt K 0) := by
  have h0 : sectionAt K 0 = disk (A 0) := by
    simpa using original_slice h 0 ⟨neg_lt_zero.mpr hb,hb⟩
  constructor
  · intro he x hx
    rw [original_slice h x hx, he _ ⟨abs_nonneg x,abs_lt.mpr hx⟩, image_image, h0]
  · intro he t ht
    have ht' := he t (half ht)
    rw [original_slice h t (half ht), abs_of_nonneg ht.1, h0] at ht'
    apply Set.image_injective.mpr (show Function.Injective (fun y : Vec n => t • v + y)
      from fun _ _ => add_left_cancel)
    rw [ht', image_image]

theorem forms_iff {v : Vec n} (hb : 0 < b) (h : Sliced (shear v ⁻¹' K) b A) :
    Forms A b ↔
    ((∀ x ∈ Ioo (-b) b, sectionAt K x = (fun y => x • v + y) '' sectionAt K 0) ∨
    (n = 1 ∧ ∀ x ∈ Ioo (-b) b, sectionAt K x =
      (fun y => x • v + (1 - |x| / b) • y) '' sectionAt K 0)) := by
  refine or_congr ?_ (and_congr_right fun _ => restore hb h (fun t => 1-t/b))
  simpa using restore hb h (fun _ => 1)

end Fibers.Ellipsoid
