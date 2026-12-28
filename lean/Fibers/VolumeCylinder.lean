-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.VolumeLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix LogConcaveEntropy278
open scoped Classical Matrix
namespace Fibers.Volume

variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Clock
variable {c v : Vec n}

theorem same_volume (hk : Axial K b V) (hf : ∀ t ∈ Ico 0 b, width K t = width K 0)
    {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    volume.real (sectionAt K x) = volume.real (sectionAt K 0) := by
  rw [← width_pow hk.dimension, ← width_pow hk.dimension K 0,
    ← width_abs hk.symmetric x, hf _ ⟨abs_nonneg _,abs_lt.mpr hx⟩]

theorem interior_cylinder (bm : BrunnMinkowski n) (be : BrunnMinkowskiEquality n)
    (hk : Axial K b V) (hm : Centroids K b c v) (hf : ∀ t ∈ Ico 0 b, width K t = width K 0)
    {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    sectionAt K x = (fun y => x • v + y) '' sectionAt K 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩
  have hs := section_body hk h0
  have ht := section_body hk hx
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hi : 1/2 * (0:ℝ) + 1/2*x ∈ Ioo (-b) b := convex_Ioo _ _ h0 hx hp hp h1
  let D := blend (1/2) (1/2) (sectionAt K 0) (sectionAt K x)
  have hle : volume.real D ≤ volume.real (sectionAt K 0) :=
    (measureReal_mono (blend_subset hk.body.2.1 0 x hp hp h1)
      (section_body hk hi).1.measure_lt_top.ne).trans_eq (same_volume hk hf hi)
  have hge : root (sectionAt K 0) ≤ root D := by
    have he : root (sectionAt K x) = root (sectionAt K 0) := by
      rw [root,root,same_volume hk hf hx]
    have h := bm _ _ hs ht _ _ hp hp h1
    rw [he,← add_mul,h1,one_mul] at h
    exact h
  have heq : volume.real D = volume.real (sectionAt K 0) := by
    apply hle.antisymm
    have he := pow_le_pow_left₀ (Real.rpow_nonneg (measureReal_nonneg (μ := volume)
      (s := sectionAt K 0)) ((n:ℝ)⁻¹)) hge n
    simpa only [root, Real.rpow_inv_natCast_pow measureReal_nonneg hk.dimension.ne'] using he
  obtain ⟨w,hw⟩ := be _ _ hs ht (same_volume hk hf hx).symm heq
  have hmean := hm x hx
  have hzero := hm 0 h0
  simp only [rho,zero_smul,add_zero] at hzero
  rw [rho,(translated hw).1,Affine.mean_transform _ _ (uniform_finite hs).1
    (uniform_finite hs).2.1,hzero,LinearEquiv.refl_apply] at hmean
  rwa [← add_left_cancel hmean]

theorem limit_one {E : Type} [TopologicalSpace E] {D : Set E} (hd : IsClosed D)
    {f : ℝ → E} (hf : Continuous f) (h : ∀ r ∈ Ioo (0:ℝ) 1, f r ∈ D) : f 1 ∈ D := by
  have hc : closure (Ioo (0:ℝ) 1) ⊆ f ⁻¹' D := closure_minimal (fun _ hr => h _ hr) (hd.preimage hf)
  rw [closure_Ioo zero_ne_one] at hc
  exact hc (right_mem_Icc.mpr zero_le_one)

theorem cylinder (bm : BrunnMinkowski n) (be : BrunnMinkowskiEquality n)
    (hk : Axial K b V) (hm : Centroids K b c v) (hf : ∀ t ∈ Ico 0 b, width K t = width K 0) :
    Cylinder K b v := by
  have h0 : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩
  have hz : (0 : Vec (n+1)) ∈ K := by
    obtain ⟨z,hz⟩ := hk.body.2.2.mono interior_subset
    have ht := hk.body.2.1 hz ((hk.symmetric z).mp hz) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa using ht
  intro x hx
  have hi (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : r*x ∈ Ioo (-b) b := by
    rw [mem_Ioo,← abs_lt,abs_mul,abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hr.1.le).trans_lt
      (mul_lt_of_lt_one_left hk.pos hr.2)
  ext y
  constructor
  · intro hy
    refine ⟨y - x • v,?_,add_sub_cancel _ _⟩
    have hc := limit_one (section_body hk h0).1.isClosed
      (show Continuous (fun r : ℝ => r • y - (r*x) • v) by fun_prop) (by
        intro r hr
        have hin : r • y ∈ sectionAt K (r*x) := by
          have hmem := hk.body.2.1 (show Fin.cons x y ∈ K from hy) hz hr.1.le
            (sub_nonneg.mpr hr.2.le) (add_sub_cancel _ _)
          rw [smul_zero,add_zero] at hmem
          have he : Fin.cons (r*x) (r • y) = r • (Fin.cons x y : Vec (n+1)) := by
            funext i
            cases i using Fin.cases <;> simp
          change Fin.cons _ _ ∈ K
          rwa [he]
        rw [interior_cylinder bm be hk hm hf (hi r hr)] at hin
        obtain ⟨w,hw,he⟩ := hin
        rw [← he,add_sub_cancel_left]
        exact hw)
    simpa using hc
  · rintro ⟨z,hz',rfl⟩
    have hc := limit_one hk.body.1.isClosed (show Continuous (fun r : ℝ =>
        (Fin.cons (r*x) ((r*x) • v + z) : Vec (n+1))) by
      apply continuous_pi
      intro i
      cases i using Fin.cases <;> simp <;> fun_prop) (by
        intro r hr
        change (r*x) • v + z ∈ sectionAt K (r*x)
        rw [interior_cylinder bm be hk hm hf (hi r hr)]
        exact mem_image_of_mem _ hz')
    simpa only [one_mul,sectionAt,mem_ofPred_eq] using hc

theorem width_constant (hc : Cylinder K b v) :
    ∀ t ∈ Ico 0 b, width K t = width K 0 := by
  intro t ht
  have he := (translated (hc t (Ioo_subset_Icc_self (Ellipsoid.half ht)))).2
  rw [width, width,root,root,he]

theorem cov_constant (hk : Axial K b V) (hc : Cylinder K b v) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    Affine.cov (rho K x) = Affine.cov (rho K 0) := by
  have hl := uniform_finite (section_body hk (x := 0) ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩)
  rw [rho, (translated (hc x (Ioo_subset_Icc_self hx))).1,
    Affine.cov_transform _ _ hl.1 hl.2.1,Affine.mat_refl,Matrix.one_mul,
    transpose_one, Matrix.mul_one]
  rfl

theorem avg_const {p : Profile n} (hr : p.Regular) {g : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t ∈ p.L.axis, g t = a) : p.avg 0 g = a := by
  have he : (∫ t in p.L.axis, p.h t * g t) = p.mass 0 * a := by
    rw [Profile.mass, ← integral_mul_const]
    exact setIntegral_congr_fun (measurableSet_axis _) (fun t ht => by rw [hg t ht])
  change (∫ t in p.L.axis, p.h t * g t) / p.mass 0 = a
  rw [he, mul_comm, mul_div_cancel_right₀ _ (mass_pos hr hr.interval).ne']

theorem meanC_eq (bm : BrunnMinkowski n) (hk : Axial K b V) (hc : Cylinder K b v) :
    meanC (profile K b V) (rho K) = Affine.cov (rho K 0) := by
  ext i j
  apply avg_const (regular bm hk)
  intro t ht
  have ht' := Ellipsoid.half (show t ∈ Ico 0 b from ht)
  have hn : -t ∈ Ioo (-b) b := by
    apply abs_lt.mp
    rwa [abs_neg,abs_lt]
  rw [C,cov_constant hk hc ht',cov_constant hk hc hn,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul]
  ring

theorem uniform_zero_iff {B : Set (Vec n)} (hb : Body B) :
    G (Fibers.uniform B) = 0 ↔ ((12:ℝ) • Affine.cov (Fibers.uniform B)).det =
      volume.real B ^ 2 := by
  have hp := body_pos hb
  have hd := (uniform_finite hb).2.2.det_pos
  have he : entropy volume (Fibers.uniform B) = Real.log (volume.real B) :=
    entropy_uniform hb.1.measurableSet hp
  have hl : 0 < ((12:ℝ) • Affine.cov (Fibers.uniform B)).det := by
    rw [det_smul]
    positivity
  rw [← Real.log_injOn_pos.eq_iff (show _ ∈ Ioi (0:ℝ) from hl)
    (show _ ∈ Ioi (0:ℝ) from pow_pos hp 2),G,he,gap,det_smul,Real.log_mul (by positivity) hd.ne',
    Real.log_pow,Real.log_pow]
  push_cast
  constructor <;> intro h <;> linarith

theorem cylinder_det (bm : BrunnMinkowski n) (hk : Axial K b V) (hc : Cylinder K b v) :
    ((12:ℝ) • meanC (profile K b V) (rho K)).det = meanSquare K b V ^ n ↔
      G (rho K 0) = 0 := by
  have hs := section_body hk (x := 0) ⟨neg_lt_zero.mpr hk.pos,hk.pos⟩
  have he : meanSquare K b V = width K 0 ^ 2 :=
    avg_const (regular bm hk) (fun t ht => by rw [width_constant hc t ht])
  rw [meanC_eq bm hk hc,he,← pow_mul,Nat.mul_comm,pow_mul,width_pow hk.dimension]
  exact (uniform_zero_iff hs).symm

/-- The entropy side of the majorant comparison is an equality at every
interior height. Only the determinant bound remains to be assumed. -/
theorem comparison (bm : BrunnMinkowski n) (hk : Axial K b V)
    (hm : Centroids K b c v) (hd : Bound K b V) :
    FiniteLaw (weighted K V) ∧ 0 ≤ G (weighted K V) ∧
      (G (weighted K V) = 0 ↔
        ((12:ℝ) • meanC (profile K b V) (rho K)).det = meanSquare K b V ^ n ∧
        (profile K b V).Rigid) := by
  have hr := regular bm hk
  obtain ⟨hcond,_,_,he⟩ := concave_radii n _ hr (radial bm hk)
  have hs : ∀ᵐ t ∂volume.restrict (profile K b V).L.axis,
      Real.log ((profile K b V).h t) + (profile K b V).V t = S (rho K) t :=
    ae_restrict_of_forall_mem (measurableSet_axis _) fun _ ht => entropy_eq hk ht
  have h := majorant n _ _ hr hcond (conditional bm hk hm)
    (hs.mono fun _ ht => ht.le) (by rw [avg_det]; exact hd)
  obtain ⟨hf,hg⟩ := weighted_eq bm hk
  rw [avg_det,he,and_iff_right hs] at h
  rw [hg]
  exact ⟨hf,h⟩

theorem rigidity (bm : BrunnMinkowski n) (be : BrunnMinkowskiEquality n)
    (hn : 2 ≤ n) (hk : Axial K b V) (hm : Centroids K b c v) (hd : Bound K b V) :
    G (weighted K V) = 0 ↔
      (∀ t ∈ Ico 0 b, V t = V 0) ∧ Cylinder K b v ∧ G (rho K 0) = 0 := by
  rw [(comparison bm hk hm hd).2.2]
  constructor
  · rintro ⟨hd',hr⟩
    obtain ⟨hv,hf⟩ := rigid_width hn hk hr
    have hc := cylinder bm be hk hm hf
    exact ⟨hv,hc,(cylinder_det bm hk hc).mp hd'⟩
  · rintro ⟨hv,hc,h0⟩
    exact ⟨(cylinder_det bm hk hc).mpr h0,rigid_const bm hk hv (width_constant hc)⟩

end Fibers.Volume
