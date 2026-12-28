-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.ParallelGeometry
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

open Fibers.Edges

/-- One linear change of variables preserving the first coordinate.
The equivalence of sets is required only at interior heights. -/
structure Rectified (K : Set (Vec (n+1))) (b : ℝ)
    (T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) (f : ℝ → Vec n) : Prop where
  axis : ∀ z, head (T z) = head z
  slices : ∀ z, |head z| < b → (T z ∈ K ↔ ∀ i, |rest z i| ≤ f |head z| i)
  widths : ∀ i, f 0 i = 1 ∧ (∀ t ∈ Ico 0 b, 0 < f t i) ∧
    ConcaveOn ℝ (Ico 0 b) (fun t => f t i) ∧ AntitoneOn (fun t => f t i) (Ico 0 b)

theorem even_antitone {g : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo (-b) b) g)
    (he : ∀ t, g (-t) = g t) : AntitoneOn g (Ico 0 b) := by
  intro x hx y hy hxy
  have hm : x ∈ segment ℝ (-y) y := by
    rw [segment_eq_Icc (by linarith [hy.1] : -y ≤ y)]
    exact ⟨by linarith [hx.1, hy.1], hxy⟩
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hm
  have h₁ : -y ∈ Ioo (-b) b := ⟨by linarith [hy.2], by linarith [hy.1, hy.2]⟩
  have h₂ : y ∈ Ioo (-b) b := ⟨by linarith [hy.1, hy.2], hy.2⟩
  have h := hc.2 h₁ h₂ hp hq hpq
  rwa [he, ← add_smul, hpq, one_smul] at h

theorem coords_iff (B : Basis (Fin n) ℝ (Euclid n)) (r w : Vec n) (hr : ∀ i, 0 < r i) :
    (∃ s : Vec n, (∀ i, |s i| ≤ 1) ∧ ∑ i, (s i * r i) • B i = B.equivFun.symm w) ↔
    (∀ i, |w i| ≤ r i) := by
  have he (s : Vec n) : (∑ i, (s i * r i) • B i = B.equivFun.symm w) ↔
      (fun i => s i * r i) = w := by
    have h := B.equivFun.symm.injective.eq_iff (a := fun i => s i * r i) (b := w)
    rw [Basis.equivFun_symm_apply] at h
    exact h
  simp only [he]
  constructor
  · rintro ⟨s, hs, rfl⟩ i
    rw [abs_mul, abs_of_pos (hr i)]
    exact mul_le_of_le_one_left (hr i).le (hs i)
  · intro h
    exact ⟨fun i => w i / r i, fun i => by
      rw [abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i), one_mul]
      exact h i, funext fun i => div_mul_cancel₀ _ (hr i).ne'⟩

/-- A basis from the middle section normalizes every width at zero. -/
theorem rectify (hK : Axial K b V) {c v : Vec n}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-b) b), TranslateOf (cube n) (sectionAt K x) (c + x • v)) :
    ∃ T f, Rectified K b T f := by
  let D := straight K v
  obtain ⟨hk, hv, hi⟩ := straight_body hK.body v
  have hd := dense_straight hK h
  have hbase := straight_base hK v
  have h0 : (0:ℝ) ∈ Edges.base D := by
    rw [show D = straight K v from rfl, hbase]
    exact ⟨neg_lt_zero.mpr hK.pos, hK.pos⟩
  have hr := body_frame hv hk hi hd finrank_euclideanSpace.symm
  obtain ⟨B, _, hB⟩ := hr 0 h0
  let W (x : ℝ) := halfWidth (fiber D x)
  have hfix := fixed_directions (W := W) isOpen_interior (base_convex hv)
    (concave_halfWidth hv hk) (frameBound_compact hk) hr B h0 hB
  let T := (pack n).symm.trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr B.equivFun.symm).trans (join v))
  let f (x : ℝ) : Vec n := fun i => W x (B.coord i)
  have hp (x : ℝ) (hx : x ∈ Edges.base D) (i : Fin n) : 0 < f x i := by
    obtain ⟨d, _, he⟩ := hr x hx
    change 0 < halfWidth (fiber (straight K v) x) (B.coord i)
    rw [he]
    exact width_positive _ _ _
  have heven (x : ℝ) : W |x| = W x := width_even (straight_symm hK.symmetric v) x
  refine ⟨T, f, fun _ => rfl, ?_, ?_⟩
  · intro z hz
    let x := head z
    have hxi : x ∈ Ioo (-b) b := abs_lt.mp hz
    have hx : x ∈ Edges.base D := by rwa [show D = straight K v from rfl, hbase]
    obtain ⟨p, d, he⟩ := basis_at hv hk hi hd finrank_euclideanSpace.symm hx
    have hal : Aligned B (width d) := by
      have ht := hfix x hx
      change Aligned B (halfWidth (fiber (straight K v) x)) at ht
      rwa [he, halfWidth_box] at ht
    have hco := coordinates B d p hal
    rw [← he] at hco
    have hcen (i : Fin n) := center_zero hK h (B.coord i) x hxi
    change B.equivFun.symm (rest z) ∈ fiber (straight K v) x ↔ ∀ i, |rest z i| ≤ W |x| (B.coord i)
    rw [hco, heven]
    simp only [mem_ofPred_eq, hcen, zero_add]
    exact coords_iff B (f x) (rest z) (hp x hx)
  · intro i
    have hconc : ConcaveOn ℝ (Ioo (-b) b) (fun x => f x i) := by
      rw [← hbase]
      exact concave_halfWidth hv hk _
    have hsub : Ico 0 b ⊆ Ioo (-b) b := fun x hx =>
      ⟨(neg_lt_zero.mpr hK.pos).trans_le hx.1, hx.2⟩
    refine ⟨?_, fun t ht => hp t (by rw [show D = straight K v from rfl, hbase]; exact hsub ht) i,
      hconc.subset hsub (convex_Ico _ _), even_antitone hconc ?_⟩
    · exact (congrFun hB (B.coord i)).trans (width_coord B i)
    · intro t
      have e := heven (-t)
      rw [abs_neg, heven] at e
      exact congrFun e.symm (B.coord i)

def shift (V : ℝ → ℝ) (x : ℝ) := V x - V 0

abbrev ones (n : ℕ) : Fin n → ℕ := fun _ => 1

theorem integrable_antitone {g : ℝ → ℝ} (hp : ∀ x ∈ Ico 0 b, 0 ≤ g x)
    (ha : AntitoneOn g (Ico 0 b)) : IntegrableOn g (Ico 0 b) := by
  let G := (Ico 0 b).indicator g
  have h : AntitoneOn G (Icc 0 b) := by
    intro x hx y hy hxy
    by_cases h1 : y < b
    · have h2 : x ∈ Ico 0 b := ⟨hx.1, hxy.trans_lt h1⟩
      have h3 : y ∈ Ico 0 b := ⟨hy.1, h1⟩
      simp only [G, indicator_of_mem h2, indicator_of_mem h3]
      exact ha h2 h3 hxy
    · have h3 : y ∉ Ico 0 b := fun h => h1 h.2
      rw [show G y = 0 from indicator_of_notMem h3 _]
      exact indicator_nonneg hp _
  exact ((h.integrableOn_isCompact (μ := volume) isCompact_Icc).mono_set Ico_subset_Icc_self
    ).congr_fun (fun _ hx => indicator_of_mem hx _) measurableSet_Ico

theorem scales {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} {f : ℝ → Vec n}
    (hK : Axial K b V) (h : Rectified K b T f) :
    Scales (.finite b) (shift V) f (ones n) := by
  have hw : Weight (.finite b) (shift V) :=
    ⟨hK.weight.1.sub (concaveOn_const _ hK.weight.1.1),
      fun _ hx _ hy hxy => sub_le_sub (hK.weight.2 hx hy hxy) le_rfl⟩
  refine ⟨hK.dimension, fun _ => Nat.one_pos, ⟨le_rfl, hK.pos⟩, hw, sub_self _, h.widths, ?_⟩
  have hp (x) (hx : x ∈ Ico 0 b) (i : Fin n) := (h.widths i).2.1 x hx
  simp only [ones, pow_one]
  apply integrable_antitone
  · intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (hp x hx i).le)
  · intro x hx y hy hxy
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hw.2 hx hy hxy)))
      (Finset.prod_le_prod₀ (fun i _ => (hp y hy i).le)
        (fun i _ => (h.widths i).2.2.2 hx hy hxy))
      (Finset.prod_nonneg fun i _ => (hp y hy i).le) (Real.exp_pos _).le

end Fibers.Parallel
