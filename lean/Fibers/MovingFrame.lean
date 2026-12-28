-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Closed

@[expose] public section
noncomputable section
open MeasureTheory Set Module Real
open scoped Classical
namespace Fibers.Parallel
open Fibers.Edges
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

structure MovingFrame (K : Set (Vec (n+1))) (b : ℝ)
    (T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) (f m : ℝ → Vec n) : Prop where
  axis : ∀ z, head (T z) = head z
  slices : ∀ z, |head z| < b →
    (T z ∈ K ↔ ∀ i, |rest z i - m (head z) i| ≤ f |head z| i)
  widths : ∀ i, f 0 i = 1 ∧ (∀ t ∈ Ico 0 b, 0 < f t i) ∧
    ConcaveOn ℝ (Ico 0 b) (fun t => f t i) ∧ AntitoneOn (fun t => f t i) (Ico 0 b)
  compatible : Compatible (.finite b) f m

theorem moving_frame (hK : Axial K b V)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-b) b), ∃ c, TranslateOf (cube n) (sectionAt K x) c) :
    ∃ T f m, MovingFrame K b T f m := by
  let v : Vec n := 0
  let D := straight K v
  obtain ⟨hk, hv, hi⟩ := straight_body hK.body v
  have hd : DenseBoxes (Fin n) D := by
    have hden := Measure.dense_of_ae (ae_imp_of_ae_restrict h)
    unfold DenseBoxes D
    rw [straight_base hK]
    intro x hx
    refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hx,hden x⟩)
    rintro t ⟨ht,hbox⟩
    obtain ⟨c,hc⟩ := hbox ht
    exact ⟨ht,_,straight_box (c := c) (v := v) (by simpa [v])⟩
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
  let m (x : ℝ) : Vec n := fun i => centerCoord (fiber D x) (B.coord i)
  refine ⟨T, f, m, fun _ => rfl, ?_, ?_, ?_⟩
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
    change B.equivFun.symm (rest z) ∈ fiber (straight K v) x ↔
      ∀ i, |rest z i - m x i| ≤ W |x| (B.coord i)
    rw [hco,heven]
    simp only [mem_ofPred_eq]
    have he (s : Vec n) : (∑ i, (m x i + s i * f x i) • B i = B.equivFun.symm (rest z)) ↔
        ∑ i, (s i * f x i) • B i = B.equivFun.symm (rest z - m x) := by
      rw [map_sub,eq_sub_iff_add_eq,add_comm _ (B.equivFun.symm (m x)),
        Basis.equivFun_symm_apply B (m x)]
      simp only [add_smul,Finset.sum_add_distrib]
    refine Iff.trans ?_ (coords_iff B (f x) (rest z - m x) (hp x hx))
    exact exists_congr fun s => and_congr_right fun _ => he s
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
  · constructor
    · intro x _
      funext i
      simp only [m,D,centerCoord,Pi.neg_apply,support_flip (straight_symm hK.symmetric v), neg_neg]
      ring
    · intro i
      rw [MovingLaw.axis_eq,← hbase]
      have h₁ := concave_support hv hk (B.coord i)
      have h₂ := concave_support hv hk (-(B.coord i))
      constructor
      · refine h₁.congr ?_
        intro x _
        change support (fiber D x) (B.coord i) = W |x| (B.coord i) + centerCoord (fiber D x) (B.coord i)
        rw [heven]
        unfold W halfWidth centerCoord
        ring
      · refine h₂.congr ?_
        intro x _
        change support (fiber D x) (-(B.coord i)) = W |x| (B.coord i) - centerCoord (fiber D x) (B.coord i)
        rw [heven]
        unfold W halfWidth centerCoord
        ring

theorem MovingFrame.data {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} {f m : ℝ → Vec n}
    (hK : Axial K b V) (h : MovingFrame K b T f m) :
    BoxData (.finite b) (shift V) f := by
  have hw : Weight (.finite b) (shift V) :=
    ⟨hK.weight.1.sub (concaveOn_const _ hK.weight.1.1),
      fun _ hx _ hy hxy => sub_le_sub (hK.weight.2 hx hy hxy) le_rfl⟩
  refine ⟨hK.dimension, ⟨le_rfl, hK.pos⟩, hw, sub_self _, h.widths, ?_⟩
  have hp (x) (hx : x ∈ Ico 0 b) (i : Fin n) := (h.widths i).2.1 x hx
  apply integrable_antitone
  · intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (hp x hx i).le)
  · intro x hx y hy hxy
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hw.2 hx hy hxy)))
      (Finset.prod_le_prod₀ (fun i _ => (hp y hy i).le)
        (fun i _ => (h.widths i).2.2.2 hx hy hxy))
      (Finset.prod_nonneg fun i _ => (hp y hy i).le) (Real.exp_pos _).le

theorem MovingFrame.density (hk : Axial K b V)
    {f m : ℝ → Vec n} {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} (h : MovingFrame K b T f m) :
    let W := movingDensity (.finite b) (Parallel.shift V) f m
    distance (weighted K V) = distance W ∧ (FiniteLaw W → FiniteLaw (weighted K V) ∧ G (weighted K V) = G W) := by
  let w := K.indicator (fun z => exp (-V |head z|))
  let g := (movingSet (.finite b) f m).indicator (fun z => exp (-Parallel.shift V |head z|))
  have hg : ∀ᵐ y, w y = exp (-V 0) * g (T.symm y) := by
    filter_upwards [Parallel.ae_off_ends n b] with y hy
    have ht : head (T.symm y) = head y :=
      (h.axis (T.symm y)).symm.trans (congrArg head (T.apply_symm_apply y))
    have he : T.symm y ∈ movingSet (.finite b) f m ↔ y ∈ K := by
      simp only [movingSet, mem_ofPred_eq, ht, Length.axis, Length.tail, mem_Ico,
        abs_nonneg, true_and]
      refine ⟨fun hz => ?_,fun hz => ?_⟩
      · simpa only [T.apply_symm_apply] using
          (h.slices (T.symm y) (by rw [ht]; exact hz.1)).mpr (by rw [ht]; exact hz.2)
      · have hl := (Parallel.head_bound hk hz).lt_of_ne hy
        exact ⟨hl,by simpa only [ht] using
          (h.slices (T.symm y) (by rwa [ht])).mp (by simpa)⟩
    unfold w g
    by_cases hmem : y ∈ K
    · rw [indicator_of_mem hmem,indicator_of_mem (he.mpr hmem),ht,Parallel.shift,← exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem hmem,indicator_of_notMem (mt he.mp hmem),mul_zero]
  exact ⟨(distance_congr (Parallel.normalize_affine T (exp_pos _).ne' hg)).trans
    (distance_map T _),fun hfin =>
    (Parallel.transfer T (exp_pos _).ne' hg
      (indicator_nonneg fun _ _ => (exp_pos _).le) hfin)⟩

/-- Geometric application after Theorem 5.1. In a single basis, every interior
section is represented by normalized widths and compatible moving centers.
The gap and distance on the left use the original weighted law. -/
theorem geometric_stability :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
    ∀ (d : ℕ) (S : Set (Vec (d+1))) (L : ℝ) (U : ℝ → ℝ), Axial S L U →
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L), ∃ c, TranslateOf (cube d) (sectionAt S x) c) →
      ∃ T f m, MovingFrame S L T f m ∧ BoxData (.finite L) (shift U) f ∧
        let Z := weighted S U
        let W := movingDensity (.finite L) (shift U) f 0
        FiniteLaw Z ∧ FiniteLaw W ∧ distance Z ≤ C * G W ∧
        (Controlled θ (.finite L) f m → G W / 2 ≤ G Z ∧ distance Z ≤ 2*C*G Z ∧
          (G Z = 0 ↔ Shape (.finite L) (shift U) f (fun _ => 1) ∧
            ∃ v : Vec d, ∀ x : ℝ, |x| ∈ (Length.finite L).axis → m x = x • v)) := by
  obtain ⟨C,θ,hC,hθ,h⟩ := box_stability
  refine ⟨C,θ,hC,hθ,?_⟩
  intro d S L U hS hs
  obtain ⟨T,f,m,hf⟩ := moving_frame hS hs
  have hd := hf.data hS
  obtain ⟨hw,h₀,htv,hctrl⟩ := h d _ _ _ _ hd hf.compatible
  obtain ⟨hD,htrans⟩ := hf.density hS
  obtain ⟨hz,hG⟩ := htrans hw
  refine ⟨T,f,m,hf,hd,hz,h₀,?_,?_⟩
  · rw [hD]; exact htv
  · rw [hD,hG]; exact hctrl

end Fibers.Parallel
