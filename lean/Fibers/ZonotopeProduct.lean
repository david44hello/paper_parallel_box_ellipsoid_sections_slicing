-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurGlue
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open Set MeasureTheory LogConcaveEntropy278
namespace Fibers.Zonotope
open Fibers.Sums

variable {m n d : ℕ} {S : Set (Vec m)} {T : Set (Vec n)}

def pack (e : (Fin m ⊕ Fin n) ≃ Fin d) : (Vec m × Vec n) ≃ₗ[ℝ] Vec d where
  toFun z i := Sum.elim z.1 z.2 (e.symm i)
  invFun z := (fun i => z (e (.inl i)), fun j => z (e (.inr j)))
  left_inv z := by ext <;> simp
  right_inv z := by
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    cases e.symm i <;> rfl
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases e.symm i <;> rfl

variable (e : (Fin m ⊕ Fin n) ≃ Fin d)

@[simp] theorem pack_apply (z : Vec m × Vec n) (i : Fin m ⊕ Fin n) :
    pack e z (e i) = Sum.elim z.1 z.2 i := by
  change Sum.elim z.1 z.2 (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply]

theorem pack_preserving : MeasurePreserving (pack e) := by
  have hm : Measurable (pack e) := (pack e).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : Fin d => (volume : Measure ℝ))
    fun s hs => ?_).symm⟩
  have he : pack e ⁻¹' univ.pi s =
      univ.pi (fun i => s (e (.inl i))) ×ˢ univ.pi (fun j => s (e (.inr j))) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (e (.inl i)), fun j => by simpa using h (e (.inr j))⟩
    · intro h i
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [pack_apply]
      cases i with
      | inl i => exact h.1 i
      | inr j => exact h.2 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.volume_eq_prod,
    Measure.prod_prod, volume_pi_pi, volume_pi_pi, ← Equiv.prod_comp e, Fintype.prod_sum_type]

theorem pack_embed : MeasurableEmbedding (pack e) :=
  (pack e).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem pack_volume :
    volume.real (pack e '' (S ×ˢ T)) = volume.real S * volume.real T := by
  rw [measureReal_def, ← (pack_preserving e).map_eq, (pack_embed e).map_apply,
    (pack e).injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul]
  rfl

theorem pack_density (z : Vec m × Vec n) :
    uniform (pack e '' (S ×ˢ T)) (pack e z) = uniform S z.1 * uniform T z.2 := by
  simp only [Fibers.uniform, pack_volume, indicator, (pack e).injective.mem_set_image,
    mem_prod]
  split_ifs <;> simp_all [mul_comm]

theorem pack_symm (hs : Fibers.Symmetric S) (ht : Fibers.Symmetric T) :
    Fibers.Symmetric (pack e '' (S ×ˢ T)) := by
  intro z
  obtain ⟨x,rfl⟩ := (pack e).surjective z
  rw [← map_neg, (pack e).injective.mem_set_image, (pack e).injective.mem_set_image]
  exact and_congr (hs _) (ht _)

theorem pack_cube :
    pack e '' (Fibers.cube m ×ˢ Fibers.cube n) = Fibers.cube d := by
  ext z
  obtain ⟨x,rfl⟩ := (pack e).surjective z
  rw [(pack e).injective.mem_set_image]
  constructor
  · intro hx i
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [pack_apply]
    cases a with
    | inl i => exact hx.1 i
    | inr j => exact hx.2 j
  · intro hx
    exact ⟨fun i => by simpa using hx (e (.inl i)), fun j => by simpa using hx (e (.inr j))⟩

theorem pack_box (hs : CenteredBox S) (ht : CenteredBox T) :
    CenteredBox (pack e '' (S ×ˢ T)) := by
  obtain ⟨A,rfl⟩ := hs
  obtain ⟨B,rfl⟩ := ht
  refine ⟨((pack e).symm.trans (A.prodCongr B)).trans (pack e), ?_⟩
  rw [← pack_cube e, image_image]
  have he : (A '' Fibers.cube m) ×ˢ (B '' Fibers.cube n) =
      (A.prodCongr B) '' (Fibers.cube m ×ˢ Fibers.cube n) := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
      exact ⟨(x,y),⟨hx,hy⟩,Prod.ext hx' hy'⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2,rfl⟩⟩
  rw [he, image_image]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

variable (bs : Body S) (ss : Fibers.Symmetric S) (bt : Body T) (st : Fibers.Symmetric T)
include bs ss bt st

theorem pack_cov :
    (Affine.cov (uniform (pack e '' (S ×ˢ T)))).submatrix e e =
      Matrix.fromBlocks (Affine.cov (uniform S)) 0 0 (Affine.cov (uniform T)) := by
  have ms := (uniform_law bs.1 (body_volume_pos bs)).1.mass
  have mt := (uniform_law bt.1 (body_volume_pos bt)).1.mass
  have mz (i : Fin m) : (∫ x, x i * uniform S x) = 0 := congrFun (uniform_mean_zero ss) i
  ext i j
  simp only [Matrix.submatrix_apply, Affine.cov, Matrix.of_apply,
    uniform_mean_zero (pack_symm e ss st), sub_zero]
  rw [← (pack_preserving e).integral_comp (pack_embed e)]
  rw [Measure.volume_eq_prod]
  simp only [pack_apply, pack_density]
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, uniform_mean_zero ss, sub_zero,
      Sum.elim_inl, ← mul_assoc]
    rw [integral_prod_mul (fun x => x i * x j * uniform S x) (uniform T), mt, mul_one]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_mul_mul_comm _ _ (uniform S _)]
    rw [integral_prod_mul (fun x => x i * uniform S x) (fun y => y j * uniform T y), mz, zero_mul]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr]
    have he := integral_prod_mul (μ := volume) (ν := volume) (fun x => x j * uniform S x)
      (fun y => y i * uniform T y)
    rw [mz, zero_mul] at he
    simpa only [mul_comm, mul_left_comm, mul_assoc] using he
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, uniform_mean_zero st, sub_zero,
      Sum.elim_inr]
    simp_rw [mul_left_comm _ (uniform S _)]
    rw [integral_prod_mul (uniform S) (fun y => y i * y j * uniform T y), ms, one_mul]

theorem G_pack :
    G (uniform (pack e '' (S ×ˢ T))) = G (uniform S) + G (uniform T) := by
  have vs := body_volume_pos bs
  have vt := body_volume_pos bt
  have vk : 0 < volume.real (pack e '' (S ×ˢ T)) := by rw [pack_volume]; exact mul_pos vs vt
  have mk : IsCompact (pack e '' (S ×ˢ T)) := (bs.1.prod bt.1).image (pack e).toContinuousLinearEquiv.continuous
  unfold G
  rw [uniform_entropy mk.measurableSet vk, pack_volume, Real.log_mul vs.ne' vt.ne',
    uniform_entropy bs.1.measurableSet vs, uniform_entropy bt.1.measurableSet vt,
    ← gap_block_add _ _ (cov_uniform_pos bs.1 vs ss).det_pos.ne'
      (cov_uniform_pos bt.1 vt st).det_pos.ne', ← pack_cov e bs ss bt st]
  simp only [gap, Matrix.det_submatrix_equiv_self, Fintype.card_congr e]

theorem sharp_pack (hs : Sharp S) (ht : Sharp T) : Sharp (pack e '' (S ×ˢ T)) := by
  refine ⟨(G_pack e bs ss bt st).symm ▸ add_nonneg hs.1 ht.1, ?_, G_centeredBox⟩
  rw [G_pack e bs ss bt st]
  intro hz
  exact pack_box e (hs.2.mp (by linarith [ht.1, hs.1])) (ht.2.mp (by linarith [ht.1, hs.1]))

theorem sharp_direct (hd : d = m + n) (Q : Vec m × Vec n →ₗ[ℝ] Vec d)
    (hq : Function.Surjective Q) (hs : Sharp S) (ht : Sharp T) :
    Sharp (Q '' (S ×ˢ T)) := by
  let a : (Fin m ⊕ Fin n) ≃ Fin d := Fintype.equivOfCardEq (by simp [hd])
  let L := Q.comp (pack a).symm.toLinearMap
  have hl : Function.Surjective L := hq.comp (pack a).symm.surjective
  let A := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hl,hl⟩
  have hb : Body (S ×ˢ T) := ⟨bs.1.prod bt.1, bs.2.1.prod bt.2.1,
    by rw [interior_prod_eq]; exact bs.2.2.prod bt.2.2⟩
  have hi := body_quotient hb (pack a).toLinearMap (pack a).surjective
  have he : A '' (pack a '' (S ×ˢ T)) = Q '' (S ×ˢ T) := by
    rw [image_image]
    apply image_congr
    intro x _
    change Q ((pack a).symm (pack a x)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← he]
  exact (sharp_image_iff A hi (pack_symm a ss st)).mpr (sharp_pack a bs ss bt st hs ht)

end Fibers.Zonotope
