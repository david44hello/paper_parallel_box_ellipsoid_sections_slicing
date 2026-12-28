-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.TransportLower.Radial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace TransportLower

variable {n : ℕ} {ε : ℝ}

open Sharp

variable {K L : Set (Space n)}

/-- The cost set defining the real infimum is nonempty. -/
theorem product_coupling (hK : Body K) (hL : Body L) :
    ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = U K ∧ μ.map Prod.snd = U L ∧
      Integrable cost μ := by
  have := uniform_prob hK
  have := uniform_prob hL
  let μ := (U K).prod (U L)
  have h₁ : MeasurePreserving Prod.fst μ (U K) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ (U L) := measurePreserving_snd
  refine ⟨μ, h₁.map_eq, h₂.map_eq, ?_⟩
  have hm : ∀ᵐ z ∂μ, z ∈ K ×ˢ L := by
    filter_upwards [mem_pull h₁ hK, mem_pull h₂ hL] with z hz hz'
    exact ⟨hz, hz'⟩
  have hc : Continuous (cost (n := n)) := by unfold cost sqNorm; fun_prop
  have hi : IntegrableOn cost (K ×ˢ L) μ :=
    hc.continuousOn.integrableOn_compact (hK.compact.prod hL.compact)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

/-- Integrate a test inequality over an arbitrary admissible coupling.
The functions X,Y pull the two marginals back by their respective frames. -/
private theorem integrate_test (hK : Body K) (hL : Body L)
    (μ : Measure (Space n × Space n)) {X Y : Space n × Space n → Space n}
    (hX : MeasurePreserving X μ (U K)) (hY : MeasurePreserving Y μ (U L))
    (hi : Integrable cost μ) {f k g : Space n → ℝ}
    (hf : Integrable f (U L)) (hk : Integrable k (U K)) (hg : Integrable g (U L))
    {C a : ℝ} (h : ∀ z, X z ∈ K → Y z ∈ L →
      f (Y z) - k (X z) ≤ C * (cost z + a) + g (Y z)) :
    (∫ y, f y ∂U L) - (∫ x, k x ∂U K) ≤
      C * ((∫ z, cost z ∂μ) + a) + (∫ y, g y ∂U L) := by
  have hμ : IsProbabilityMeasure μ := by
    rw [← Measure.isProbabilityMeasure_map_iff hX.measurable.aemeasurable, hX.map_eq]
    exact uniform_prob hK
  have hf' : Integrable (fun z => f (Y z)) μ := hY.integrable_comp_of_integrable hf
  have hk' : Integrable (fun z => k (X z)) μ := hX.integrable_comp_of_integrable hk
  have hg' : Integrable (fun z => g (Y z)) μ := hY.integrable_comp_of_integrable hg
  have ha := integrable_const (μ := μ) a
  have hc : Integrable (fun z => C * (cost z + a)) μ := (hi.add ha).const_mul C
  have hpt : (fun z => f (Y z) - k (X z)) ≤ᵐ[μ]
      (fun z => C * (cost z + a) + g (Y z)) := by
    filter_upwards [mem_pull hX hK, mem_pull hY hL] with z hx hy using h z hx hy
  have hle := integral_mono_ae (hf'.sub hk') (hc.add hg') hpt
  change (∫ z, f (Y z) - k (X z) ∂μ) ≤ ∫ z, C * (cost z + a) + g (Y z) ∂μ at hle
  rw [integral_sub hf' hk', integral_add hc hg', integral_const_mul, integral_add hi ha,
    integral_const, probReal_univ, one_smul, expect_pull hY hf, expect_pull hX hk,
    expect_pull hY hg] at hle
  exact hle

/-- A uniform lower bound before optimizing the orientation. -/
theorem test_w2 (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    (O : Frame n) (hO : ortho O) {f k g : Space n → ℝ}
    (hf : Integrable f (U (cube n))) (hk : Integrable k (U (cornerCut n ε)))
    (hg : Integrable g (U (cube n)))
    (ht : ∀ x ∈ cornerCut n ε, ∀ y ∈ cube n,
      f y - k x ≤ (depth x - depth y) ^ 2 + g y) :
    ((∫ y, f y ∂U (cube n)) - (∫ x, k x ∂U (cornerCut n ε)) -
      (∫ y, g y ∂U (cube n))) / radialConst n - loss n ε ^ 2 ≤
    w2sq (unif (iso i ε)) (unif (dilate (Real.sqrt 3) (O '' cube n))) := by
  let A := scaling n (factor_spec hn i he hu).1
  let B := O.trans (stdFrame n)
  have hK := cut_body hn (show ε < 1 / 4 by linarith)
  have hL := cube_body n
  have him : B '' cube n = dilate (Real.sqrt 3) (O '' cube n) := by
    rw [dilate, Set.image_image]
    rfl
  rw [← him]
  change _ ≤ w2sq (unif (A '' cornerCut n ε)) (unif (B '' cube n))
  obtain ⟨ν, hν₁, hν₂, hν⟩ := product_coupling (hK.frame A) (hL.frame B)
  apply le_csInf
  · exact ⟨_, ν, hν₁, hν₂, hν, rfl⟩
  rintro _ ⟨μ, hμ₁, hμ₂, hi, rfl⟩
  have h₁ : MeasurePreserving Prod.fst μ (U (A '' cornerCut n ε)) := ⟨measurable_fst, hμ₁⟩
  have h₂ : MeasurePreserving Prod.snd μ (U (B '' cube n)) := ⟨measurable_snd, hμ₂⟩
  have hX := (frame_preserving A hK).comp h₁
  have hY := (frame_preserving B hL).comp h₂
  rw [sub_le_iff_le_add, div_le_iff₀ (radialConst_pos hn), mul_comm, sub_le_iff_le_add]
  apply integrate_test hK hL μ hX hY hi hf hk hg
  intro z hx hy
  apply (ht _ hx _ hy).trans
  apply add_le_add_left
  have hb := radial_control hn i he hu hO hx hy
  change _ ≤ radialConst n *
    (sqNorm (A (A.symm z.1) - B (B.symm z.2)) + loss n ε ^ 2) at hb
  rw [A.apply_symm_apply, B.apply_symm_apply] at hb
  exact hb

/-- Dual comparison for the infimum over *all* orthogonal frames. -/
theorem test_transport (hn : 2 ≤ n) (i : Fin n) (he : 0 < ε) (hu : ε < 1 / 64)
    {f k g : Space n → ℝ} (hf : Integrable f (U (cube n)))
    (hk : Integrable k (U (cornerCut n ε))) (hg : Integrable g (U (cube n)))
    (ht : ∀ x ∈ cornerCut n ε, ∀ y ∈ cube n,
      f y - k x ≤ (depth x - depth y) ^ 2 + g y) :
    (∫ y, f y ∂U (cube n)) - (∫ x, k x ∂U (cornerCut n ε)) ≤
      radialConst n * (transportSq (unif (iso i ε)) + loss n ε ^ 2) +
      (∫ y, g y ∂U (cube n)) := by
  have : Nonempty {O : Frame n // ortho O} :=
    ⟨LinearEquiv.refl ℝ _, fun _ => rfl⟩
  rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ (radialConst_pos hn),
    ← sub_le_iff_le_add]
  exact le_ciInf fun O => test_w2 hn i he hu O.val O.property hf hk hg ht

end TransportLower
end CubeLocal
