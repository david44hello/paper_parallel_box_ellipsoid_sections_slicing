-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.SumsSchurBox
public import LogConcaveEntropy278.Uniform
@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Pointwise Classical
namespace Fibers.Polygon
variable {d : ℕ} {K : Set (Vec d)} {P : ℕ → Set (Vec d)}

/-- Keep an interior simplex in every approximant, then add successive
points of a dense sequence together with their negatives. -/
theorem exhaust (hk : Body K) (hs : Fibers.Symmetric K) :
    ∃ P : ℕ → Set (Vec d), Monotone P ∧ (∀ n, P n ⊆ K) ∧
      (∀ n, Body (P n) ∧ Fibers.Symmetric (P n) ∧
        ∃ v : Finset (Vec d), P n = convexHull ℝ (v : Set (Vec d))) ∧
      closure (⋃ n, P n) = K := by
  obtain ⟨x, hx⟩ := hk.2.2
  obtain ⟨b, hb, hsub⟩ := exists_mem_interior_convexHull_affineBasis
    (mem_interior_iff_mem_nhds.mp hx)
  let : Nonempty K := ⟨⟨x, interior_subset hx⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  let y (i : ℕ) := (u i).val
  let v (n : ℕ) := range b ∪ y '' Iic n
  let w (n : ℕ) := v n ∪ -(v n)
  let P (n : ℕ) := convexHull ℝ (w n)
  have hv (n) : (v n).Finite := (finite_range b).union ((finite_Iic n).image y)
  have hw (n) : (w n).Finite := (hv n).union (hv n).neg
  have hm : Monotone v := fun _ _ h => union_subset_union Subset.rfl (image_mono (Iic_subset_Iic.mpr h))
  have hmono : Monotone P := by
    intro i j hij
    exact convexHull_mono (union_subset_union (hm hij) (fun _ h => hm hij h))
  have hvin (n) : v n ⊆ K := by
    refine union_subset ((subset_convexHull ℝ _).trans hsub) ?_
    rintro _ ⟨i, _, rfl⟩
    exact (u i).property
  have hin (n) : P n ⊆ K := by
    refine convexHull_min (union_subset (hvin n) ?_) hk.2.1
    intro a ha
    exact (hs a).mpr (hvin n ha)
  refine ⟨P, hmono, hin, fun n => ⟨⟨(hw n).isCompact_convexHull ℝ, convex_convexHull _ _,
    ⟨x, interior_mono (convexHull_mono (show range b ⊆ w n from
      fun _ h => Or.inl (Or.inl h))) hb⟩⟩, ?_, ⟨(hw n).toFinset, by simp [P]⟩⟩, ?_⟩
  · have hn : -w n = w n := by
      ext z
      change (-z ∈ v n ∨ - -z ∈ v n) ↔ (z ∈ v n ∨ -z ∈ v n)
      rw [neg_neg, or_comm]
    have he : -(P n) = P n := by rw [show P n = convexHull ℝ (w n) from rfl, ← convexHull_neg, hn]
    intro z
    change z ∈ P n ↔ z ∈ -(P n)
    rw [he]
  · refine Subset.antisymm (closure_minimal (iUnion_subset hin) hk.1.isClosed) ?_
    intro z hz
    have hmem := mem_closure_image continuous_subtypeVal.continuousAt (hu ⟨z, hz⟩)
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, subset_convexHull ℝ (w i)
      (Or.inl (Or.inr ⟨i, mem_Iic.mpr le_rfl, rfl⟩))⟩

/-- The union may omit boundary points, all of which lie in a Haar-null set. -/
theorem ae_union (hm : Monotone P) (hp : ∀ n, Body (P n)) (he : closure (⋃ n, P n) = K) :
    (⋃ n, P n) =ᵐ[volume] K := by
  have hc : Convex ℝ (⋃ n, P n) :=
    hm.directed_le.convex_iUnion (fun {i} => (hp i).2.1)
  rw [← he]
  filter_upwards [compl_mem_ae_iff.mpr (hc.addHaar_frontier volume)] with x hx
  exact ⟨fun h => subset_closure h, fun h => interior_subset
    (by by_contra hn; exact hx ⟨h, hn⟩)⟩

theorem set_integrals (hk : Body K) (hm : Monotone P) (hp : ∀ n, Body (P n))
    (hsub : ∀ n, P n ⊆ K) (he : closure (⋃ n, P n) = K)
    {g : Vec d → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ x in P n, g x) atTop (𝓝 (∫ x in K, g x)) := by
  have hi : IntegrableOn g (⋃ n, P n) volume :=
    (hg.continuousOn.integrableOn_compact hk.1).mono_set (iUnion_subset hsub)
  rw [← setIntegral_congr_set (ae_union hm hp he)]
  exact tendsto_setIntegral_of_monotone (fun n => (hp n).1.measurableSet) hm hi

theorem volume_limit (hk : Body K) (hm : Monotone P) (hp : ∀ n, Body (P n))
    (hsub : ∀ n, P n ⊆ K) (he : closure (⋃ n, P n) = K) :
    Tendsto (fun n => volume.real (P n)) atTop (𝓝 (volume.real K)) := by
  simpa using set_integrals hk hm hp hsub he (g := fun _ => 1) continuous_const

theorem cov_formula (hk : Body K) (hs : Fibers.Symmetric K) (i j : Fin d) :
    LogConcaveEntropy278.Affine.cov (uniform K) i j =
      (∫ x in K, x i * x j) * (volume.real K)⁻¹ := by
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, Sums.uniform_mean_zero hs, sub_zero]
  unfold uniform
  simp_rw [← Set.indicator_mul_right K (fun z => z i * z j)]
  rw [integral_indicator hk.1.measurableSet, integral_mul_const]

/-- For nested bodies the overlap of the uniform laws is determined by volume alone. -/
theorem tv_subset {A : Set (Vec d)} (ha : Body A) (hk : Body K) (hs : A ⊆ K) :
    totalVariation (uniform A) (uniform K) = 1 - volume.real A / volume.real K := by
  have hv := Sums.body_volume_pos ha
  have hw := Sums.body_volume_pos hk
  have hf := (Sums.uniform_law ha.1 hv).1
  have hg := (Sums.uniform_law hk.1 hw).1
  have hle : (volume.real K)⁻¹ ≤ (volume.real A)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hv (measureReal_mono hs hk.1.measure_lt_top.ne)
  let q := A.indicator (fun _ => (volume.real K)⁻¹)
  have hq : Integrable q := (integrable_indicator_iff ha.1.measurableSet).mpr
    (continuousOn_const.integrableOn_compact ha.1)
  have he : (fun x => |uniform A x - uniform K x|) =
      fun x => uniform A x + uniform K x - 2 * q x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [uniform, q, indicator_of_mem hx, indicator_of_mem (hs hx),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · simp only [q, indicator_of_notMem hx, show uniform A x = 0 from indicator_of_notMem hx _,
        zero_sub, abs_neg, abs_of_nonneg (hg.nonneg x), zero_add, mul_zero, sub_zero]
  have hsum : Integrable (fun x => uniform A x + uniform K x) :=
    hf.integrable.add hg.integrable
  rw [totalVariation, he, integral_sub hsum (hq.const_mul 2),
    integral_add hf.integrable hg.integrable, hf.mass, hg.mass, integral_const_mul,
    show (∫ x, q x) = _ from integral_indicator_const (volume.real K)⁻¹ ha.1.measurableSet,
    smul_eq_mul, div_eq_mul_inv (volume.real A)]
  ring

theorem gap_limit (hk : Body K) (hs : Fibers.Symmetric K) (hm : Monotone P)
    (hp : ∀ n, Body (P n)) (hps : ∀ n, Fibers.Symmetric (P n))
    (hsub : ∀ n, P n ⊆ K) (he : closure (⋃ n, P n) = K) :
    Tendsto (fun n => G (uniform (P n))) atTop (𝓝 (G (uniform K))) := by
  have hv := volume_limit hk hm hp hsub he
  have hpos := Sums.body_volume_pos hk
  have hent (A : Set (Vec d)) (h : Body A) :
      LogConcaveEntropy278.entropy volume (uniform A) = Real.log (volume.real A) :=
    LogConcaveEntropy278.entropy_uniform h.1.measurableSet (Sums.body_volume_pos h)
  let C (A : Set (Vec d)) := LogConcaveEntropy278.Affine.cov (uniform A)
  have hc : Tendsto (fun n => C (P n)) atTop (𝓝 (C K)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := set_integrals hk hm hp hsub he (g := fun x => x i * x j) (by fun_prop)
    simp only [C, cov_formula hk hs, fun n => cov_formula (hp n) (hps n)]
    exact h.mul (hv.inv₀ hpos.ne')
  have hd : Tendsto (fun n => (C (P n)).det) atTop (𝓝 (C K).det) :=
    (continuous_id.matrix_det.tendsto (C K)).comp hc
  have hn : (C K).det ≠ 0 := (Sums.cov_uniform_pos hk.1 hpos hs).det_pos.ne'
  simp only [G, LogConcaveEntropy278.gap, hent K hk, fun n => hent _ (hp n)]
  exact (((hv.log hpos.ne').const_mul 2).sub_const _).sub (hd.log hn)

/-- Approximation by centrally symmetric full-dimensional polytopes, with
convergence in total variation and convergence of the entropy gap. -/
theorem approx_all (K : Set (Vec d)) (hk : Body K) (hs : Fibers.Symmetric K) :
    ∃ P : ℕ → Set (Vec d),
      (∀ n, Body (P n) ∧ Fibers.Symmetric (P n) ∧
        ∃ v : Finset (Vec d), P n = convexHull ℝ (v : Set (Vec d))) ∧
      Tendsto (fun n => totalVariation (uniform (P n)) (uniform K)) atTop (𝓝 0) ∧
      Tendsto (fun n => G (uniform (P n))) atTop (𝓝 (G (uniform K))) := by
  obtain ⟨P, hm, hsub, hp, he⟩ := exhaust hk hs
  have hb (n) := (hp n).1
  refine ⟨P, hp, ?_, gap_limit hk hs hm hb (fun n => (hp n).2.1) hsub he⟩
  simp_rw [fun n => tv_subset (hb n) hk (hsub n)]
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((volume_limit hk hm hb hsub he).div_const (volume.real K))
  rwa [div_self (Sums.body_volume_pos hk).ne', sub_self] at h

/-- The planar specialization used in Section 5. -/
theorem approx (K : Set (Vec 2)) (hk : Body K) (hs : Fibers.Symmetric K) :
    ∃ P : ℕ → Set (Vec 2),
      (∀ n, Body (P n) ∧ Fibers.Symmetric (P n) ∧
        ∃ v : Finset (Vec 2), P n = convexHull ℝ (v : Set (Vec 2))) ∧
      Tendsto (fun n => totalVariation (uniform (P n)) (uniform K)) atTop (𝓝 0) ∧
      Tendsto (fun n => G (uniform (P n))) atTop (𝓝 (G (uniform K))) :=
  approx_all K hk hs

end Fibers.Polygon
