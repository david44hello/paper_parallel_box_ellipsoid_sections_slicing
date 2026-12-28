-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.EdgesVariation
@[expose] public section

noncomputable section
open NormedSpace Set Filter MeasureTheory Module
open scoped Topology NNReal RealInnerProductSpace
namespace Fibers.Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Equality in the two triangle inequalities for each pair of coordinate probes. -/
def Aligned (b : Basis ι ℝ E) (W : (E →ₗ[ℝ] ℝ) → ℝ) : Prop :=
  ∀ i k, i ≠ k → W (b.coord i + b.coord k) + W (b.coord i - b.coord k) =
                  (W (b.coord i) + W (b.coord k)) + (W (b.coord i) + W (b.coord k))

theorem aligned_iff (b : Basis ι ℝ E) (a : ι → E) :
    Aligned b (width a) ↔
      ∀ i k, i ≠ k → ∀ j, b.coord i (a j) = 0 ∨ b.coord k (a j) = 0 := by
  unfold Aligned width
  simp only [LinearMap.add_apply, LinearMap.sub_apply, ← Finset.sum_add_distrib]
  refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun _ => ?_
  have tri (x y : ℝ) : |x+y| + |x-y| ≤ (|x|+|y|)+(|x|+|y|) := by
    rw [sub_eq_add_neg]
    exact add_le_add (abs_add_le x y) (by simpa using abs_add_le x (-y))
  rw [Finset.sum_eq_sum_iff_of_le (fun j _ => tri _ _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j => ?_
  generalize b.coord i (a j) = x
  generalize b.coord k (a j) = y
  constructor
  · intro h
    by_contra! hn
    simp only [abs_eq_max_neg, max_def] at h
    grind
  · rintro (rfl | rfl) <;> simp

theorem aligned_self (b : Basis ι ℝ E) : Aligned b (width b) := by
  classical
  rw [aligned_iff]
  intro i k hik j
  by_cases hij : j = i
  · right
    simp [Basis.coord_apply, hij, Ne.symm hik]
  · left
    simp [Basis.coord_apply, Ne.symm hij]

theorem width_coord (b : Basis ι ℝ E) (i : ι) : width b (b.coord i) = 1 := by
  classical
  simp [width, Basis.coord_apply, Finsupp.single_apply, apply_ite abs]

/-- No mixing of coordinates, together with positive widths, assigns one generator
to each axis. The assignment is bijective because the two index sets have equal size. -/
theorem matching (b : Basis ι ℝ E) (a : ι → E) (h : Aligned b (width a))
    (hp : ∀ i, 0 < width a (b.coord i)) :
    ∃ p : Equiv.Perm ι, ∀ i, a (p i) = b.coord i (a (p i)) • b i ∧
      |b.coord i (a (p i))| = width a (b.coord i) := by
  classical
  have hm := (aligned_iff b a).mp h
  have hex (i : ι) : ∃ j, b.coord i (a j) ≠ 0 := by
    by_contra! he
    simpa [width, he] using hp i
  choose q hq using hex
  have off {i k : ι} (hne : i ≠ k) : b.coord k (a (q i)) = 0 :=
    (hm i k hne (q i)).resolve_left (hq i)
  have hin : Function.Injective q := by
    intro i k he
    by_contra hne
    exact hq k (he ▸ off hne)
  let p := Equiv.ofBijective q hin.bijective_of_finite
  refine ⟨p, fun i => ⟨?_, ?_⟩⟩
  · exact (b.sum_repr (a (p i))).symm.trans (Finset.sum_eq_single i
      (fun k _ hk => by
        change b.coord k (a (q i)) • b k = 0
        rw [off hk.symm, zero_smul]) (by simp))
  · unfold width
    rw [← Equiv.sum_comp p (fun j => |b.coord i (a j)|)]
    exact (Finset.sum_eq_single (s := Finset.univ) i (fun k _ hk => by
      change |b.coord i (a (q k))| = 0
      rw [off hk, abs_zero]) (by simp)).symm

theorem signed_permutation (b : Basis ι ℝ E) (a : ι → E) (he : width a = width b) :
    ∃ p : Equiv.Perm ι, ∃ r : ι → ℝ, (∀ i, |r i| = 1) ∧ (∀ i, r i • a (p i) = b i) := by
  obtain ⟨p, hp⟩ := matching b a (by rw [he]; exact aligned_self b)
    (fun i => by rw [he, width_coord]; exact zero_lt_one)
  let r (i : ι) := b.coord i (a (p i))
  have hr (i : ι) : |r i| = 1 := by rw [show |r i| = _ from (hp i).2, he, width_coord]
  refine ⟨p, r, hr, fun i => ?_⟩
  have hsq : r i * r i = 1 := by rw [← sq, ← sq_abs, hr, one_pow]
  calc
    _ = r i • r i • b i := congrArg (r i • ·) (hp i).1
    _ = _ := by rw [smul_smul, hsq, one_smul]

theorem width_reindex (a : ι → E) (p : Equiv.Perm ι) (r : ι → ℝ) (hr : ∀ i, |r i| = 1) :
    width (fun i => r i • a (p i)) = width a := by
  funext v
  simpa only [width, map_smul, smul_eq_mul, abs_mul, hr, one_mul] using
    (show width (fun i => a (p i)) v = width a v from Equiv.sum_comp p (fun j => |v (a j)|))

open Classical in
/-- Two fixed probes straddle just one edge. Perturbing each by a coordinate
functional reads off that coordinate of the two exposed vertices. -/
def probe (b : Basis ι ℝ E) (i : ι) (d : Bool) : E →ₗ[ℝ] ℝ :=
  b.constr ℝ (fun j => if d = true ∧ j = i then (-2 : ℝ) else 2)

def Chart (b : Basis ι ℝ E) (a : ι → E) : Prop :=
  ∀ i k j, ∀ d : Bool,
    |b.coord k (a j)| < |probe b i d (a j)| ∧
    0 < probe b i d (b j) * probe b i d (a j)

omit [Fintype ι] in
theorem chart_ne {b : Basis ι ℝ E} {a : ι → E} (h : Chart b a) (i : ι) : a i ≠ 0 := by
  intro he
  simpa [he] using (h i i i true).2

theorem probe_diff {b : Basis ι ℝ E} {a : ι → E} (h : Chart b a)
    (i k : ι) (d : Bool) [DecidableEq ι] :
    width a (probe b i d + b.coord k) - width a (probe b i d) =
    ∑ j, if d = true ∧ j = i then -b.coord k (a j) else b.coord k (a j) := by
  unfold width
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨h1, h2⟩ := h i k j d
  rw [show probe b i d (b j) = (if d = true ∧ j = i then -2 else 2) by
      simp only [probe, Basis.constr_basis]; split_ifs <;> rfl] at h2
  rw [LinearMap.add_apply]
  split_ifs at h2 ⊢ with hj
  · have hneg : probe b i d (a j) < 0 := by linarith
    rw [abs_of_neg hneg] at h1
    rw [abs_of_neg (by linarith [le_abs_self (b.coord k (a j))] :
      probe b i d (a j) + b.coord k (a j) < 0), abs_of_neg hneg]
    ring
  · have hpos : 0 < probe b i d (a j) := by linarith
    rw [abs_of_pos hpos] at h1
    rw [abs_of_pos (by linarith [neg_le_abs (b.coord k (a j))] :
      0 < probe b i d (a j) + b.coord k (a j)), abs_of_pos hpos]
    ring

theorem recover {b : Basis ι ℝ E} {a : ι → E} (h : Chart b a) (i k : ι) :
    (width a (probe b i false + b.coord k) - width a (probe b i false)) -
    (width a (probe b i true + b.coord k) - width a (probe b i true)) =
      2 * b.coord k (a i) := by
  classical
  rw [probe_diff h, probe_diff h, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [two_mul]
  · intro j _ hji
    simp [hji]
  · simp

variable [FiniteDimensional ℝ E]

theorem chart_nhds (b : Basis ι ℝ E) : ∀ᶠ a in 𝓝 (b : ι → E), Chart b a := by
  classical
  unfold Chart
  simp only [eventually_all]
  intro i k j d
  have h1 : |b.coord k (b j)| < |probe b i d (b j)| := by
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, probe,
      Basis.constr_basis]
    split_ifs <;> norm_num
  have h2 := mul_self_pos.mpr (abs_pos.mp ((abs_nonneg _).trans_lt h1))
  have ct (v : E →ₗ[ℝ] ℝ) : Continuous (fun a : ι → E => v (a j)) :=
    v.continuous_of_finiteDimensional.comp (continuous_apply j)
  exact (Tendsto.eventually_lt (ct (b.coord k)).abs.continuousAt.tendsto
    (ct (probe b i d)).abs.continuousAt.tendsto h1).and
    (((continuous_const (y := probe b i d (b j))).mul (ct (probe b i d))).continuousAt.eventually (lt_mem_nhds h2))

theorem width_continuous (v : E →ₗ[ℝ] ℝ) :
    Continuous (fun a : ι → E => width a v) := by
  apply continuous_finsetSum
  intro j _
  exact (v.continuous_of_finiteDimensional.comp (continuous_apply j)).abs

/-- Existence of compatible local choices follows by compactness and uniqueness
up to signed permutation. The choices need no initial continuity hypothesis. -/
theorem eventually_chart {X : Type*} [MetricSpace X]
    {W : X → (E →ₗ[ℝ] ℝ) → ℝ} {x : X} {B : Set (ι → E)}
    (hB : IsCompact B) (hW : ∀ v, ContinuousAt (fun y => W y v) x)
    (hrep : ∀ᶠ y in 𝓝 x, ∃ a ∈ B, W y = width a)
    (b : Basis ι ℝ E) (hb : W x = width b) :
    ∀ᶠ y in 𝓝 x, ∃ a, W y = width a ∧ Chart b a := by
  by_contra h
  have hf := (not_eventually.mp h).and_eventually hrep
  let bad := {y | (¬ ∃ a, W y = width a ∧ Chart b a) ∧ ∃ a ∈ B, W y = width a}
  have hcl : x ∈ closure bad := mem_closure_iff_frequently.mpr hf
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hcl
  choose a ha hw using fun n => (hu n).2
  obtain ⟨c, _, φ, hφ, hlim⟩ := hB.tendsto_subseq ha
  have he : width c = width b := by
    rw [← hb]
    funext v
    apply tendsto_nhds_unique ((width_continuous v).continuousAt.tendsto.comp hlim)
    exact ((hW v).tendsto.comp (hux.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => congrFun (hw (φ n)) v)
  obtain ⟨p, r, hr, heq⟩ := signed_permutation b c he
  have ht : Tendsto (fun n i => r i • a (φ n) (p i)) atTop (𝓝 (b : ι → E)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [← heq i]
    exact tendsto_const_nhds.smul (tendsto_pi_nhds.mp hlim (p i))
  obtain ⟨n, hn⟩ := (ht.eventually (chart_nhds b)).exists
  exact (hu (φ n)).1 ⟨_, (hw _).trans (width_reindex _ p r hr).symm, hn⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [Fintype ι] in
private theorem lip_sum {s : Set ℝ} {f : ι → ℝ → E}
    (h : ∀ i, ∃ C, LipschitzOnWith C (f i) s) (u : Finset ι) :
    ∃ C, LipschitzOnWith C (fun t => ∑ i ∈ u, f i t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨0, by simp only [Finset.sum_empty]; exact (LipschitzWith.const _).lipschitzOnWith⟩
  | @insert i u hi ih =>
    obtain ⟨_, h₁⟩ := h i
    obtain ⟨_, h₂⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨_, h₁.add h₂⟩

omit [FiniteDimensional ℝ E] in
theorem chart_lipschitz {b : Basis ι ℝ E} {a : ℝ → ι → E} {s : Set ℝ}
    (hc : ∀ x ∈ s, Chart b (a x))
    (hl : ∀ v, ∃ C, LipschitzOnWith C (fun x => width (a x) v) s)
    (i : ι) : ∃ C, LipschitzOnWith C (fun x => a x i) s := by
  let f (k : ι) (d : Bool) (x : ℝ) :=
    width (a x) (probe b i d + b.coord k) - width (a x) (probe b i d)
  have h (k : ι) (d : Bool) : ∃ C, LipschitzOnWith C (f k d) s :=
    ⟨_, (hl _).choose_spec.sub (hl _).choose_spec⟩
  let g (k : ι) (x : ℝ) := (f k false x - f k true x) • ((2:ℝ)⁻¹ • b k)
  have hg (k : ι) : ∃ C, LipschitzOnWith C (g k) s :=
    ⟨_, (ContinuousLinearMap.toSpanSingleton ℝ ((2:ℝ)⁻¹ • b k)).lipschitzWith.comp_lipschitzOnWith
      ((h k false).choose_spec.sub (h k true).choose_spec)⟩
  have he (x : ℝ) (hx : x ∈ s) : a x i = ∑ k, g k x := by
    refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl ?_)
    intro k _
    dsimp only [g, f]
    rw [recover (hc x hx), smul_smul, Basis.coord_apply]
    congr 1
    ring
  obtain ⟨C, hC⟩ := lip_sum hg Finset.univ
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [he x hx, he y hy]
  exact hC.dist_le_mul x hx y hy

omit [FiniteDimensional ℝ E] in
theorem aligned_congr (c : Basis ι ℝ E) {a b : ι → E} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (he : ∀ i, NormedSpace.normalize (a i) = NormedSpace.normalize (b i)) :
    Aligned c (width a) ↔ Aligned c (width b) := by
  have hz (i j : ι) : c.coord i (a j) = 0 ↔ c.coord i (b j) = 0 := by
    have h := congrArg (c.coord i) (he j)
    have h' := iff_of_eq (congrArg (· = (0 : ℝ)) h)
    simpa [NormedSpace.normalize, ha j, hb j] using h'
  simp only [aligned_iff, hz]

open Metric in
/-- A chart on a neighborhood of an arbitrary parameter can be chosen Lipschitz.
The bound comes from concavity on a slightly larger set. -/
theorem local_frame {s : Set ℝ} {W : ℝ → (E →ₗ[ℝ] ℝ) → ℝ} {B : Set (ι → E)}
    (hs : IsOpen s) (hc : ∀ v, ConcaveOn ℝ s (fun x => W x v))
    (hB : IsCompact B)
    (hr : ∀ x ∈ s, ∃ b : Basis ι ℝ E, (b : ι → E) ∈ B ∧ W x = width b)
    {x : ℝ} (hx : x ∈ s) :
    ∃ u ∈ 𝓝 x, IsOpen u ∧ Convex ℝ u ∧ u ⊆ s ∧ ∃ a : ℝ → ι → E,
      (∀ y ∈ u, W y = width (a y)) ∧ (∀ i y, y ∈ u → a y i ≠ 0) ∧
      (∀ i, ∃ C, LipschitzOnWith C (fun y => a y i) u) := by
  obtain ⟨b, _, hb⟩ := hr x hx
  have hW (v) := ((hc v).continuousOn hs).continuousAt (hs.mem_nhds hx)
  have he : ∀ᶠ y in 𝓝 x, ∃ a ∈ B, W y = width a := by
    filter_upwards [hs.mem_nhds hx] with y hy
    obtain ⟨d, hd⟩ := hr y hy
    exact ⟨d, hd⟩
  obtain ⟨r, hpos, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_chart hB hW he b hb)
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  let u := ball x (min r δ)
  have hur : u ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have hud : u ⊆ closedBall x δ :=
    (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hu : ∀ y ∈ u, ∃ a, W y = width a ∧ Chart b a := fun _ h => hsub (hur h)
  choose! a ha hch using hu
  refine ⟨u, ball_mem_nhds _ (lt_min hpos hδ), isOpen_ball, convex_ball _ _, hud.trans hd,
    a, ha, fun i y hy => chart_ne (hch y hy) i, chart_lipschitz hch ?_⟩
  intro v
  obtain ⟨C, hC⟩ := ((hc v).locallyLipschitzOn hs |>.mono hd).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x δ)
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [← ha y hy, ← ha z hz]
  exact hC.dist_le_mul y (hud hy) z (hud hz)

/-- On an open interval a fixed set of axes fits either every fiber or none. -/
theorem along {s : Set ℝ} {W : ℝ → (E →ₗ[ℝ] ℝ) → ℝ} {B : Set (ι → E)}
    (hs : IsOpen s) (hcv : Convex ℝ s) (hc : ∀ v, ConcaveOn ℝ s (fun x => W x v))
    (hB : IsCompact B)
    (hr : ∀ x ∈ s, ∃ b : Basis ι ℝ E, (b : ι → E) ∈ B ∧ W x = width b)
    (c : Basis ι ℝ E) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    Aligned c (W x) ↔ Aligned c (W y) := by
  refine hcv.isPreconnected.induction₂ (fun z t => Aligned c (W z) ↔ Aligned c (W t)) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
  intro z hz
  obtain ⟨u, hu, h1, h2, h3, a, ha, hn, hl⟩ := local_frame hs hc hB hr hz
  have hcu (v) : ConcaveOn ℝ u (fun t => width (a t) v) :=
    ((hc v).subset h3 h2).congr fun t ht => congrFun (ha t ht) v
  have hzu := mem_of_mem_nhds hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with t ht
  rw [ha z hzu, ha t ht]
  exact aligned_congr c (fun i => hn i z hzu) (fun i => hn i t ht)
    (unit_constant (a := fun i t => a t i) h1 h2 hcu hl hn hzu ht)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem fixed_directions {s : Set X} {W : X → (E →ₗ[ℝ] ℝ) → ℝ} {B : Set (ι → E)}
    (hs : IsOpen s) (hcv : Convex ℝ s) (hc : ∀ v, ConcaveOn ℝ s (fun x => W x v))
    (hB : IsCompact B)
    (hr : ∀ x ∈ s, ∃ b : Basis ι ℝ E, (b : ι → E) ∈ B ∧ W x = width b)
    (c : Basis ι ℝ E) {x : X} (hx : x ∈ s) (he : W x = width c) :
    ∀ y ∈ s, Aligned c (W y) := by
  intro y hy
  let l := AffineMap.lineMap (k := ℝ) x y
  have h0 : l 0 = x := AffineMap.lineMap_apply_zero _ _
  have h1 : l 1 = y := AffineMap.lineMap_apply_one _ _
  have ht : IsOpen (l ⁻¹' s) := hs.preimage l.continuous_of_finiteDimensional
  have hu := along (W := fun t => W (l t)) ht (hcv.affine_preimage l)
    (fun v => (hc v).comp_affineMap l) hB (fun t h => hr (l t) h) c
    (x := 0) (y := 1) (by simpa only [mem_preimage, h0]) (by simpa only [mem_preimage, h1])
  rw [h0, h1, he] at hu
  exact hu.mp (aligned_self c)

end Fibers.Edges
