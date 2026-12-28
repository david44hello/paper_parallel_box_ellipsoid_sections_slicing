-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
public import Fibers.ParallelDensity
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology Classical
namespace Fibers.Parallel
variable {n : ℕ} {b : ℝ} {K : Set (Vec (n+1))} {V : ℝ → ℝ}

/-- A convex set containing zero and confined to a closed slab is determined,
up to closure, by points at interior heights. -/
theorem slab_subset {A C : Set (Vec (n+1))} (hb : 0 < b)
    (hA : Convex ℝ A) (h0 : 0 ∈ A) (hc : IsClosed C)
    (ht : ∀ z ∈ A, |head z| ≤ b) (he : ∀ z, |head z| < b → z ∈ A → z ∈ C) : A ⊆ C := by
  intro z hz
  have hseg : openSegment ℝ 0 z ⊆ C := by
    rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
    refine he _ ?_ (hA h0 hz hp.le hq.le hpq)
    rw [smul_zero, zero_add, head, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left (ht z hz) hq.le).trans_lt
      (mul_lt_of_lt_one_left hb (by linarith))
  exact closure_minimal hseg hc (segment_subset_closure_openSegment (right_mem_segment ..))

theorem cube_icc (d : ℕ) : cube d = Icc (fun _ => -1) (fun _ => 1) := by
  ext w
  simp only [cube, mem_ofPred_eq, mem_Icc, Pi.le_def, abs_le, forall_and]

variable {T : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)} {f : ℝ → Vec n}

theorem finish_box (hK : Axial K b V) (h : Rectified K b T f)
    (P : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) (hP : ∀ z, P z ∈ cube (n+1) → |head z| ≤ b)
    (hp : ∀ z, |head z| < b → (P z ∈ cube (n+1) ↔ ∀ i, |rest z i| ≤ f |head z| i)) :
    CenteredBox K := by
  let A := T ⁻¹' K
  let C := P ⁻¹' cube (n+1)
  have ha : Convex ℝ A := hK.body.2.1.linear_preimage T.toLinearMap
  have hca : IsClosed A := hK.body.1.isClosed.preimage T.toContinuousLinearEquiv.continuous
  have hcc : IsClosed C := by
    unfold C
    rw [cube_icc]
    exact isClosed_Icc.preimage P.toContinuousLinearEquiv.continuous
  have hc : Convex ℝ C := by
    unfold C
    rw [cube_icc]
    exact (convex_Icc _ _).linear_preimage P.toLinearMap
  have h0 : (0 : Vec (n+1)) ∈ C := by
    change P 0 ∈ cube _
    simp [map_zero, cube]
  have he (z) (hz : |head z| < b) : z ∈ A ↔ z ∈ C := (h.slices z hz).trans (hp z hz).symm
  have h0a : (0 : Vec (n+1)) ∈ A := (he _ (by simpa [head] using hK.pos)).mpr h0
  have eq : A = C := by
    apply Set.Subset.antisymm
    · refine slab_subset hK.pos ha h0a hcc ?_ (fun z hz => (he z hz).mp)
      intro z hz
      have hh := head_bound hK (show T z ∈ K from hz)
      rwa [h.axis] at hh
    · exact slab_subset hK.pos hc h0 hca hP (fun z hz => (he z hz).mpr)
  refine ⟨P.symm.trans T, ?_⟩
  ext y
  constructor
  · intro hy
    have hz : T.symm y ∈ A := (show T (T.symm y) ∈ K by rwa [T.apply_symm_apply])
    rw [eq] at hz
    exact ⟨P (T.symm y), hz, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    have hm : P.symm z ∈ C := (show P (P.symm z) ∈ cube _ by rwa [P.apply_symm_apply])
    rw [← eq] at hm
    exact hm

/-- In the rigid cases use either no mixing or a single sum/difference
of the axial and exceptional coordinates. -/
def testMap (b : ℝ) (l : Vec n →ₗ[ℝ] ℝ) (u : Vec n) :
    Vec (n+1) →ₗ[ℝ] Vec (n+1) where
  toFun z := pack n (head z / b + l (rest z), rest z - (head z / b) • u)
  map_add' x y := by
    have h : rest (x + y) = rest x + rest y := rfl
    rw [h, map_add, ← map_add (pack n)]
    apply congrArg (pack n)
    simp [head, add_div, add_smul]
    constructor <;> abel
  map_smul' r x := by
    have h : rest (r • x) = r • rest x := rfl
    rw [h, map_smul, ← map_smul (pack n)]
    apply congrArg (pack n)
    simp [head, mul_div_assoc, smul_sub, smul_smul, mul_add]

theorem test_inj (hb : 0 < b) {l : Vec n →ₗ[ℝ] ℝ} {u : Vec n}
    (hu : 0 ≤ l u) : Function.Injective (testMap b l u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change pack n (head z / b + l (rest z), rest z - (head z / b) • u) = 0 at hz
  have hp := (pack n).injective ((hz.trans (map_zero (pack n)).symm))
  have hs : head z / b + l (rest z) = 0 := congrArg Prod.fst hp
  have ht : rest z = (head z / b) • u := sub_eq_zero.mp (congrArg Prod.snd hp)
  rw [ht, map_smul, smul_eq_mul, ← mul_one_add] at hs
  have hd : head z / b = 0 := (mul_eq_zero.mp hs).resolve_right (by positivity)
  have h0 : head z = 0 := (div_eq_zero_iff.mp hd).resolve_right hb.ne'
  rw [hd, zero_smul] at ht
  apply (pack n).symm.injective
  rw [unpack, h0, ht, map_zero]
  rfl

def testEquiv (hb : 0 < b) (l : Vec n →ₗ[ℝ] ℝ) (u : Vec n) (hu : 0 ≤ l u) :=
  LinearEquiv.ofInjectiveEndo (testMap b l u) (test_inj hb hu)

theorem test_mem (hb : 0 < b) (l : Vec n →ₗ[ℝ] ℝ) (u : Vec n) (hu : 0 ≤ l u)
    (z : Vec (n+1)) :
    testEquiv hb l u hu z ∈ cube (n+1) ↔ |head z / b + l (rest z)| ≤ 1 ∧
      ∀ i, |rest z i - (head z / b) * u i| ≤ 1 := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨h1, h2⟩ i
    cases i using Fin.cases
    · exact h1
    · exact h2 _

theorem diamond (x y : ℝ) : |x+y| ≤ 1 ∧ |y-x| ≤ 1 ↔ |y| ≤ 1 - |x| := by
  simp only [abs_eq_max_neg, max_def]
  grind

theorem constant_box (hK : Axial K b V) (h : Rectified K b T f)
    (hc : ∀ i t, t ∈ Ico 0 b → f t i = 1) : CenteredBox K := by
  let P := testEquiv hK.pos (0 : Vec n →ₗ[ℝ] ℝ) 0 le_rfl
  have hm (z : Vec (n+1)) : P z ∈ cube (n+1) ↔
      |head z| ≤ b ∧ ∀ i, |rest z i| ≤ 1 := by
    rw [test_mem]
    simp [abs_div, abs_of_pos hK.pos, div_le_iff₀ hK.pos]
  refine finish_box hK h P (fun z hz => ((hm z).mp hz).1) ?_
  intro z hz
  simp only [hm, and_iff_right hz.le, hc _ _ ⟨abs_nonneg _, hz⟩]

theorem diamond_box (hK : Axial K b V) (h : Rectified K b T f) (j : Fin n)
    (hf : ∀ i t, t ∈ Ico 0 b → f t i = if i = j then 1-t/b else 1) :
    CenteredBox K := by
  let l : Vec n →ₗ[ℝ] ℝ := LinearMap.proj j
  let u : Vec n := Pi.single j 1
  have hu : 0 ≤ l u := by change 0 ≤ u j; simp [u]
  let P := testEquiv hK.pos l u hu
  have hm (z : Vec (n+1)) : P z ∈ cube (n+1) ↔
      ∀ i, |rest z i| ≤ if i = j then 1 - |head z| / b else 1 := by
    rw [test_mem]
    have hd : (|head z / b + rest z j| ≤ 1 ∧ |rest z j - head z / b| ≤ 1) ↔
        |rest z j| ≤ 1 - |head z| / b := by
      rw [diamond, abs_div, abs_of_pos hK.pos]
    constructor
    · rintro ⟨h1,h2⟩ i
      by_cases he : i = j
      · subst i
        rw [ite_eq_left rfl]
        exact hd.mp ⟨h1, by simpa [u] using h2 j⟩
      · simpa [u, he] using h2 i
    · intro h
      have hj := hd.mpr (by simpa using h j)
      refine ⟨hj.1, fun i => ?_⟩
      by_cases he : i = j
      · subst i
        simpa [u] using hj.2
      · simpa [u, he] using h i
  refine finish_box hK h P ?_ ?_
  · intro z hz
    have hj := (hm z).mp hz j
    rw [ite_eq_left rfl] at hj
    have hl : |head z| / b ≤ 1 := by linarith [abs_nonneg (rest z j)]
    simpa using (div_le_iff₀ hK.pos).mp hl
  · intro z hz
    simp only [hm, hf _ _ ⟨abs_nonneg _, hz⟩]

theorem rigid (hK : Axial K b V) (h : Rectified K b T f)
    (he : Shape (.finite b) (shift V) f (ones n)) :
    (∀ t ∈ Ico 0 b, V t = V 0) ∧ CenteredBox K := by
  obtain ⟨b', heq, hv, hf⟩ := he
  cases heq
  constructor
  · intro t ht
    have h1 := hv t ht
    rw [shift, shift, sub_self] at h1
    exact sub_eq_zero.mp h1
  · rcases hf with hc | ⟨j, _, hj⟩
    · exact constant_box hK h (fun i t ht => hc t ht i)
    · exact diamond_box hK h j (fun i t ht => hj t ht i)

end Fibers.Parallel
