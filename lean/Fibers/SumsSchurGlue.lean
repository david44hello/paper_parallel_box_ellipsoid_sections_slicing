-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurClaim

@[expose] public section
/-! # Coordinate changes for a line quotient
Identifying directions and gluing sharp factors.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section AxisChange
variable {n : ℕ}

/-- Add the segment with endpoints ±a v. The vector v need not be normalized. -/
def segmentAdd {E : Type} [AddCommGroup E] [Module ℝ E] (K : Set E) (v : E) (a : ℝ) : Set E :=
  {z | ∃ x ∈ K, ∃ t : ℝ, |t| ≤ a ∧ z = x + t • v}

theorem axis_change (v : Vec (n+1)) (hv : v ≠ 0) :
    ∃ A : Vec (n+1) ≃ₗ[ℝ] Vec (n+1), A v = axialUnit n := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ _ v hv
  let f := LinearEquiv.toSpanNonzeroSingleton ℝ _ (axialUnit n) (axial_ne_zero n)
  obtain ⟨A,hA⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨A,?_⟩
  have h := hA (e 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [e,f] using h.symm

theorem segmentAdd_image {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Q : E →ₗ[ℝ] F) (K : Set E) (v : E) (a : ℝ) :
    segmentAdd (Q '' K) (Q v) a = Q '' segmentAdd K v a := by
  ext z
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, t,ht,rfl⟩
    exact ⟨x + t • v, ⟨x,hx,t,ht,rfl⟩, by rw [map_add, map_smul]⟩
  · rintro ⟨_,⟨x,hx,t,ht,rfl⟩,rfl⟩
    exact ⟨Q x,⟨x,hx,rfl⟩,t,ht,by rw [map_add, map_smul]⟩

theorem enlarge_image (A : Vec (n+1) ≃ₗ[ℝ] Vec (n+1)) {v : Vec (n+1)}
    (hv : A v = axialUnit n) (K : Set (Vec (n+1))) (a : ℝ) :
    Fibers.enlarge (A '' K) a = A '' segmentAdd K v a := by
  have he : Fibers.enlarge (A '' K) a = segmentAdd (A '' K) (axialUnit n) a :=
    Set.ext fun _ => mem_enlarge
  rw [he, ← hv]
  exact segmentAdd_image A.toLinearMap K v a

/-- Segment addition preserves the hypotheses needed for a subsequent gluing. -/
theorem segmentAdd_body {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hk : Body K) (v : E) {a : ℝ} (ha : 0 ≤ a) :
    Body (segmentAdd K v a) := by
  have he : segmentAdd K v a =
      (fun p : E × ℝ => p.1 + p.2 • v) '' (K ×ˢ Icc (-a) a) := by
    ext z
    constructor
    · rintro ⟨x,hx,t,ht,rfl⟩
      exact ⟨(x,t),⟨hx,abs_le.mp ht⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
      exact ⟨x,hx,t,abs_le.mpr ht,rfl⟩
  refine ⟨he.symm ▸ (hk.1.prod isCompact_Icc).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨x,hx,t,ht,rfl⟩ _ ⟨y,hy,u,hu,rfl⟩ r s hr hs hrs
    refine ⟨_, hk.2.1 hx hy hr hs hrs, r • t + s • u,
      abs_le.mpr (convex_Icc (-a) a (abs_le.mp ht) (abs_le.mp hu) hr hs hrs), ?_⟩
    simp only [smul_add, add_smul, smul_eq_mul, mul_smul]
    abel
  · have hsub : K ⊆ segmentAdd K v a :=
      fun x hx => ⟨x,hx,0,by simpa using ha,by simp⟩
    exact hk.2.2.mono (interior_mono hsub)

theorem segmentAdd_symm {E : Type} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hs : Fibers.Symmetric K) (v : E) (a : ℝ) :
    Fibers.Symmetric (segmentAdd K v a) := by
  have h : ∀ z ∈ segmentAdd K v a, -z ∈ segmentAdd K v a := by
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact ⟨-x,(hs x).mp hx,-t,by rwa [abs_neg],by rw [neg_smul, neg_add]⟩
  exact fun z => ⟨h z, fun hz => neg_neg z ▸ h (-z) hz⟩

end AxisChange

section Quotient
variable {k N : ℕ} {d : Fin k → ℕ}

/-- The horizontal components vanish in the kernel. The remaining axial
coefficients have zero sum. -/
theorem join_eq_zero_iff (s : Slots d ≃ Fin N) (x : Pieces d) :
    joinLinear s x = 0 ↔ ∃ t : Fin k → ℝ, (∑ i, t i) = 0 ∧
      ∀ i, x i = t i • axialUnit (d i) := by
  change joinMap s x = 0 ↔ _
  constructor
  · intro h
    refine ⟨fun i => head (x i), (join_left s x).symm.trans (congrFun h (s none)), ?_⟩
    intro i
    ext j
    cases j using Fin.cases with
    | zero => simp [axialUnit,head]
    | succ j =>
      have hz := (join_right s x i j).symm.trans (congrFun h (s (some ⟨i,j⟩)))
      simp only [rest, Pi.zero_apply] at hz
      simp [axialUnit,hz]
  · rintro ⟨t,ht,he⟩
    ext j
    obtain ⟨_ | ⟨i,j⟩,rfl⟩ := s.surjective j
    · simpa [he, head, axialUnit] using ht
    · simp [he, rest, axialUnit]

/-- A quotient identifying the unit axes factors through the coordinate sum. -/
theorem join_ker_le (hk0 : 0 < k) (s : Slots d ≃ Fin N) (Q : Pieces d →ₗ[ℝ] Vec N)
    (hQ : ∀ i j, Q (Pi.single i (axialUnit (d i))) = Q (Pi.single j (axialUnit (d j)))) :
    LinearMap.ker (joinLinear s) ≤ LinearMap.ker Q := by
  intro x hx
  obtain ⟨t,ht,he⟩ := (join_eq_zero_iff s x).mp (LinearMap.mem_ker.mp hx)
  let j : Fin k := ⟨0,hk0⟩
  have e (i) : Pi.single i (x i) = t i • (Pi.single i (axialUnit (d i)) : Pieces d) := by
    ext l z
    by_cases hl : l = i
    · subst l; simp [he]
    · simp [Pi.single_eq_of_ne hl]
  rw [LinearMap.mem_ker, ← Finset.univ_sum_single x, map_sum]
  simp_rw [e, map_smul, fun i => hQ i j]
  rw [← Finset.sum_smul, ht, zero_smul]

/-- An invertible change of output coordinates, from surjectivity and the
universal property. The prescribed slot equivalence fixes the dimension. -/
theorem quotient_equiv (hk0 : 0 < k) (s : Slots d ≃ Fin N) (Q : Pieces d →ₗ[ℝ] Vec N)
    (hsur : Function.Surjective Q)
    (hQ : ∀ i j, Q (Pi.single i (axialUnit (d i))) = Q (Pi.single j (axialUnit (d j)))) :
    ∃ L : Vec N ≃ₗ[ℝ] Vec N, ∀ x, L (joinMap s x) = Q x := by
  let H := join_ker_le hk0 s Q hQ
  let T := (joinLinear s).liftOfSurjective (joinLinear_surjective hk0 s) ⟨Q,H⟩
  have hT (x) : T (joinLinear s x) = Q x := LinearMap.equivOfSurjective_apply _ H
  have hsurT : Function.Surjective T := by
    intro z
    obtain ⟨x,rfl⟩ := hsur z
    exact ⟨_,hT x⟩
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hsurT,hsurT⟩,hT⟩

end Quotient

section ArbitraryAxes
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i+1))}

/-- A linear quotient of the expected dimension identifying arbitrary nonzero
directions is the coordinate construction, up to linear changes on both sides. -/
theorem alongLine_equiv (hk0 : 0 < k) (s : Slots d ≃ Fin N)
    (v : (i : Fin k) → Vec (d i+1)) (hv : ∀ i, v i ≠ 0)
    (Q : Pieces d →ₗ[ℝ] Vec N) (hsur : Function.Surjective Q)
    (hdir : ∀ i j, Q (Pi.single i (v i)) = Q (Pi.single j (v j))) :
    ∃ (A : ∀ i, Vec (d i+1) ≃ₗ[ℝ] Vec (d i+1)) (L : Vec N ≃ₗ[ℝ] Vec N),
      (∀ i, A i (v i) = axialUnit (d i)) ∧
      (∀ x, L (joinMap s (fun i => A i (x i))) = Q x) ∧
      ∀ K : ∀ i, Set (Vec (d i+1)),
        Q '' Set.univ.pi K = L '' alongLine d (fun i => A i '' K i) s := by
  choose A hA using fun i => axis_change (v i) (hv i)
  let P := LinearEquiv.piCongrRight A
  let T := Q.comp P.symm.toLinearMap
  have hs : Function.Surjective T := hsur.comp P.symm.surjective
  have he (i) : P.symm (Pi.single i (axialUnit (d i))) = Pi.single i (v i) := by
    apply P.injective
    rw [P.apply_symm_apply]
    funext j
    by_cases h : j = i
    · subst j; simp [P,hA]
    · simp [P,Pi.single_eq_of_ne h]
  have hd (i j) : T (Pi.single i (axialUnit (d i))) = T (Pi.single j (axialUnit (d j))) := by
    change Q (P.symm _) = Q (P.symm _)
    rw [he,he,hdir]
  obtain ⟨L,hL⟩ := quotient_equiv hk0 s T hs hd
  have h (x) : L (joinMap s (P x)) = Q x := by
    rw [hL]; exact congrArg Q (P.symm_apply_apply x)
  refine ⟨A,L,hA,h,?_⟩
  intro V
  rw [alongLine_image]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨P x, Set.mem_univ_pi.mpr (fun i => ⟨x i,Set.mem_univ_pi.mp hx i,rfl⟩),rfl⟩, h x⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    choose x hx he' using Set.mem_univ_pi.mp hy
    have hxy : P x = y := funext he'
    exact ⟨x,Set.mem_univ_pi.mpr hx, by rw [← hxy,h]⟩

/-- Sharpness passes to a common-line quotient if the component estimates
hold after every nonnegative extension in the corresponding direction. -/
theorem sharp_line_quotient (hk0 : 0 < k) (s : Slots d ≃ Fin N)
    (v : (i : Fin k) → Vec (d i+1)) (hv : ∀ i, v i ≠ 0)
    (Q : Pieces d →ₗ[ℝ] Vec N) (hsur : Function.Surjective Q)
    (hdir : ∀ i j, Q (Pi.single i (v i)) = Q (Pi.single j (v j)))
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i))
    (hext : ∀ i, ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd (K i) (v i) a)) :
    Body (Q '' Set.univ.pi K) ∧ Fibers.Symmetric (Q '' Set.univ.pi K) ∧
      Sharp (Q '' Set.univ.pi K) := by
  obtain ⟨A,L,hA,_,hL⟩ := alongLine_equiv hk0 s v hv Q hsur hdir
  let V (i) := A i '' K i
  have hb (i) : Body (V i) := body_image (A i) (hK i).1
  have hs (i) : Fibers.Symmetric (V i) := symm_image (A i) (hK i).2
  have hZ := alongLine_body hk0 s hb
  have hZs := alongLine_symm s hs
  rw [hL]
  refine ⟨body_image L hZ, symm_image L hZs, (sharp_image_iff L hZ hZs).mpr ?_⟩
  apply sharp_alongLine hk0 s (fun i => ⟨hb i, hs i⟩)
  intro i
  let a := (∑ j, halfChordMean (V j)) - halfChordMean (V i)
  have ha : 0 ≤ a := sub_nonneg.mpr
    (Finset.single_le_sum (f := fun j => halfChordMean (V j))
      (fun j _ => (halfChordMean_pos (hb j) (hs j)).le) (Finset.mem_univ i))
  change Sharp (Fibers.enlarge (A i '' K i) a)
  rw [enlarge_image (A i) (hA i)]
  exact (sharp_image_iff (A i) (segmentAdd_body (hK i).1 (v i) ha)
    (segmentAdd_symm (hK i).2 _ _)).mpr (hext i a ha)

/-- Slot equivalence from the usual dimension formula. -/
def slotsOfDim (d : Fin k → ℕ) (hd : N = (∑ i, d i) + 1) : Slots d ≃ Fin N :=
  Fintype.equivFinOfCardEq (by simp [Slots, Fintype.card_sigma, hd])

end ArbitraryAxes

section Endpoint

/-- A new segment through one endpoint of a product quotient can be added
entirely inside that one factor, with the quotient map unchanged. -/
theorem segmentAdd_endpoint {ι : Type} [DecidableEq ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {F : Type} [AddCommGroup F] [Module ℝ F]
    (Q : ((i : ι) → E i) →ₗ[ℝ] F) (K : ∀ i, Set (E i)) (i : ι) (v : E i) (a : ℝ) :
    segmentAdd (Q '' Set.univ.pi K) (Q (Pi.single i v)) a =
      Q '' Set.univ.pi (Function.update K i (segmentAdd (K i) v a)) := by
  rw [segmentAdd_image]
  apply congrArg (Set.image Q)
  ext z
  constructor
  · rintro ⟨x,hx,t,ht,rfl⟩
    apply Set.mem_univ_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨x i,Set.mem_univ_pi.mp hx i,t,ht,by simp⟩
    · simpa only [Function.update_of_ne hj, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hj, smul_zero, add_zero] using Set.mem_univ_pi.mp hx j
  · intro hz
    have hi := Set.mem_univ_pi.mp hz i
    rw [Function.update_self] at hi
    obtain ⟨x,hx,t,ht,he⟩ := hi
    refine ⟨Function.update z i x, Set.mem_univ_pi.mpr ?_, t, ht, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa using hx
      · simpa only [Function.update_of_ne hj] using Set.mem_univ_pi.mp hz j
    · funext j
      by_cases hj : j = i
      · subst j; simpa using he
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

end Endpoint

section Binary
variable {m n N : ℕ} {S : Set (Vec (m+1))} {T : Set (Vec (n+1))}
    {u : Vec (m+1)} {v : Vec (n+1)}

/-- Binary form suited to the final edge of a tree. The two projected spaces
have dimensions m and n. No coordinate choice for the line is needed. -/
theorem sharp_binary_glue (hN : N = m + n + 1)
    (Q : Vec (m+1) × Vec (n+1) →ₗ[ℝ] Vec N) (hq : Function.Surjective Q)
    (hu : u ≠ 0) (hv : v ≠ 0) (hedge : Q (u,0) = Q (0,v))
    (hS : Body S ∧ Fibers.Symmetric S) (hT : Body T ∧ Fibers.Symmetric T)
    (hSu : ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd S u a))
    (hTv : ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd T v a)) :
    Body (Q '' (S ×ˢ T)) ∧ Fibers.Symmetric (Q '' (S ×ˢ T)) ∧ Sharp (Q '' (S ×ˢ T)) := by
  let d : Fin 2 → ℕ := ![m,n]
  let W := fun i => Vec (d i + 1)
  let A : Pieces d ≃ₗ[ℝ] Vec (m+1) × Vec (n+1) := LinearEquiv.piFinTwo ℝ W
  let w : Pieces d := Fin.cons (α := W) u (Fin.cons v (fun i => Fin.elim0 i))
  let K : ∀ i, Set (W i) :=
    Fin.cons (α := fun i => Set (W i)) S (Fin.cons T (fun i => Fin.elim0 i))
  have hw (i) : w i ≠ 0 := by fin_cases i; exact hu; exact hv
  have hb (i) : Body (K i) ∧ Fibers.Symmetric (K i) := by fin_cases i; exact hS; exact hT
  have hs (i) : ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd (K i) (w i) a) := by
    fin_cases i
    · exact hSu
    · exact hTv
  let P := Q.comp A.toLinearMap
  have hdir (i : Fin 2) : P (Pi.single i (w i)) = Q (u,0) := by
    change Q ((Pi.single i (w i) : Pieces d) 0, (Pi.single i (w i) : Pieces d) 1) = _
    fin_cases i
    · simp only [Fin.zero_eta, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl
    · rw [hedge]
      rfl
  have hdim : N = (∑ i, d i) + 1 := by simpa [d,Fin.sum_univ_two] using hN
  have h := sharp_line_quotient (by decide : 0 < 2) (slotsOfDim d hdim) w hw P
    (hq.comp A.surjective) (fun i j => (hdir i).trans (hdir j).symm) hb hs
  have he : A '' Set.univ.pi K = S ×ˢ T := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Set.mem_univ_pi.mp hx 0, Set.mem_univ_pi.mp hx 1⟩
    · rintro ⟨hz,ht⟩
      obtain ⟨x,rfl⟩ := A.surjective z
      refine ⟨x,Set.mem_univ_pi.mpr ?_,rfl⟩
      intro i
      fin_cases i
      · exact hz
      · exact ht
  rw [← he, Set.image_image]
  exact h

/-- With the exact one-relation kernel, rank-nullity also supplies the dimension. -/
theorem sharp_binary_of_kernel
    (Q : Vec (m+1) × Vec (n+1) →ₗ[ℝ] Vec N) (hq : Function.Surjective Q)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hker : LinearMap.ker Q = Submodule.span ℝ {(u, -v)})
    (hS : Body S ∧ Fibers.Symmetric S) (hT : Body T ∧ Fibers.Symmetric T)
    (hSu : ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd S u a))
    (hTv : ∀ a : ℝ, 0 ≤ a → Sharp (segmentAdd T v a)) :
    N = m + n + 1 ∧ Body (Q '' (S ×ˢ T)) ∧ Fibers.Symmetric (Q '' (S ×ˢ T)) ∧
      Sharp (Q '' (S ×ˢ T)) := by
  have hne : (u, -v) ≠ (0 : Vec (m+1) × Vec (n+1)) := fun h => hu (congrArg Prod.fst h)
  have hd := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, hker, finrank_span_singleton hne,
    Module.finrank_prod] at hd
  simp only [Vec, Module.finrank_pi, Fintype.card_fin] at hd
  have hN : N = m + n + 1 := by omega
  have hedge : Q (u,0) = Q (0,v) := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker,
      show ((u,0) - (0,v) : Vec (m+1) × Vec (n+1)) = (u,-v) by simp]
    exact Submodule.mem_span_singleton_self _
  exact ⟨hN, sharp_binary_glue hN Q hq hu hv hedge hS hT hSu hTv⟩

end Binary

end Fibers.Sums
