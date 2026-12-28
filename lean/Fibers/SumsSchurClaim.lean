-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurRigid

@[expose] public section
/-! # Line gluing with rigidity
The exact line theorem of Fibers.Definitions.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section Gluing
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i+1))}

abbrev Pieces (d : Fin k → ℕ) := (i : Fin k) → Vec (d i+1)

/-- The universal sum map in the common-axis coordinates. -/
def joinLinear (s : Slots d ≃ Fin N) : Pieces d →ₗ[ℝ] Vec N where
  toFun := joinMap s
  map_add' x y := by
    ext j
    obtain ⟨_ | ⟨i,j⟩,rfl⟩ := s.surjective j
    · simp only [join_left, Pi.add_apply, head, Finset.sum_add_distrib]
    · simp only [join_right, Pi.add_apply, rest]
  map_smul' t x := by
    ext j
    obtain ⟨_ | ⟨i,j⟩,rfl⟩ := s.surjective j
    · simp only [join_left, Pi.smul_apply, head, RingHom.id_apply, Finset.smul_sum]
    · simp only [join_right, Pi.smul_apply, rest, RingHom.id_apply]

theorem joinLinear_surjective (hk : 0 < k) (s : Slots d ≃ Fin N) :
    Function.Surjective (joinLinear s) := by
  intro z
  let a : Fin k := ⟨0,hk⟩
  let v : Pieces d := fun i => Fin.cons (if i = a then z (s none) else 0)
    (fun j => z (s (some ⟨i,j⟩)))
  refine ⟨v,?_⟩
  change joinMap s v = z
  ext l
  obtain ⟨_ | ⟨i,j⟩,rfl⟩ := s.surjective l
  · simp [v]
  · simp [v]

theorem body_quotient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Set E} (hV : Body V) (Q : E →ₗ[ℝ] F) (hQ : Function.Surjective Q) :
    Body (Q '' V) := by
  let q : E →L[ℝ] F := ⟨Q, Q.continuous_of_finiteDimensional⟩
  have ho : IsOpenMap Q := q.isOpenMap hQ
  exact ⟨hV.1.image Q.continuous_of_finiteDimensional, hV.2.1.linear_image Q,
    (hV.2.2.image Q).mono (ho.image_interior_subset _)⟩

theorem pi_body (hk : ∀ i, Body (K i)) : Body (Set.univ.pi K) := by
  refine ⟨isCompact_univ_pi fun i => (hk i).1, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i hi
    exact (hk i).2.1 (hx i hi) (hy i hi) ha hb hab
  · rw [interior_pi_set Set.finite_univ]
    choose x hx using fun i => (hk i).2.2
    exact ⟨x, Set.mem_univ_pi.mpr hx⟩

theorem alongLine_body (hk0 : 0 < k) (s : Slots d ≃ Fin N) (hk : ∀ i, Body (K i)) :
    Body (alongLine d K s) := by
  rw [alongLine_image]
  exact body_quotient (pi_body hk) (joinLinear s) (joinLinear_surjective hk0 s)

theorem centeredBox_of_linear_cube {Z : Set (Vec N)} (hz : Body Z)
    (T : Vec N →ₗ[ℝ] Vec N) (he : Z = T '' Fibers.cube N) : CenteredBox Z := by
  have hdet : T.det ≠ 0 := by
    have hpos := body_volume_pos hz
    rw [he, measureReal_def, Measure.addHaar_image_linearMap] at hpos
    intro h
    simp [h] at hpos
  exact ⟨T.equivOfDetNeZero hdet, he⟩

/-- Read a block's horizontal coordinates from the slots of a single vector. -/
def readBlock (s : Slots d ≃ Fin N) (i : Fin k) : Vec N →ₗ[ℝ] Vec (d i) where
  toFun z j := z (s (some ⟨i,j⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_cube (s : Slots d ≃ Fin N) {t : ℝ} {x : Horizontal d} :
    pack (flatten d) (sumSlots s) (t,x) ∈ Fibers.cube N ↔
      |t| ≤ 1 ∧ ∀ i, x i ∈ Fibers.cube (d i) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa using h (sumSlots s (.inl ()))
    · intro i j
      have ht := h (sumSlots s (.inr ⟨i,j⟩))
      rw [pack_right] at ht
      exact ht
  · rintro ⟨ht,hx⟩ j
    obtain ⟨u | ⟨i,j⟩,rfl⟩ := (sumSlots s).surjective j
    · rwa [pack_left]
    · rw [pack_right]; exact hx i j

theorem read_pack (s : Slots d ≃ Fin N) (t : ℝ) (x : Horizontal d) (i : Fin k) :
    readBlock s i (pack (flatten d) (sumSlots s) (t,x)) = x i := by
  ext j
  exact pack_right (flatten d) (sumSlots s) (t,x) ⟨i,j⟩

end Gluing

section Boxes
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i+1))}

theorem join_shifts (s : Slots d ≃ Fin N) (v : Pieces d) (t u : Fin k → ℝ)
    (ht : ∑ i, t i = ∑ i, u i) :
    joinMap s (fun i => v i + t i • axialUnit (d i)) =
      joinMap s (fun i => v i + u i • axialUnit (d i)) := by
  ext j
  obtain ⟨_ | ⟨i,j⟩,rfl⟩ := s.surjective j
  · simp only [join_left, shift_cons, head_cons, Finset.sum_add_distrib, ht]
  · simp only [join_right, shift_cons, rest_cons]

theorem alongLine_prisms (hk0 : 0 < k) (s : Slots d ≃ Fin N) (hk : ∀ i, Body (K i))
    (L : (i : Fin k) → Vec (d i) →ₗ[ℝ] Vec (d i+1)) (q : Fin k → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hpr : ∀ i, Prism (K i) (L i) (q i)) :
    CenteredBox (alongLine d K s) := by
  let T : Vec N →ₗ[ℝ] Vec N := (joinLinear s).comp (LinearMap.pi fun i =>
    (L i).comp (readBlock s i) +
      (LinearMap.proj (s none)).smulRight (q i • axialUnit (d i)))
  have hT (z : Vec N) : T z = joinMap s
      (fun i => L i (readBlock s i z) + (z (s none) * q i) • axialUnit (d i)) := by
    simp only [← smul_smul]
    rfl
  apply centeredBox_of_linear_cube (alongLine_body hk0 s hk) T
  rw [alongLine_image]
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose x hx t ht he using fun i => (hpr i (v i)).mp (Set.mem_univ_pi.mp hv i)
    have hb : (∑ i, t i) ∈ interval (∑ i, q i) 0 := by
      rw [interval_iff, sub_zero]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ht i)
    obtain ⟨u,hu,hu'⟩ := interval_position hb
    rw [zero_add, Finset.mul_sum] at hu'
    refine ⟨pack (flatten d) (sumSlots s) (u,x), (pack_cube s).mpr ⟨hu,hx⟩, ?_⟩
    rw [hT, ← sumSlots_left, pack_left]
    simp only [read_pack]
    rw [show v = fun i => L i (x i) + t i • axialUnit (d i) from funext he]
    exact (join_shifts s (fun i => L i (x i)) t (fun i => u * q i) hu').symm
  · rintro ⟨z,hz,rfl⟩
    rw [hT]
    refine ⟨_, Set.mem_univ_pi.mpr ?_, rfl⟩
    intro i
    refine (hpr i _).mpr ⟨readBlock s i z, fun j => hz (s (some ⟨i,j⟩)),
      z (s none) * q i, ?_, rfl⟩
    rw [abs_mul, abs_of_nonneg (hq i)]
    exact mul_le_of_le_one_left (hq i) (hz _)

/-- In the single summand case the slots simply permute its coordinates. -/
theorem alongLine_one (d : Fin 1 → ℕ) (K : ∀ i, Set (Vec (d i+1))) (s : Slots d ≃ Fin N)
    (hk : ∀ i, Body (K i)) (hb : ∀ i, CenteredBox (K i)) :
    CenteredBox (alongLine d K s) := by
  choose A hA using hb
  let T : Vec N →ₗ[ℝ] Vec N := (joinLinear s).comp (LinearMap.pi fun i =>
    (A i).toLinearMap.comp (LinearMap.funLeft ℝ ℝ
      (Fin.cons (s none) (fun j : Fin (d i) => s (some ⟨i,j⟩)) : Fin (d i+1) → Fin N)))
  have hT (z : Vec N) : T z =
      joinMap s (fun i => A i (Fin.cons (z (s none)) (readBlock s i z))) := by
    change joinMap s (fun i => A i _) = _
    apply congrArg (joinMap s)
    funext i
    apply congrArg (A i)
    ext j
    cases j using Fin.cases <;> simp [LinearMap.funLeft, readBlock]
  apply centeredBox_of_linear_cube (alongLine_body (by decide) s hk) T
  rw [alongLine_image]
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose x hx he using fun i => (show v i ∈ A i '' Fibers.cube (d i+1) by
      rw [← hA i]; exact Set.mem_univ_pi.mp hv i)
    let y := fun i => rest (x i)
    have ht (i : Fin 1) : head (x 0) = head (x i) := by rw [Subsingleton.elim i 0]
    refine ⟨pack (flatten d) (sumSlots s) (head (x 0),y),
      (pack_cube s).mpr ⟨hx 0 0, fun i j => hx i j.succ⟩,?_⟩
    rw [hT, ← sumSlots_left, pack_left]
    apply congrArg (joinMap s)
    funext i
    simp only [read_pack, y, ht i, cons_head_rest, he]
  · rintro ⟨z,hz,rfl⟩
    rw [hT]
    refine ⟨_, Set.mem_univ_pi.mpr ?_, rfl⟩
    intro i
    rw [hA]
    refine ⟨_, ?_, rfl⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hz (s none)
    | succ j => rw [Fin.cons_succ]; exact hz (s (some ⟨i,j⟩))

end Boxes

section Rigidity
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i+1))}

theorem extra_pos (hk2 : 1 < k) (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i))
    (i : Fin k) : 0 < (∑ j, halfChordMean (K j)) - halfChordMean (K i) := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine Finset.sum_pos (fun j _ => halfChordMean_pos (hK j).1 (hK j).2) ?_
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
  omega

theorem alongLine_of_plus_boxes (hk0 : 0 < k) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i))
    (hbox : ∀ i, CenteredBox (Fibers.enlarge (K i)
      ((∑ j, halfChordMean (K j)) - halfChordMean (K i)))) :
    CenteredBox (alongLine d K s) := by
  by_cases h : k = 1
  · subst k
    apply alongLine_one d K s (fun i => (hK i).1)
    intro i
    rw [Subsingleton.elim i 0]
    simpa [enlarge_zero] using hbox (0 : Fin 1)
  · have hk2 : 1 < k := by omega
    choose L q hq hpr using fun i =>
      prism_of_enlarge (hK i).1 (extra_pos hk2 hK i) (hbox i)
    exact alongLine_prisms hk0 s (fun i => (hK i).1) L q hq hpr

/-- Reusable gluing rule. The induction hypotheses concern just the enlarged
factors. The conclusion includes both the sign and rigidity of the sum. -/
theorem sharp_alongLine (hk0 : 0 < k) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i))
    (hplus : ∀ i, Sharp (Fibers.enlarge (K i)
      ((∑ j, halfChordMean (K j)) - halfChordMean (K i)))) :
    Sharp (alongLine d K s) := by
  let p := ∑ j, halfChordMean (K j)
  let g := fun i => G (uniform (Fibers.enlarge (K i) (p - halfChordMean (K i))))
  have hcmp : ∑ i, g i ≤ G (uniform (alongLine d K s)) :=
    line_comparison k N hk0 d K s hK
  have hnn : ∀ i, 0 ≤ g i := fun i => (hplus i).1
  refine ⟨(Finset.sum_nonneg fun i _ => hnn i).trans hcmp, ?_, G_centeredBox⟩
  intro hz
  apply alongLine_of_plus_boxes hk0 s hK
  intro i
  have hle := Finset.single_le_sum (f := g) (fun j _ => hnn j) (Finset.mem_univ i)
  exact (hplus i).2.mp (le_antisymm (hle.trans (hcmp.trans_eq hz)) (hnn i))

/-- The complete line theorem in the original project interface. -/
theorem lineClaim : Fibers.LineClaim := by
  intro k N hk0 d K s hK
  exact ⟨line_comparison k N hk0 d K s hK, sharp_alongLine hk0 s hK⟩

end Rigidity

end Fibers.Sums
