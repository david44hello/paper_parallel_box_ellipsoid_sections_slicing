-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurBody

@[expose] public section
/-! # Half-width and midpoint on the projected base
Chord data for arbitrary symmetric convex bodies.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section Endpoints
variable {n : ℕ} {K : Set (Vec (n+1))}

def slots (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  ((Equiv.sumComm Unit (Fin n)).trans (Equiv.optionEquivSumPUnit (Fin n)).symm).trans
    (finSuccEquiv n).symm

@[simp] theorem slots_left (n : ℕ) : slots n (.inl ()) = 0 := rfl
@[simp] theorem slots_right (n : ℕ) (j : Fin n) : slots n (.inr j) = j.succ := rfl

@[simp] theorem head_cons (t : ℝ) (x : Vec n) : head (Fin.cons t x : Vec (n+1)) = t := rfl

@[simp] theorem rest_cons (t : ℝ) (x : Vec n) : rest (Fin.cons t x : Vec (n+1)) = x := by
  ext j
  exact Fin.cons_succ _ _ _

@[simp] theorem cons_head_rest (v : Vec (n+1)) : (Fin.cons (head v) (rest v) : Vec (n+1)) = v := by
  ext i
  cases i using Fin.cases <;> simp [head, rest]

@[simp] theorem pack_standard (t : ℝ) (x : Vec n) :
    pack (standard n) (slots n) (t,x) = Fin.cons t x := by
  ext j
  obtain ⟨u | i, rfl⟩ := (slots n).surjective j
  · cases u; rw [pack_left]; rfl
  · rw [pack_right, slots_right, Fin.cons_succ]; rfl

theorem rest_continuous (n : ℕ) : Continuous (rest : Vec (n+1) → Vec n) :=
  continuous_pi fun i => continuous_apply i.succ

theorem base_compact (hk : IsCompact K) : IsCompact (base K) :=
  hk.image (rest_continuous n)

theorem base_symm (hs : Fibers.Symmetric K) : Fibers.Symmetric (base K) := by
  have h : ∀ x ∈ base K, -x ∈ base K := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨-v, (hs v).mp hv, rfl⟩
  exact fun x => ⟨h x, fun hx => neg_neg x ▸ h (-x) hx⟩

def slice (K : Set (Vec (n+1))) (x : Vec n) : Set ℝ := {t | (Fin.cons t x : Vec (n+1)) ∈ K}

def high (K : Set (Vec (n+1))) (x : Vec n) := sSup (slice K x)
def width (K : Set (Vec (n+1))) (x : Vec n) := (high K x + high K (-x)) / 2
def middle (K : Set (Vec (n+1))) (x : Vec n) := (high K x - high K (-x)) / 2

theorem slice_compact (hk : IsCompact K) (x : Vec n) : IsCompact (slice K x) := by
  have he : slice K x = head '' (K ∩ {v | rest v = x}) := by
    ext t
    constructor
    · exact fun ht => ⟨Fin.cons t x, ⟨ht, rest_cons _ _⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hvx⟩, rfl⟩
      change rest v = x at hvx
      change (Fin.cons (head v) x : Vec (n+1)) ∈ K
      rwa [← hvx, cons_head_rest]
  rw [he]
  exact (hk.inter_right (isClosed_eq (rest_continuous n) continuous_const)).image
    (continuous_apply (0 : Fin (n+1)))

theorem mem_base_iff (K : Set (Vec (n+1))) (x : Vec n) :
    x ∈ base K ↔ (slice K x).Nonempty := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨head v, show (Fin.cons (head v) (rest v) : Vec (n+1)) ∈ K by simpa⟩
  · rintro ⟨t,ht⟩
    exact ⟨Fin.cons t x, ht, rest_cons _ _⟩

theorem high_spec (hk : IsCompact K) {x : Vec n} (hx : x ∈ base K) :
    IsGreatest (slice K x) (high K x) :=
  (slice_compact hk x).isGreatest_sSup ((mem_base_iff K x).mp hx)

theorem high_measurable (hk : IsCompact K) : Measurable (high K) := by
  apply measurable_of_Ici
  intro c
  have he : high K ⁻¹' Ici c =
      rest '' (K ∩ {v | c ≤ head v}) ∪ (if c ≤ 0 then (base K)ᶜ else ∅) := by
    ext x
    change c ≤ high K x ↔ _
    by_cases hx : x ∈ base K
    · have hnot : x ∉ (if c ≤ 0 then (base K)ᶜ else ∅) := by split <;> simp [hx]
      rw [Set.mem_union, or_iff_left hnot]
      constructor
      · intro hc
        exact ⟨Fin.cons (high K x) x, ⟨(high_spec hk hx).1, hc⟩, rest_cons _ _⟩
      · rintro ⟨v, ⟨hv,hv'⟩, rfl⟩
        exact le_trans hv' ((high_spec hk hx).2 (show head v ∈ slice K (rest v) by
          change (Fin.cons (head v) (rest v) : Vec (n+1)) ∈ K
          simpa using hv))
    · have h0 := Set.not_nonempty_iff_eq_empty.mp (mt (mem_base_iff K x).mpr hx)
      have hnot : x ∉ rest '' (K ∩ {v | c ≤ head v}) :=
        fun ⟨v, hv, he⟩ => hx ⟨v, hv.1, he⟩
      rw [high, h0, Real.sSup_empty, Set.mem_union, or_iff_right hnot]
      by_cases hc : c ≤ 0 <;> simp [hc, hx]
  rw [he]
  have hc : Continuous (head : Vec (n+1) → ℝ) := continuous_apply 0
  apply MeasurableSet.union
    ((hk.inter_right (isClosed_le continuous_const hc)).image (rest_continuous n)).measurableSet
  split
  · exact (base_compact hk).measurableSet.compl
  · exact MeasurableSet.empty

theorem slice_neg (hs : Fibers.Symmetric K) {t : ℝ} {x : Vec n} :
    t ∈ slice K x ↔ -t ∈ slice K (-x) := by
  have he : (Fin.cons (-t) (-x) : Vec (n+1)) = -(Fin.cons t x : Vec (n+1)) := by
    ext j
    cases j using Fin.cases <;> simp
  exact (hs _).trans (by change _ ↔ (Fin.cons (-t) (-x) : Vec (n+1)) ∈ K; rw [he])

theorem low_spec (hk : IsCompact K) (hs : Fibers.Symmetric K) {x : Vec n} (hx : x ∈ base K) :
    IsLeast (slice K x) (-high K (-x)) := by
  have h := high_spec hk ((base_symm hs x).mp hx)
  refine ⟨(slice_neg hs).mpr (by simpa using h.1), fun t ht => ?_⟩
  exact neg_le.mp (h.2 ((slice_neg hs).mp ht))

theorem width_nonneg (hk : IsCompact K) (hs : Fibers.Symmetric K) :
    ∀ x ∈ base K, 0 ≤ width K x := by
  intro x hx
  have h := (high_spec hk hx).2 (low_spec hk hs hx).1
  unfold width
  linarith

theorem middle_odd (K : Set (Vec (n+1))) (x : Vec n) : middle K (-x) = -middle K x := by
  simp only [middle, neg_neg]
  ring

theorem slice_convex (hc : Convex ℝ K) (x : Vec n) : Convex ℝ (slice K x) := by
  intro a ha b hb r s hr hs hrs
  have h := hc (show (Fin.cons a x : Vec (n+1)) ∈ K from ha)
    (show (Fin.cons b x : Vec (n+1)) ∈ K from hb) hr hs hrs
  have he : (Fin.cons (r • a + s • b) x : Vec (n+1)) =
      r • (Fin.cons a x : Vec (n+1)) + s • (Fin.cons b x : Vec (n+1)) := by
    ext j
    cases j using Fin.cases
    · simp
    · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, ← add_smul, hrs, one_smul]
  change (Fin.cons (r • a + s • b) x : Vec (n+1)) ∈ K
  rwa [he]

theorem body_interval (hk : Body K) (hs : Fibers.Symmetric K) {x : Vec n} (hx : x ∈ base K) :
    slice K x = interval (width K x) (middle K x) := by
  have h : interval (width K x) (middle K x) = Icc (-high K (-x)) (high K x) := by
    unfold interval width middle
    congr 1 <;> ring
  rw [h]
  have lo := low_spec hk.1 hs hx
  have hi := high_spec hk.1 hx
  exact Set.Subset.antisymm (fun _ ht => ⟨lo.2 ht, hi.2 ht⟩)
    ((slice_convex hk.2.1 x).ordConnected.out lo.1 hi.1)

theorem body_chords (hk : Body K) (hs : Fibers.Symmetric K) :
    Chords K (base K) (width K) (middle K) (standard n) (slots n) := by
  intro t x
  rw [pack_standard]
  change t ∈ slice K x ↔ _
  by_cases hx : x ∈ base K
  · rw [body_interval hk hs hx, and_iff_right hx]
  exact iff_of_false (fun ht => hx ((mem_base_iff K x).mpr ⟨t,ht⟩)) (fun h => hx h.1)

end Endpoints

section Projection
variable {n : ℕ} {K : Set (Vec (n+1))}

/-- Uniform law on the base in the coordinates of `Fibers.Definitions`. -/
def baseLaw (K : Set (Vec (n+1))) := ProbabilityTheory.cond volume (base K)

theorem base_volume_pos (hk : Body K) : 0 < volume.real (base K) := by
  let R : Vec (n+1) →L[ℝ] Vec n :=
    { toFun := rest
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := rest_continuous n }
  have hopen : IsOpenMap (rest : Vec (n+1) → Vec n) :=
    R.isOpenMap (fun x => ⟨Fin.cons 0 x, rest_cons 0 x⟩)
  have h := (hopen _ isOpen_interior).measure_pos volume (hk.2.2.image rest)
  exact ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le h
    (measure_mono (Set.image_mono interior_subset)), (base_compact hk.1).measure_lt_top⟩

theorem base_probability (hk : Body K) : IsProbabilityMeasure (baseLaw K) := by
  have hv := ENNReal.toReal_pos_iff.mp (base_volume_pos hk)
  exact cond_isProbabilityMeasure_of_finite hv.1.ne' hv.2.ne

theorem base_invariant (hk : IsCompact K) (hs : Fibers.Symmetric K) :
    (baseLaw K).IsNegInvariant :=
  cond_negInvariant (base_compact hk).measurableSet fun x => (base_symm hs x).symm

theorem base_ae (hk : IsCompact K) : ∀ᵐ x ∂baseLaw K, x ∈ base K :=
  ae_cond_mem (base_compact hk).measurableSet

theorem base_position (hk : Body K) : MemLp id 3 (baseLaw K) := by
  have hprob := base_probability hk
  obtain ⟨C,hC⟩ := (base_compact hk.1).isBounded.exists_norm_le
  exact MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable C ((base_ae hk.1).mono hC)

theorem high_memLp (hk : Body K) : MemLp (high K) 3 (baseLaw K) := by
  have hprob := base_probability hk
  obtain ⟨C,hC⟩ := hk.1.isBounded.exists_norm_le
  refine MemLp.of_bound (high_measurable hk.1).aestronglyMeasurable C ?_
  filter_upwards [base_ae hk.1] with x hx
  exact (norm_le_pi_norm (Fin.cons (high K x) x : Vec (n+1)) 0).trans
    (hC _ (high_spec hk.1 hx).1)

theorem chord_memLp (hk : Body K) (hs : Fibers.Symmetric K) :
    MemLp (width K) 3 (baseLaw K) ∧ MemLp (middle K) 3 (baseLaw K) := by
  have hi := high_memLp hk
  have hi' : MemLp (fun x => high K (-x)) 3 (baseLaw K) :=
    hi.comp_measurePreserving ⟨measurable_neg, (base_invariant hk.1 hs).neg_eq_self⟩
  constructor
  · unfold width
    simpa only [div_eq_mul_inv, Pi.add_apply] using (hi.add hi').mul_const (2:ℝ)⁻¹
  · unfold middle
    simpa only [div_eq_mul_inv, Pi.sub_apply] using (hi.sub hi').mul_const (2:ℝ)⁻¹

theorem standard_preserving (n : ℕ) : MeasurePreserving (standard n) volume volume :=
  MeasurePreserving.id _

theorem halfChordMean_eq (hk : Body K) (hs : Fibers.Symmetric K) :
    halfChordMean K = ∫ x, width K x ∂baseLaw K := by
  have h : (∫ x in base K, volume.real (slice K x)) = 2 * ∫ x in base K, width K x := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (base_compact hk.1).measurableSet
    intro x hx
    simp only [body_interval hk hs hx, interval_volume (width_nonneg hk.1 hs x hx)]
  change (∫ x in base K, volume.real (slice K x)) / (2 * volume.real (base K)) = _
  rw [h, baseLaw, integral_cond_real, div_eq_mul_inv, mul_inv]
  ring

theorem halfChordMean_pos (hk : Body K) (hs : Fibers.Symmetric K) : 0 < halfChordMean K := by
  have hK : 0 < volume.real K := ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le (isOpen_interior.measure_pos volume hk.2.2) (measure_mono interior_subset),
      hk.1.measure_lt_top⟩
  have he := integral_chords hk.1 (base_compact hk.1).measurableSet (standard_preserving n)
    (body_chords hk hs) (continuous_const (y := (1 : ℝ))) (g := width K)
    (fun x hx => by simpa using
      (interval_volume (m := middle K x) (width_nonneg hk.1 hs x hx)))
  have hv : 0 < ∫ x in base K, width K x := by
    simp only [setIntegral_const, smul_eq_mul, mul_one] at he
    linarith
  rw [halfChordMean_eq hk hs, baseLaw, integral_cond_real]
  exact mul_pos (inv_pos.mpr (base_volume_pos hk)) hv

end Projection

end Fibers.Sums
