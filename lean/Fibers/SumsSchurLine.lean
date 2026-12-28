-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.SumsSchurBase

@[expose] public section
/-! # Minkowski sums along the common coordinate
Body operations and the comparison in LineClaim.
-/
noncomputable section
open MeasureTheory ProbabilityTheory LogConcaveEntropy278 Set
open scoped Matrix BigOperators
namespace Fibers.Sums

section Intervals
variable {a b t u : ℝ}

theorem interval_iff : t ∈ interval a b ↔ |t - b| ≤ a := by
  rw [interval, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Use the same fractional position in each chord, also when a width vanishes. -/
theorem interval_position (ht : t ∈ interval a b) :
    ∃ u : ℝ, |u| ≤ 1 ∧ t = b + u * a := by
  rw [interval_iff] at ht
  rcases (abs_nonneg _).trans ht |>.eq_or_lt with ha | ha
  · have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ht.trans ha.ge) (abs_nonneg _)))
    exact ⟨0, by simp, by simpa using he⟩
  refine ⟨(t-b)/a, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact ht
  · rw [div_mul_cancel₀ _ ha.ne']
    ring

theorem position_mem (ha : 0 ≤ a) (hu : |u| ≤ 1) : b + u * a ∈ interval a b := by
  rw [interval_iff, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_left ha hu

end Intervals

section Plus
variable {n : ℕ} {K : Set (Vec (n+1))} {a : ℝ}

theorem enlarge_compact (hk : IsCompact K) (a : ℝ) : IsCompact (Fibers.enlarge K a) := by
  let f : Vec (n+1) × ℝ → Vec (n+1) := fun p => Fin.cons (head p.1 + p.2) (rest p.1)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => exact ((continuous_apply 0).comp continuous_fst).add continuous_snd
    | succ j =>
      simp only [f, Fin.cons_succ]
      exact (continuous_apply j.succ).comp continuous_fst
  have he : Fibers.enlarge K a = f '' (K ×ˢ Icc (-a) a) := by
    ext z
    constructor
    · rintro ⟨v,hv,hr,ha⟩
      refine ⟨(v,head z - head v), ⟨hv, abs_le.mp ha⟩, ?_⟩
      change (Fin.cons (head v + (head z - head v)) (rest v) : Vec (n+1)) = z
      rw [show head v + (head z - head v) = head z by ring, ← hr, cons_head_rest]
    · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      refine ⟨v,hv,rest_cons _ _,?_⟩
      change |head v + t - head v| ≤ a
      rw [add_sub_cancel_left]
      exact abs_le.mpr ht
  rw [he]
  exact (hk.prod isCompact_Icc).image hf

theorem enlarge_symm (hs : Fibers.Symmetric K) (a : ℝ) :
    Fibers.Symmetric (Fibers.enlarge K a) := by
  have h : ∀ z ∈ Fibers.enlarge K a, -z ∈ Fibers.enlarge K a := by
    rintro z ⟨w,hw,hr,ht⟩
    refine ⟨-w, (hs w).mp hw, congrArg Neg.neg hr, ?_⟩
    change |(-head z) - -head w| ≤ a
    rwa [show -head z - -head w = -(head z - head w) by ring, abs_neg]
  exact fun z => ⟨h z, fun hz => neg_neg z ▸ h (-z) hz⟩

theorem enlarge_chords (hk : Body K) (hs : Fibers.Symmetric K) (ha : 0 ≤ a) :
    Chords (Fibers.enlarge K a) (base K) (fun x => width K x + a) (middle K)
      (standard n) (slots n) := by
  intro t x
  rw [pack_standard]
  constructor
  · rintro ⟨v,hv,hr,ht⟩
    rw [rest_cons] at hr
    rw [head_cons] at ht
    subst x
    have hx : rest v ∈ base K := ⟨v,hv,rfl⟩
    have hm : head v ∈ slice K (rest v) := by
      change (Fin.cons (head v) (rest v) : Vec (n+1)) ∈ K
      simpa using hv
    rw [body_interval hk hs hx, interval_iff] at hm
    refine ⟨hx, interval_iff.mpr ?_⟩
    exact (abs_sub_le t (head v) _).trans ((add_le_add ht hm).trans_eq (add_comm _ _))
  · rintro ⟨hx,ht⟩
    obtain ⟨u,hu,rfl⟩ := interval_position ht
    let y := middle K x + u * width K x
    have hy : y ∈ slice K x := by
      rw [body_interval hk hs hx]
      exact position_mem (width_nonneg hk.1 hs x hx) hu
    refine ⟨Fin.cons y x, hy, by simp, ?_⟩
    rw [head_cons, head_cons]
    have he : middle K x + u * (width K x + a) - y = u * a := by unfold y; ring
    rw [he, abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_left ha hu

end Plus

section Join
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i + 1))}

def sumSlots {d : Fin k → ℕ} (s : Slots d ≃ Fin N) : Unit ⊕ Index d ≃ Fin N :=
  ((Equiv.sumComm Unit (Index d)).trans (Equiv.optionEquivSumPUnit (Index d)).symm).trans s

theorem sumSlots_left (s : Slots d ≃ Fin N) : sumSlots s (.inl ()) = s none := rfl
theorem sumSlots_right (s : Slots d ≃ Fin N) (i : Index d) :
    sumSlots s (.inr i) = s (some i) := rfl

def joinMap (s : Slots d ≃ Fin N) (v : (i : Fin k) → Vec (d i + 1)) : Vec N :=
  pack (flatten d) (sumSlots s) (∑ i, head (v i), fun i => rest (v i))

@[simp] theorem join_left (s : Slots d ≃ Fin N) (v : (i : Fin k) → Vec (d i + 1)) :
    joinMap s v (s none) = ∑ i, head (v i) := by
  rw [joinMap, ← sumSlots_left, pack_left]

@[simp] theorem join_right (s : Slots d ≃ Fin N) (v : (i : Fin k) → Vec (d i + 1))
    (i : Fin k) (j : Fin (d i)) : joinMap s v (s (some ⟨i,j⟩)) = rest (v i) j := by
  rw [joinMap, ← sumSlots_right, pack_right]
  rfl

theorem alongLine_image (K : ∀ i, Set (Vec (d i + 1))) (s : Slots d ≃ Fin N) :
    alongLine d K s = joinMap s '' Set.univ.pi K := by
  ext z
  constructor
  · rintro ⟨v,hv,ht,hx⟩
    refine ⟨v, Set.mem_univ_pi.mpr hv, ?_⟩
    ext j
    obtain ⟨_ | ⟨i,j⟩, rfl⟩ := s.surjective j
    · exact (join_left s v).trans ht.symm
    · exact (join_right s v i j).trans (hx i j).symm
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v, Set.mem_univ_pi.mp hv, join_left s v, join_right s v⟩

theorem alongLine_compact (s : Slots d ≃ Fin N) (hk : ∀ i, IsCompact (K i)) :
    IsCompact (alongLine d K s) := by
  rw [alongLine_image]
  refine (isCompact_univ_pi hk).image (continuous_pi fun j => ?_)
  obtain ⟨_ | ⟨i,j⟩, rfl⟩ := s.surjective j
  · simp only [join_left, head]
    fun_prop
  · simp only [join_right, rest]
    fun_prop

theorem alongLine_symm (s : Slots d ≃ Fin N) (hs : ∀ i, Fibers.Symmetric (K i)) :
    Fibers.Symmetric (alongLine d K s) := by
  have h : ∀ z ∈ alongLine d K s, -z ∈ alongLine d K s := by
    rintro z ⟨v,hv,ht,hx⟩
    refine ⟨-v, fun i => (hs i _).mp (hv i), ?_, fun i j => congrArg Neg.neg (hx i j)⟩
    change -z (s none) = ∑ i, -head (v i)
    rw [ht, Finset.sum_neg_distrib]
  exact fun z => ⟨h z, fun hz => neg_neg z ▸ h (-z) hz⟩

/-- The common chord is the Minkowski sum of the individual intervals. -/
theorem alongLine_chords (s : Slots d ≃ Fin N) (hk : ∀ i, Body (K i))
    (hs : ∀ i, Fibers.Symmetric (K i)) :
    Chords (alongLine d K s) (Set.univ.pi fun i => base (K i))
      (total fun i => width (K i)) (total fun i => middle (K i)) (flatten d) (sumSlots s) := by
  intro t x
  have ht : pack (flatten d) (sumSlots s) (t,x) (s none) = t := by
    rw [← sumSlots_left, pack_left]
  have hx (i : Fin k) (j : Fin (d i)) :
      pack (flatten d) (sumSlots s) (t,x) (s (some ⟨i,j⟩)) = x i j := by
    rw [← sumSlots_right, pack_right]
    rfl
  constructor
  · rintro ⟨v,hv,h1,h2⟩
    have hr (i) : x i = rest (v i) := funext fun j => (hx i j).symm.trans (h2 i j)
    have hb (i) : x i ∈ base (K i) := ⟨v i,hv i,(hr i).symm⟩
    refine ⟨Set.mem_univ_pi.mpr hb, interval_iff.mpr ?_⟩
    rw [ht] at h1
    rw [h1, total, total, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← interval_iff, ← body_interval (hk i) (hs i) (hb i)]
    change (Fin.cons (head (v i)) (x i) : Vec (d i+1)) ∈ K i
    rw [hr, cons_head_rest]
    exact hv i
  · rintro ⟨hb,hit⟩
    obtain ⟨u,hu,he⟩ := interval_position hit
    let y := fun i => middle (K i) (x i) + u * width (K i) (x i)
    refine ⟨fun i => Fin.cons (y i) (x i), ?_, ?_, ?_⟩
    · intro i
      have hxi := Set.mem_univ_pi.mp hb i
      change y i ∈ slice (K i) (x i)
      rw [body_interval (hk i) (hs i) hxi]
      exact position_mem (width_nonneg (hk i).1 (hs i) _ hxi) hu
    · rw [ht, he]
      simp only [head_cons, total, y, Finset.sum_add_distrib, Finset.mul_sum]
    · simpa only [rest_cons] using hx

end Join

section Rescale
variable {n : ℕ} {K : Set (Vec (n+1))} {p : ℝ}

def rescale {X : Type} (p : ℝ) (f : X → ℝ) : X → ℝ := fun x => f x / p

theorem rescale_memLp {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : MemLp f 3 ν) (p : ℝ) : MemLp (rescale p f) 3 ν := by
  unfold rescale
  simpa only [div_eq_mul_inv] using hf.mul_const p⁻¹

theorem smul_rescale {X : Type} (hp : 0 < p) (f : X → ℝ) : p • rescale p f = f := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, rescale]
  field_simp

theorem mean_rescale (hk : Body K) (hs : Fibers.Symmetric K) (p : ℝ) :
    ∫ x, rescale p (width K) x ∂baseLaw K = halfChordMean K / p := by
  unfold rescale
  rw [halfChordMean_eq hk hs, integral_div]

theorem plus_gap (hk : Body K) (hs : Fibers.Symmetric K)
    (hp : 0 < p) (hle : halfChordMean K ≤ p) :
    G (uniform (Fibers.enlarge K (p - halfChordMean K))) =
      chordGap (baseLaw K) (enlarge (baseLaw K) (rescale p (width K))) (rescale p (middle K))
        (standard n) (volume.real (base K)) := by
  have hprob := base_probability hk
  have hw := rescale_memLp (chord_memLp hk hs).1 p
  have hm := rescale_memLp (chord_memLp hk hs).2 p
  have he : p • enlarge (baseLaw K) (rescale p (width K)) =
      fun x => width K x + (p - halfChordMean K) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, enlarge, mean_rescale hk hs]
    unfold rescale
    field_simp
    ring
  have hc : Chords (Fibers.enlarge K (p - halfChordMean K)) (base K)
      (p • enlarge (baseLaw K) (rescale p (width K))) (p • rescale p (middle K))
      (standard n) (slots n) := by
    rw [he, smul_rescale hp]
    exact enlarge_chords hk hs (sub_nonneg.mpr hle)
  have hw1 := integral_enlarge (hw.integrable (by norm_num))
  have hw3 := memLp_enlarge hw
  refine G_uniform_scaled (enlarge_compact hk.1 _) (enlarge_symm hs _)
    (base_compact hk.1).measurableSet (standard_preserving n) hc ?_ (base_volume_pos hk)
    hp hw3 hm (base_position hk) hw1
  intro x hx
  have h' := congrFun he x
  simp only [Pi.smul_apply, smul_eq_mul] at h'
  exact nonneg_of_mul_nonneg_right (h'.symm ▸
    add_nonneg (width_nonneg hk.1 hs x hx) (sub_nonneg.mpr hle)) hp

/-- Section 7 for a single symmetric convex body, retaining the original
axial units. The normalized width and center are both divided by p. -/
theorem body_formulas (hk : Body K) (hs : Fibers.Symmetric K) :
    let p := halfChordMean K
    let w := rescale p (width K)
    let m := rescale p (middle K)
    let C := gram (baseLaw K) w (standard n)
    let F := factor (baseLaw K) w m
    (Affine.cov (uniform K)).det = p ^ 2 * (F / 3 * C.det) ∧
      Real.exp (-G (uniform K)) = 12 ^ n * C.det / (volume.real (base K)) ^ 2 * F := by
  let p := halfChordMean K
  let w := rescale p (width K)
  let m := rescale p (middle K)
  have hp : 0 < p := halfChordMean_pos hk hs
  have hb := (base_compact hk.1).measurableSet
  have hprob := base_probability hk
  have hw : MemLp w 3 (baseLaw K) := rescale_memLp (chord_memLp hk hs).1 p
  have hm : MemLp m 3 (baseLaw K) := rescale_memLp (chord_memLp hk hs).2 p
  have hx := base_position hk
  have hn : ∀ x ∈ base K, 0 ≤ w x :=
    fun x hx => div_nonneg (width_nonneg hk.1 hs _ hx) hp.le
  have hn' : ∀ᵐ x ∂baseLaw K, 0 ≤ w x := (base_ae hk.1).mono hn
  have h1 : ∫ x, w x ∂baseLaw K = 1 :=
    (mean_rescale hk hs p).trans (div_self hp.ne')
  have hc : Chords K (base K) (p • w) (p • m) (standard n) (slots n) := by
    unfold w m
    rw [smul_rescale hp, smul_rescale hp]
    exact body_chords hk hs
  constructor
  · have hv : volume.real K = 2 * (p * volume.real (base K)) := by
      have eq := halfChordMean_eq hk hs
      rw [baseLaw, integral_cond_real, ← div_eq_inv_mul,
        eq_div_iff (base_volume_pos hk).ne'] at eq
      have ht := integral_chords hk.1 hb (standard_preserving n) (body_chords hk hs)
        (continuous_const (y := (1 : ℝ))) (g := width K)
        (fun x hx => by simpa using
          (interval_volume (m := middle K x) (width_nonneg hk.1 hs x hx)))
      simpa only [setIntegral_const, smul_eq_mul, mul_one, ← eq] using ht
    exact (scaled_det hk.1 hs hb (standard_preserving n) hc hn hv hp hw hm).trans
      (congrArg (p ^ 2 * ·) (det_chordCov hw hm hn' (memLp_linear hx) (standard n)))
  · have hac : baseLaw K ≪ volume := cond_absolutelyContinuous
    have hd := (gram_posDef hac hw hx hn' h1 (standard n)).det_pos
    rw [G_uniform_scaled hk.1 hs hb (standard_preserving n) hc hn (base_volume_pos hk)
      hp hw hm hx h1]
    simpa only [Fintype.card_fin] using!
      exp_neg_chordGap hw hm hx hn' h1 (standard n) (base_volume_pos hk) hd

end Rescale

section SumGap
variable {k N : ℕ} {d : Fin k → ℕ} {K : ∀ i, Set (Vec (d i + 1))} {p : ℝ}

theorem mean_total (hk : ∀ i, Body (K i)) (hs : ∀ i, Fibers.Symmetric (K i))
    (hp : 0 < p) (hpsum : ∑ i, halfChordMean (K i) = p) :
    ∑ i, (∫ x, rescale p (width (K i)) x ∂baseLaw (K i)) = 1 := by
  simp_rw [fun i => mean_rescale (hk i) (hs i)]
  rw [← Finset.sum_div, hpsum, div_self hp.ne']

theorem smul_total_rescale (hp : 0 < p) (f : (i : Fin k) → Vec (d i) → ℝ) :
    p • total (fun i => rescale p (f i)) = total f := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, total, rescale, ← Finset.sum_div]
  field_simp

theorem alongLine_gap (s : Slots d ≃ Fin N) (hk : ∀ i, Body (K i))
    (hs : ∀ i, Fibers.Symmetric (K i)) (hp : 0 < p) (hpsum : ∑ i, halfChordMean (K i) = p) :
    G (uniform (alongLine d K s)) =
      chordGap (Measure.pi fun i => baseLaw (K i)) (total fun i => rescale p (width (K i)))
        (total fun i => rescale p (middle (K i))) (flatten d) (∏ i, volume.real (base (K i))) := by
  have hprob : ∀ i, IsProbabilityMeasure (baseLaw (K i)) := fun i => base_probability (hk i)
  let B := Set.univ.pi fun i => base (K i)
  have hb : MeasurableSet B :=
    MeasurableSet.univ_pi fun i => (base_compact (hk i).1).measurableSet
  have hv : volume.real B = ∏ i, volume.real (base (K i)) := by
    simp only [B, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  have hlaw : ProbabilityTheory.cond volume B = Measure.pi fun i => baseLaw (K i) :=
    cond_pi (ν := fun i => (volume : Measure (Vec (d i)))) (B := fun i => base (K i))
      (fun i => (ENNReal.toReal_pos_iff.mp (base_volume_pos (hk i))).1.ne')
      (fun i => (base_compact (hk i).1).measure_lt_top.ne)
  have hc : Chords (alongLine d K s) B (p • total (fun i => rescale p (width (K i))))
      (p • total (fun i => rescale p (middle (K i)))) (flatten d) (sumSlots s) := by
    rw [smul_total_rescale hp, smul_total_rescale hp]
    exact alongLine_chords s hk hs
  rw [← hlaw, ← hv]
  refine G_uniform_scaled (alongLine_compact s (fun i => (hk i).1)) (alongLine_symm s hs)
    hb (flatten_preserving d) hc ?_ ?_ hp ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (width_nonneg (hk i).1 (hs i) _ (Set.mem_univ_pi.mp hx i)) hp.le
  · rw [hv]
    exact Finset.prod_pos fun i _ => base_volume_pos (hk i)
  · rw [hlaw]
    exact memLp_total fun i => rescale_memLp (chord_memLp (hk i) (hs i)).1 p
  · rw [hlaw]
    exact memLp_total fun i => rescale_memLp (chord_memLp (hk i) (hs i)).2 p
  · rw [hlaw]
    exact memLp_position_pi fun i => base_position (hk i)
  · rw [hlaw]
    exact (integral_total fun i =>
      (rescale_memLp (chord_memLp (hk i) (hs i)).1 p).integrable (by norm_num)).trans
        (mean_total hk hs hp hpsum)

/-- The factor of the enlarged summand after normalization by the common p. -/
def localFactor {n : ℕ} (K : Set (Vec (n+1))) (p : ℝ) : ℝ :=
  factor (baseLaw K) (enlarge (baseLaw K) (rescale p (width K))) (rescale p (middle K))

/-- Both numerical inputs to `Fibers.sum_gap` for the actual body densities. -/
theorem line_factors (k N : ℕ) (hk0 : 0 < k) (d : Fin k → ℕ)
    (K : ∀ i, Set (Vec (d i + 1))) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i)) :
    let p := ∑ i, halfChordMean (K i)
    let plus := fun i => Fibers.enlarge (K i) (p - halfChordMean (K i))
    let Z := alongLine d K s
    let F := fun i => localFactor (K i) p
    (∀ i, 1 ≤ F i) ∧
      Real.exp (-G (uniform Z)) * (∏ i, F i) =
        (∏ i, Real.exp (-G (uniform (plus i)))) * (1 + ∑ i, (F i - 1)) := by
  let p := ∑ i, halfChordMean (K i)
  have hk := fun i => (hK i).1
  have hs := fun i => (hK i).2
  have hpos := fun i => halfChordMean_pos (hk i) (hs i)
  have hp : 0 < p :=
    Finset.sum_pos (fun i _ => hpos i) ⟨⟨0,hk0⟩, Finset.mem_univ _⟩
  have hle (i) : halfChordMean (K i) ≤ p :=
    Finset.single_le_sum (f := fun j => halfChordMean (K j))
      (fun j _ => (hpos j).le) (Finset.mem_univ i)
  have hprob : ∀ i, IsProbabilityMeasure (baseLaw (K i)) := fun i => base_probability (hk i)
  have hinv : ∀ i, (baseLaw (K i)).IsNegInvariant :=
    fun i => base_invariant (hk i).1 (hs i)
  have hn : ∀ i, ∀ᵐ x ∂baseLaw (K i), 0 ≤ rescale p (width (K i)) x :=
    fun i => (base_ae (hk i).1).mono fun x hx =>
      div_nonneg (width_nonneg (hk i).1 (hs i) x hx) hp.le
  refine ⟨fun i => one_le_factor_enlarge
    (fun j => rescale_memLp (chord_memLp (hk j) (hs j)).1 p)
    hn (mean_total hk hs hp rfl) i (rescale p (middle (K i))), ?_⟩
  change Real.exp (-G (uniform (alongLine d K s))) * (∏ i, localFactor (K i) p) =
    (∏ i, Real.exp (-G (uniform (Fibers.enlarge (K i) (p - halfChordMean (K i)))))) *
      (1 + ∑ i, (localFactor (K i) p - 1))
  rw [alongLine_gap s hk hs hp rfl]
  simp_rw [fun i => plus_gap (hk i) (hs i) hp (hle i)]
  refine chordGap_identity (fun _ => cond_absolutelyContinuous)
    (fun i => rescale_memLp (chord_memLp (hk i) (hs i)).1 p)
    (fun i => rescale_memLp (chord_memLp (hk i) (hs i)).2 p)
    (fun i => base_position (hk i)) hn ?_ (mean_total hk hs hp rfl)
    (fun i => base_volume_pos (hk i))
  · exact fun i => Filter.Eventually.of_forall fun x => by simp [rescale, middle_odd, neg_div]

/-- The comparison part of `Fibers.LineClaim` with exactly its geometric hypotheses.
No normalization, chord data, nonsingularity or numerical identities are assumed. -/
theorem line_comparison (k N : ℕ) (hk0 : 0 < k) (d : Fin k → ℕ)
    (K : ∀ i, Set (Vec (d i + 1))) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i)) :
    let p := ∑ i, halfChordMean (K i)
    let plus := fun i => Fibers.enlarge (K i) (p - halfChordMean (K i))
    let Z := alongLine d K s
    (∑ i, G (uniform (plus i))) ≤ G (uniform Z) := by
  have h := line_factors k N hk0 d K s hK
  exact Fibers.sum_gap _ _ _ h.1 h.2

/-- The exact logarithmic gap of Section 7. -/
theorem line_gap_formula (k N : ℕ) (hk0 : 0 < k) (d : Fin k → ℕ)
    (K : ∀ i, Set (Vec (d i + 1))) (s : Slots d ≃ Fin N)
    (hK : ∀ i, Body (K i) ∧ Fibers.Symmetric (K i)) :
    let p := ∑ i, halfChordMean (K i)
    let plus := fun i => Fibers.enlarge (K i) (p - halfChordMean (K i))
    let Z := alongLine d K s
    let F := fun i => localFactor (K i) p
    G (uniform Z) - ∑ i, G (uniform (plus i)) =
      Real.log ((∏ i, F i) / (1 + ∑ i, (F i - 1))) := by
  obtain ⟨hF, he⟩ := line_factors k N hk0 d K s hK
  let p := ∑ i, halfChordMean (K i)
  have hpos : 0 < 1 + ∑ i, (localFactor (K i) p - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hF i))
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at he
  dsimp only
  refine (Real.log_exp _).symm.trans (congrArg Real.log ?_)
  rw [← neg_sub_neg, Real.exp_sub, div_eq_div_iff (Real.exp_pos _).ne' hpos.ne']
  exact he.symm.trans (mul_comm _ _)

end SumGap

end Fibers.Sums
