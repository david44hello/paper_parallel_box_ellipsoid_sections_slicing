-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise
namespace CubeLocal

private lemma mem_cube_iff {n : ℕ} {x : Space n} :
    x ∈ cube n ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [cube, mem_Icc, Pi.le_def, forall_and]

private lemma isCompact_cube (n : ℕ) : IsCompact (cube n) := by
  have h : cube n = Set.univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
    ext x
    rw [mem_cube_iff]
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma frame_continuous {n : ℕ} (A : Frame n) : Continuous A := by
  simpa using LinearMap.continuous_of_finiteDimensional A.toLinearMap

private lemma image_frame_eq_preimage {n : ℕ} (A : Frame n) (s : Set (Space n)) :
    A '' s = A.symm ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨A.symm x, hx, A.apply_symm_apply x⟩

private lemma dilate_image_cube_subset {n : ℕ} (A : Frame n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    dilate r (A '' cube n) ⊆ A '' cube n := by
  rintro x ⟨q, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨r • u, ?_, by rw [map_smul]⟩
  rw [mem_cube_iff] at hu ⊢
  intro i
  have ⟨hlo, hhi⟩ := hu i
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

private lemma vol_dilate {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (K : Set (Space n)) :
    vol (dilate r K) = r ^ n * vol K := by
  have h_eq : dilate r K = r • K := by
    ext x
    simp [dilate, Set.mem_smul_set]
  have h_smul := Measure.addHaar_smul (volume : Measure (Space n)) r K
  rw [vol, Measure.real, h_eq, h_smul]
  simp only [vol, Measure.real, Module.finrank_fin_fun,
    abs_of_nonneg (pow_nonneg hr n), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr n)]

private lemma vol_image_cube_pos {n : ℕ} (A : Frame n) :
    0 < vol (A '' cube n) := by
  have hQ_compact : IsCompact (A '' cube n) :=
    (isCompact_cube n).image (frame_continuous A)
  have hU_open : IsOpen (A.symm ⁻¹' Metric.ball (0 : Space n) 1) :=
    Metric.isOpen_ball.preimage (frame_continuous A.symm)
  have hU_ne : (A.symm ⁻¹' Metric.ball (0 : Space n) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_ball_self zero_lt_one]⟩
  have hU_sub : A.symm ⁻¹' Metric.ball (0 : Space n) 1 ⊆ A '' cube n := by
    rw [image_frame_eq_preimage]
    intro x hx
    rw [mem_preimage] at hx ⊢
    rw [mem_cube_iff]
    intro i
    have hi : |A.symm x i| < 1 := by
      have h1 : ‖A.symm x i‖ ≤ ‖A.symm x‖ := norm_le_pi_norm (A.symm x) i
      have h2 : ‖A.symm x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt h1 h2
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  have hpos : 0 < volume (A '' cube n) :=
    lt_of_lt_of_le (IsOpen.measure_pos volume hU_open hU_ne) (measure_mono hU_sub)
  exact ENNReal.toReal_pos hpos.ne' hQ_compact.measure_lt_top.ne

private lemma integrable_of_evenLaw {n : ℕ} {f : Density n} (hf : EvenLaw f) :
    Integrable f := by
  by_contra h
  have h0 : (∫ x, f x) = 0 := integral_undef h
  linarith [hf.mass]

private lemma convex_superlevel_of_logConcave {n : ℕ} {f : Density n}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_lc : logConcave f) {M : ℝ} (hM : 0 < M) :
    Convex ℝ {x : Space n | M ≤ f x} := by
  intro x hx y hy a b ha hb hab
  change M ≤ f (a • x + b • y)
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa [ha1, hb0] using hx
  · by_cases hb1 : b = 1
    · have ha0 : a = 0 := by linarith
      simpa [ha0, hb1] using hy
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hb_lt1 : b < 1 := lt_of_le_of_ne (by linarith) hb1
      have hlc := hf_lc x y b hb_pos hb_lt1
      have h1 : M ^ (1 - b) ≤ f x ^ (1 - b) :=
        Real.rpow_le_rpow hM.le hx (by linarith)
      have h2 : M ^ b ≤ f y ^ b :=
        Real.rpow_le_rpow hM.le hy hb
      have h3 : M ^ (1 - b) * M ^ b ≤ f x ^ (1 - b) * f y ^ b :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hM.le b) (Real.rpow_nonneg (hf_nonneg x) (1 - b))
      have h4 : M ^ (1 - b) * M ^ b = M := by
        rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      linarith

private lemma convex_contains_cube_of_corners :
    ∀ (n : ℕ) (r : ℝ) (C : Set (Space n)), Convex ℝ C →
    ∀ (y : (Fin n → Bool) → Space n),
      (∀ v, y v ∈ C) →
      (∀ v i, (v i = true → r ≤ y v i) ∧ (v i = false → y v i ≤ -r)) →
      ∀ z : Space n, (∀ i, -r ≤ z i ∧ z i ≤ r) → z ∈ C := by
  intro n
  induction n with
  | zero =>
    intro r C _ y hy _ z _
    have hzeq : z = y Fin.elim0 := by
      ext i
      exact Fin.elim0 i
    rw [hzeq]
    exact hy Fin.elim0
  | succ k ih =>
    intro r C hC y hy hyb z hz
    let C' : Set (Space k) := {u | Fin.cons (z 0) u ∈ C}
    have hC' : Convex ℝ C' := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change Fin.cons (z 0) (a • u₁ + b • u₂) ∈ C
      have hcons : Fin.cons (z 0) (a • u₁ + b • u₂) =
          a • Fin.cons (z 0) u₁ + b • Fin.cons (z 0) u₂ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc z 0 = (a + b) * z 0 := by rw [hab, one_mul]
            _ = a * z 0 + b * z 0 := by ring
        · intro j
          simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcons]
      exact hC hu₁ hu₂ ha hb hab
    let t : (Fin k → Bool) → ℝ := fun v =>
      if y (Fin.cons true v) 0 = y (Fin.cons false v) 0 then 0
      else (z 0 - y (Fin.cons false v) 0) /
        (y (Fin.cons true v) 0 - y (Fin.cons false v) 0)
    let w : (Fin k → Bool) → Space (k + 1) := fun v =>
      (1 - t v) • y (Fin.cons false v) + t v • y (Fin.cons true v)
    have ht_bounds : ∀ v, 0 ≤ t v ∧ t v ≤ 1 ∧ w v 0 = z 0 := by
      intro v
      have hneg0 : y (Fin.cons false v) 0 ≤ -r := (hyb (Fin.cons false v) 0).2 (by simp)
      have hpos0 : r ≤ y (Fin.cons true v) 0 := (hyb (Fin.cons true v) 0).1 (by simp)
      have hz0_lo : -r ≤ z 0 := (hz 0).1
      have hz0_hi : z 0 ≤ r := (hz 0).2
      dsimp only [w, t]
      split_ifs with heq
      · refine ⟨le_rfl, zero_le_one, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hden : 0 < y (Fin.cons true v) 0 - y (Fin.cons false v) 0 := by
          have hle : y (Fin.cons false v) 0 ≤ y (Fin.cons true v) 0 := by linarith
          exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
        refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hne : y (Fin.cons true v) 0 - y (Fin.cons false v) 0 ≠ 0 := hden.ne'
        field_simp [hne]
        ring
    have hw_mem : ∀ v, Fin.tail (w v) ∈ C' := by
      intro v
      have ⟨ht0, ht1, hw0⟩ := ht_bounds v
      change Fin.cons (z 0) (Fin.tail (w v)) ∈ C
      rw [← hw0, Fin.cons_self_tail]
      exact hC (hy (Fin.cons false v)) (hy (Fin.cons true v)) (by linarith) ht0 (by ring)
    have hwb : ∀ v j,
        (v j = true → r ≤ Fin.tail (w v) j) ∧ (v j = false → Fin.tail (w v) j ≤ -r) := by
      intro v j
      have ⟨ht0, ht1, _⟩ := ht_bounds v
      constructor
      · intro hvj
        have h1 : r ≤ y (Fin.cons false v) j.succ :=
          (hyb (Fin.cons false v) j.succ).1 (by simpa using hvj)
        have h2 : r ≤ y (Fin.cons true v) j.succ :=
          (hyb (Fin.cons true v) j.succ).1 (by simpa using hvj)
        simp only [Fin.tail, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · intro hvj
        have h1 : y (Fin.cons false v) j.succ ≤ -r :=
          (hyb (Fin.cons false v) j.succ).2 (by simpa using hvj)
        have h2 : y (Fin.cons true v) j.succ ≤ -r :=
          (hyb (Fin.cons true v) j.succ).2 (by simpa using hvj)
        simp only [Fin.tail, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
    have htail : Fin.tail z ∈ C' :=
      ih r C' hC' (fun v => Fin.tail (w v)) hw_mem hwb (Fin.tail z) (fun j => hz j.succ)
    change Fin.cons (z 0) (Fin.tail z) ∈ C at htail
    rwa [Fin.cons_self_tail] at htail

private lemma one_sub_mul_le_pow_self (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    1 - (n : ℝ) * η ≤ (1 - η) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 - η := by linarith
    have h2 : (1 - (k : ℝ) * η) * (1 - η) ≤ (1 - η) ^ k * (1 - η) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((k : ℝ) + 1) * η ≤ (1 - (k : ℝ) * η) * (1 - η) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg η]
    exact h3.trans h2

private lemma abs_sub_le_add_sub_two_mul {a b c : ℝ} (hca : c ≤ a) (hcb : c ≤ b) :
    |a - b| ≤ a + b - 2 * c := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

private lemma tv_nonneg {n : ℕ} (f g : Density n) : 0 ≤ tv f g := by
  unfold tv
  apply div_nonneg _ (by norm_num)
  exact integral_nonneg fun _ => abs_nonneg _

private def cornerCenter {n : ℕ} (η : ℝ) (v : Fin n → Bool) : Space n :=
  fun i => if v i then 1 - η / 2 else -1 + η / 2

private lemma mem_ball_cornerCenter_bounds {n : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (v : Fin n → Bool) {y : Space n}
    (hy : y ∈ Metric.ball (cornerCenter η v) (η / 2)) :
    y ∈ cube n ∧ ∀ i : Fin n, (v i = true → 1 - η ≤ y i) ∧ (v i = false → y i ≤ -(1 - η)) := by
  have hcoord : ∀ i : Fin n, |y i - cornerCenter η v i| < η / 2 := by
    intro i
    have h1 : ‖(y - cornerCenter η v) i‖ ≤ ‖y - cornerCenter η v‖ :=
      norm_le_pi_norm (y - cornerCenter η v) i
    have h2 : ‖y - cornerCenter η v‖ < η / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h3 : ‖(y - cornerCenter η v) i‖ = |y i - cornerCenter η v i| := by
      simp [Pi.sub_apply, Real.norm_eq_abs]
    linarith
  refine ⟨?_, ?_⟩
  · rw [mem_cube_iff]
    intro i
    have hi := abs_lt.mp (hcoord i)
    cases hvi : v i <;> simp [cornerCenter, hvi] at hi <;> constructor <;> linarith
  · intro i
    have hi := abs_lt.mp (hcoord i)
    constructor
    · intro hvi
      simp [cornerCenter, hvi] at hi
      linarith
    · intro hvi
      simp [cornerCenter, hvi] at hi
      linarith

private lemma ball_cornerCenter_subset_image_cube {n : ℕ} (A : Frame n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (v : Fin n → Bool) :
    A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2) ⊆ A '' cube n := by
  rw [image_frame_eq_preimage]
  exact preimage_mono fun _ hy => (mem_ball_cornerCenter_bounds hη0 hη1 v hy).1

private def bumpFn {n : ℕ} (A : Frame n) (η : ℝ) (v : Fin n → Bool) (x : Space n) : ℝ :=
  max 0 (η / 2 - dist (A.symm x) (cornerCenter η v))

private lemma bumpFn_nonneg {n : ℕ} (A : Frame n) (η : ℝ) (v : Fin n → Bool) (x : Space n) :
    0 ≤ bumpFn A η v x :=
  le_max_left _ _

private lemma bumpFn_le {n : ℕ} (A : Frame n) (η : ℝ) (hη : 0 ≤ η) (v : Fin n → Bool)
    (x : Space n) :
    bumpFn A η v x ≤ η / 2 := by
  unfold bumpFn
  exact max_le (by linarith) (by linarith [dist_nonneg (x := A.symm x) (y := cornerCenter η v)])

private lemma bumpFn_continuous {n : ℕ} (A : Frame n) (η : ℝ) (v : Fin n → Bool) :
    Continuous (bumpFn A η v) :=
  continuous_const.max (continuous_const.sub ((frame_continuous A.symm).dist continuous_const))

private lemma bumpFn_dist_le {n : ℕ} (A : Frame n) (η : ℝ) (hη : 0 ≤ η) (v : Fin n → Bool)
    (x y : Space n) :
    dist (bumpFn A η v x) (bumpFn A η v y) ≤ η / 2 := by
  rw [Real.dist_eq, abs_le]
  have hx0 := bumpFn_nonneg A η v x
  have hx1 := bumpFn_le A η hη v x
  have hy0 := bumpFn_nonneg A η v y
  have hy1 := bumpFn_le A η hη v y
  constructor <;> linarith

private def bumpBCF {n : ℕ} (A : Frame n) (η : ℝ) (hη : 0 ≤ η) (v : Fin n → Bool) :
    BoundedContinuousFunction (Space n) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨bumpFn A η v, bumpFn_continuous A η v⟩ (η / 2)
    (bumpFn_dist_le A η hη v)

private lemma bumpFn_eq_zero_of_notMem_ball {n : ℕ} (A : Frame n) {η : ℝ}
    (v : Fin n → Bool) {x : Space n}
    (hx : x ∉ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2)) :
    bumpFn A η v x = 0 := by
  have hge : η / 2 ≤ dist (A.symm x) (cornerCenter η v) := by
    simpa [Metric.mem_ball] using hx
  simp [bumpFn, max_eq_left (sub_nonpos.mpr hge)]

private lemma bumpFn_integrable {n : ℕ} (A : Frame n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (v : Fin n → Bool) :
    Integrable (bumpFn A η v) := by
  have hQ_compact : IsCompact (A '' cube n) := (isCompact_cube n).image (frame_continuous A)
  have hQ_meas : MeasurableSet (A '' cube n) := hQ_compact.isClosed.measurableSet
  have heq : (A '' cube n).indicator (bumpFn A η v) = bumpFn A η v := by
    ext x
    by_cases hx : x ∈ A '' cube n
    · simp [hx]
    · have hx' : x ∉ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2) := fun h =>
        hx (ball_cornerCenter_subset_image_cube A hη0 hη1 v h)
      simp [hx, bumpFn_eq_zero_of_notMem_ball A v hx']
  rw [← heq]
  exact (integrable_indicator_iff hQ_meas).mpr
    ((bumpFn_continuous A η v).continuousOn.integrableOn_compact hQ_compact)

private lemma bumpFn_mul_unif {n : ℕ} (A : Frame n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (v : Fin n → Bool) (x : Space n) :
    bumpFn A η v x * unif (A '' cube n) x = (vol (A '' cube n))⁻¹ * bumpFn A η v x := by
  by_cases hx : x ∈ A '' cube n
  · simp [unif, hx, mul_comm]
  · have hx' : x ∉ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2) := fun h =>
      hx (ball_cornerCenter_subset_image_cube A hη0 hη1 v h)
    simp [bumpFn_eq_zero_of_notMem_ball A v hx']

private lemma bumpFn_integral_pos {n : ℕ} (A : Frame n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (v : Fin n → Bool) :
    0 < ∫ x, bumpFn A η v x := by
  let c := cornerCenter η v
  let U_open : Set (Space n) := A.symm ⁻¹' Metric.ball c (η / 4)
  let U_closed : Set (Space n) := A '' Metric.closedBall c (η / 4)
  have hU_open : IsOpen U_open := Metric.isOpen_ball.preimage (frame_continuous A.symm)
  have hU_ne : U_open.Nonempty := by
    refine ⟨A c, ?_⟩
    simp [U_open, Metric.mem_ball]
    linarith
  have hU_closed_compact : IsCompact U_closed :=
    (isCompact_closedBall c (η / 4)).image (frame_continuous A)
  have hU_closed_meas : MeasurableSet U_closed :=
    hU_closed_compact.isClosed.measurableSet
  have hU_sub : U_open ⊆ U_closed := by
    rw [show U_closed = A.symm ⁻¹' Metric.closedBall c (η / 4) from image_frame_eq_preimage A _]
    exact preimage_mono Metric.ball_subset_closedBall
  have hvol_pos : 0 < vol U_closed := by
    have hpos : 0 < volume U_closed :=
      lt_of_lt_of_le (IsOpen.measure_pos volume hU_open hU_ne) (measure_mono hU_sub)
    exact ENNReal.toReal_pos hpos.ne' hU_closed_compact.measure_lt_top.ne
  have hg_int : Integrable (U_closed.indicator fun _ => η / 4) :=
    (integrable_indicator_iff hU_closed_meas).mpr
      (continuousOn_const.integrableOn_compact hU_closed_compact)
  have hle : ∀ x, U_closed.indicator (fun _ => η / 4) x ≤ bumpFn A η v x := by
    intro x
    by_cases hx : x ∈ U_closed
    · rw [indicator_of_mem hx]
      rw [show U_closed = A.symm ⁻¹' Metric.closedBall c (η / 4) from
        image_frame_eq_preimage A _] at hx
      have hdist : dist (A.symm x) c ≤ η / 4 := Metric.mem_closedBall.mp hx
      exact le_trans (by linarith) (le_max_right 0 _)
    · simp [hx, bumpFn_nonneg]
  have hint_g : (∫ x, U_closed.indicator (fun _ => η / 4) x) = vol U_closed * (η / 4) := by
    rw [integral_indicator hU_closed_meas, setIntegral_const, smul_eq_mul]
    rfl
  have hpos_g : 0 < ∫ x, U_closed.indicator (fun _ => η / 4) x := by
    rw [hint_g]
    exact mul_pos hvol_pos (by linarith)
  exact lt_of_lt_of_le hpos_g (integral_mono hg_int (bumpFn_integrable A hη0 hη1 v) hle)

private lemma exists_point_ge_of_close {n : ℕ} (A : Frame n) {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (v : Fin n → Bool) {g : Density n} (hg : EvenLaw g)
    (hclose : |(∫ x, bumpFn A η v x * g x) - ∫ x, bumpFn A η v x * unif (A '' cube n) x| <
      δ * (vol (A '' cube n))⁻¹ * ∫ x, bumpFn A η v x) :
    ∃ x ∈ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2),
      (1 - δ) * (vol (A '' cube n))⁻¹ ≤ g x := by
  let Q := A '' cube n
  let M := (1 - δ) * (vol Q)⁻¹
  have hint_u : (∫ x, bumpFn A η v x * unif Q x) = (vol Q)⁻¹ * ∫ x, bumpFn A η v x := by
    have hfun : (fun x => bumpFn A η v x * unif Q x) = fun x => (vol Q)⁻¹ * bumpFn A η v x :=
      funext (bumpFn_mul_unif A hη0 hη1 v)
    rw [hfun, integral_const_mul]
  rw [hint_u] at hclose
  have hgt : M * ∫ x, bumpFn A η v x < ∫ x, bumpFn A η v x * g x := by
    have h2 := (abs_sub_lt_iff.mp hclose).2
    dsimp only [M]
    linarith
  by_contra hall
  push_neg at hall
  have hg_int : Integrable g := integrable_of_evenLaw hg
  have hφg_int : Integrable (fun x => bumpFn A η v x * g x) :=
    (hg_int.const_mul (η / 2)).mono'
      ((bumpFn_continuous A η v).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bumpFn_nonneg A η v x) (hg.nonneg x))]
        exact mul_le_mul_of_nonneg_right (bumpFn_le A η hη0.le v x) (hg.nonneg x))
  have hle : ∀ x, bumpFn A η v x * g x ≤ M * bumpFn A η v x := by
    intro x
    by_cases hx : x ∈ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2)
    · have hgx : g x ≤ M := (hall x hx).le
      calc bumpFn A η v x * g x ≤ bumpFn A η v x * M :=
            mul_le_mul_of_nonneg_left hgx (bumpFn_nonneg A η v x)
        _ = M * bumpFn A η v x := mul_comm _ _
    · simp [bumpFn_eq_zero_of_notMem_ball A v hx]
  have hmono : (∫ x, bumpFn A η v x * g x) ≤ ∫ x, M * bumpFn A η v x :=
    integral_mono hφg_int ((bumpFn_integrable A hη0 hη1 v).const_mul M) hle
  rw [integral_const_mul] at hmono
  linarith

private lemma tv_le_of_lower_bound_on_dilate {n : ℕ} (A : Frame n) {η δ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ0 : 0 ≤ δ)
    {g : Density n} (hg : EvenLaw g)
    (hlow : ∀ x ∈ dilate (1 - η) (A '' cube n), (1 - δ) * (vol (A '' cube n))⁻¹ ≤ g x) :
    tv g (unif (A '' cube n)) ≤ 1 - (1 - η) ^ n * (1 - δ) := by
  let Q := A '' cube n
  let K := dilate (1 - η) Q
  let u := unif Q
  let M := (1 - δ) * (vol Q)⁻¹
  let h := K.indicator (fun _ => M)
  have hQ_compact : IsCompact Q := (isCompact_cube n).image (frame_continuous A)
  have hQ_meas : MeasurableSet Q := hQ_compact.isClosed.measurableSet
  have hK_compact : IsCompact K := hQ_compact.image (continuous_const_smul (1 - η))
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hvolQ_pos : 0 < vol Q := vol_image_cube_pos A
  have hK_sub : K ⊆ Q := dilate_image_cube_subset A (by linarith) (by linarith)
  have hg_int : Integrable g := integrable_of_evenLaw hg
  have hu_int : Integrable u :=
    (integrable_indicator_iff hQ_meas).mpr
      (continuousOn_const.integrableOn_compact hQ_compact)
  have hh_int : Integrable h :=
    (integrable_indicator_iff hK_meas).mpr
      (continuousOn_const.integrableOn_compact hK_compact)
  have habs_int : Integrable (fun x => |g x - u x|) :=
    (hg_int.sub hu_int).norm.congr (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, Pi.sub_apply])
  have hgu_int : Integrable (fun x => g x + u x) :=
    (hg_int.add hu_int).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply])
  have h2h_int : Integrable (fun x => 2 * h x) := hh_int.const_mul 2
  have hrhs_int : Integrable (fun x => g x + u x - 2 * h x) :=
    (hg_int.add hu_int).sub (hh_int.const_mul 2)
  have hpt : ∀ x, |g x - u x| ≤ g x + u x - 2 * h x := by
    intro x
    apply abs_sub_le_add_sub_two_mul
    · by_cases hx : x ∈ K
      · simp only [h, hx, indicator_of_mem]
        exact hlow x hx
      · simp [h, hx, hg.nonneg x]
    · by_cases hx : x ∈ K
      · have hxQ : x ∈ Q := hK_sub hx
        simp only [h, u, unif, hx, hxQ, indicator_of_mem]
        have hinv : 0 ≤ (vol Q)⁻¹ := inv_nonneg.mpr hvolQ_pos.le
        nlinarith
      · have hh0 : h x = 0 := by simp [h, hx]
        rw [hh0]
        exact indicator_nonneg (fun _ _ => inv_nonneg.mpr hvolQ_pos.le) x
  have hint_u : (∫ x, u x) = 1 := by
    simp only [u, unif]
    rw [integral_indicator hQ_meas, setIntegral_const, smul_eq_mul]
    change vol Q * (vol Q)⁻¹ = 1
    exact mul_inv_cancel₀ hvolQ_pos.ne'
  have hint_h : (∫ x, h x) = (1 - η) ^ n * (1 - δ) := by
    simp only [h]
    rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul]
    change vol K * ((1 - δ) * (vol Q)⁻¹) = (1 - η) ^ n * (1 - δ)
    rw [vol_dilate (1 - η) (by linarith) Q]
    have hne : vol Q ≠ 0 := hvolQ_pos.ne'
    field_simp [hne]
  have hmono : (∫ x, |g x - u x|) ≤ ∫ x, (g x + u x - 2 * h x) :=
    integral_mono habs_int hrhs_int hpt
  have hint_rhs : (∫ x, (g x + u x - 2 * h x)) = 2 - 2 * ((1 - η) ^ n * (1 - δ)) := by
    rw [integral_sub hgu_int h2h_int, integral_add hg_int hu_int, integral_const_mul,
      hg.mass, hint_u, hint_h]
    ring
  unfold tv
  linarith

theorem weak_tv_cube {n : ℕ} (hn : 2 ≤ n) (A : Frame n) (ε : ℝ) (he : 0 < ε) :
    weakNear (unif (A '' cube n)) (fun f => distCube f < ε) := by
  classical
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let δ : ℝ := ε' / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
  let η : ℝ := ε' / (2 * (n : ℝ))
  have hη_pos : 0 < η := div_pos hε'_pos (by linarith)
  have hη_lt : η < 1 := by
    dsimp only [η]
    rw [div_lt_one (by linarith)]
    linarith
  let Q := A '' cube n
  have hvolQ_pos : 0 < vol Q := vol_image_cube_pos A
  let c : (Fin n → Bool) → ℝ := fun v =>
    δ * (vol Q)⁻¹ * ∫ x, bumpFn A η v x
  have hc_pos : ∀ v, 0 < c v := fun v =>
    mul_pos (mul_pos hδ_pos (inv_pos.mpr hvolQ_pos)) (bumpFn_integral_pos A hη_pos hη_lt v)
  let tests : Finset (BoundedContinuousFunction (Space n) ℝ) :=
    Finset.univ.image (bumpBCF A η hη_pos.le)
  let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ => hc_pos v
  refine ⟨tests, ε₀, hε₀_pos, ?_⟩
  intro g hg hclose
  have hex : ∀ v : Fin n → Bool,
      ∃ x ∈ A.symm ⁻¹' Metric.ball (cornerCenter η v) (η / 2),
        (1 - δ) * (vol Q)⁻¹ ≤ g x := by
    intro v
    have hmem : bumpBCF A η hη_pos.le v ∈ tests :=
      Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hcv : |(∫ x, bumpFn A η v x * g x) - ∫ x, bumpFn A η v x * unif Q x| < c v :=
      lt_of_lt_of_le (hclose _ hmem) (Finset.inf'_le c (Finset.mem_univ v))
    exact exists_point_ge_of_close A hη_pos hη_lt v hg hcv
  choose x hx_ball hx_ge using hex
  let C : Set (Space n) := A ⁻¹' {w | (1 - δ) * (vol Q)⁻¹ ≤ g w}
  have hM_pos : 0 < (1 - δ) * (vol Q)⁻¹ := mul_pos (by linarith) (inv_pos.mpr hvolQ_pos)
  have hC_conv : Convex ℝ C := by
    have hsuper := convex_superlevel_of_logConcave hg.nonneg hg.concave hM_pos
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change (1 - δ) * (vol Q)⁻¹ ≤ g (A (a • u₁ + b • u₂))
    rw [map_add, map_smul, map_smul]
    exact hsuper hu₁ hu₂ ha hb hab
  let y : (Fin n → Bool) → Space n := fun v => A.symm (x v)
  have hy_mem : ∀ v, y v ∈ C := by
    intro v
    change (1 - δ) * (vol Q)⁻¹ ≤ g (A (A.symm (x v)))
    rw [A.apply_symm_apply]
    exact hx_ge v
  have hy_bounds : ∀ v i, (v i = true → 1 - η ≤ y v i) ∧ (v i = false → y v i ≤ -(1 - η)) :=
    fun v => (mem_ball_cornerCenter_bounds hη_pos hη_lt v (hx_ball v)).2
  have hlow : ∀ w ∈ dilate (1 - η) Q, (1 - δ) * (vol Q)⁻¹ ≤ g w := by
    rintro w ⟨q, ⟨u, hu, rfl⟩, rfl⟩
    have hz_bounds : ∀ i, -(1 - η) ≤ ((1 - η) • u) i ∧ ((1 - η) • u) i ≤ 1 - η := by
      intro i
      have ⟨hlo, hhi⟩ := (mem_cube_iff.mp hu) i
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    have hmemC : (1 - η) • u ∈ C :=
      convex_contains_cube_of_corners n (1 - η) C hC_conv y hy_mem hy_bounds ((1 - η) • u) hz_bounds
    change (1 - δ) * (vol Q)⁻¹ ≤ g (A ((1 - η) • u)) at hmemC
    rwa [map_smul] at hmemC
  have htv : tv g (unif Q) ≤ 1 - (1 - η) ^ n * (1 - δ) :=
    tv_le_of_lower_bound_on_dilate A hη_pos.le hη_lt.le hδ_pos.le hg hlow
  have h_nη : (n : ℝ) * η = ε' / 2 := by
    dsimp only [η]
    field_simp [hn_pos.ne']
  have hbern : 1 - ε' / 2 ≤ (1 - η) ^ n := by
    rw [← h_nη]
    exact one_sub_mul_le_pow_self n hη_pos.le hη_lt.le
  have hprod : 1 - ε' ≤ (1 - η) ^ n * (1 - δ) := by
    have hmul : (1 - ε' / 2) * (1 - δ) ≤ (1 - η) ^ n * (1 - δ) :=
      mul_le_mul_of_nonneg_right hbern (by linarith)
    have h1 : 1 - ε' ≤ (1 - ε' / 2) * (1 - δ) := by
      dsimp only [δ]
      nlinarith [sq_nonneg (ε' / 2)]
    exact h1.trans hmul
  have htv_lt : tv g (unif Q) < ε := by linarith
  have hbdd : BddBelow (range fun B : Frame n => tv g (unif (B '' cube n))) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact tv_nonneg g (unif (B '' cube n))⟩
  exact lt_of_le_of_lt (ciInf_le hbdd A) htv_lt

end CubeLocal
