-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.Profile
@[expose] public section

noncomputable section
open Set Filter MeasureTheory Module Real LogConcaveEntropy278
open scoped Topology Classical
namespace Fibers.BlocksLaw

variable {m N d : ℕ} {dims : Fin m → ℕ} {p : Profile d}
  {f : ℝ → Vec m} {ρ : ∀ i, Vec (dims i) → ℝ}

abbrev Blocks (dims : Fin m → ℕ) := (i : Fin m) → Vec (dims i)
abbrev Space (dims : Fin m → ℕ) := ℝ × Blocks dims

def lookup (z : Space dims) : Slots dims → ℝ
  | none => z.1
  | some ⟨i,j⟩ => z.2 i j

def assemble (e : Slots dims ≃ Fin N) : Space dims ≃ᵐ Vec N where
  toFun z k := lookup z (e.symm k)
  invFun y := (y (e none), fun i j => y (e (some ⟨i,j⟩)))
  left_inv z := by simp [lookup]
  right_inv y := by
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    simp only [e.symm_apply_apply]
    cases k <;> rfl
  measurable_toFun := by
    apply Measurable.of_eval
    intro k
    change Measurable (fun z : Space dims => lookup z (e.symm k))
    cases e.symm k with
    | none => exact measurable_fst
    | some ij =>
      change Measurable (fun z : Space dims => z.2 ij.1 ij.2)
      fun_prop
  measurable_invFun := by
    change Measurable (fun y : Vec N => (y (e none), fun i j => y (e (some ⟨i,j⟩))))
    fun_prop

@[simp] theorem assembled (e : Slots dims ≃ Fin N) (z : Space dims) (a : Slots dims) :
    assemble e z (e a) = lookup z a := by
  change lookup z (e.symm (e a)) = _
  rw [e.symm_apply_apply]

/-- Coordinate reindexing preserves product volume, including all dependent blocks. -/
theorem assemble_preserving (e : Slots dims ≃ Fin N) :
    MeasurePreserving (assemble e) := by
  refine ⟨(assemble e).measurable, (Measure.pi_eq (μ := fun _ : Fin N => (volume : Measure ℝ))
    fun s _ => ?_).symm⟩
  have he : assemble e ⁻¹' Set.pi univ s =
      s (e none) ×ˢ Set.pi univ (fun i => Set.pi univ (fun j => s (e (some ⟨i,j⟩)))) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨by simpa only [assembled, lookup] using h (e none),
        fun i j => by simpa only [assembled, lookup] using h (e (some ⟨i,j⟩))⟩
    · intro h k
      obtain ⟨a, rfl⟩ := e.surjective k
      rw [assembled]
      cases a with
      | none => exact h.1
      | some ij => exact h.2 ij.1 ij.2
  rw [MeasurableEquiv.map_apply, he, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi,
    ← Equiv.prod_comp e, Fintype.prod_option, Fintype.prod_sigma]
  simp only [volume_pi_pi]

def jac (dims : Fin m → ℕ) (s : ℝ → Vec m) (x : ℝ) := ∏ i, s x i ^ dims i

def scaled (s : ℝ → Vec m) (g : ∀ i, Vec (dims i) → ℝ) (z : Space dims) :=
  ∏ i, g i ((s z.1 i)⁻¹ • z.2 i)

def sep (s : ℝ → Vec m) (w : ℝ → ℝ) (g : ∀ i, Vec (dims i) → ℝ) (z : Space dims) :=
  w z.1 * scaled s g z

variable {s : ℝ → Vec m} {w : ℝ → ℝ} {g : ∀ i, Vec (dims i) → ℝ}

/-- A null set in a single factor is still null after height-dependent rescaling.
This allows arbitrary Lebesgue densities without assuming chosen Borel versions. -/
theorem quasi_block (i : Fin m) (hs : Measurable (fun x => s x i)) (hp : ∀ x, 0 < s x i) :
    QuasiMeasurePreserving
      (fun z : Space dims => (s z.1 i)⁻¹ • z.2 i) volume volume := by
  have hm : Measurable (fun z : Space dims => (s z.1 i)⁻¹ • z.2 i) :=
    (hs.comp measurable_fst).inv.smul ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun U hU h0 => ?_⟩
  rw [Measure.map_apply hm hU, ← compl_mem_ae_iff]
  change ∀ᵐ z ∂(volume.prod volume : Measure (Space dims)), (s z.1 i)⁻¹ • z.2 i ∉ U
  apply (Measure.ae_prod_iff_ae_ae (hm hU).compl).mpr
  refine ae_of_all _ fun x => ?_
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec (dims i)))
    (inv_ne_zero (hp x).ne')).comp
    (Measure.quasiMeasurePreserving_eval (fun j => (volume : Measure (Vec (dims j)))) i)
  exact hq.ae (compl_mem_ae_iff.mpr h0)

theorem scaled_meas (hs : ∀ i, Measurable (fun x => s x i)) (hp : ∀ i x, 0 < s x i)
    (hg : ∀ i, Integrable (g i)) : AEStronglyMeasurable (scaled s g) volume :=
  Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
    (hg i).aestronglyMeasurable.comp_quasiMeasurePreserving (quasi_block i (hs i) (hp i))

theorem scaled_slice (hs : ∀ i x, 0 < s x i) (g : ∀ i, Vec (dims i) → ℝ) (x : ℝ) :
    (∫ y, scaled s g (x,y)) = jac dims s x * ∏ i, ∫ u, g i u := by
  rw [show (∫ y, scaled s g (x,y)) =
      ∏ i, ∫ u, g i ((s x i)⁻¹ • u) from integral_fin_nat_prod_volume_eq_prod
        (E := fun i => Vec (dims i)) (fun i u => g i ((s x i)⁻¹ • u))]
  simp_rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (hs _ x).le,
    finrank_pi, Fintype.card_fin, smul_eq_mul, Finset.prod_mul_distrib]
  rfl

theorem integrable_scaled_slice (hp : ∀ i x, 0 < s x i)
    (hg : ∀ i, Integrable (g i)) (x : ℝ) : Integrable (fun y => scaled s g (x,y)) :=
  Integrable.fin_nat_prod (E := fun i => Vec (dims i))
    (fun i => (hg i).comp_smul (inv_ne_zero (hp i x).ne'))

theorem integrable_sep (hs : ∀ i, Measurable (fun x => s x i)) (hp : ∀ i x, 0 < s x i)
    (hw : Measurable w) (hi : Integrable (fun x => w x * jac dims s x))
    (hg : ∀ i, Integrable (g i)) : Integrable (sep s w g) := by
  have hm : AEStronglyMeasurable (sep s w g) (volume.prod volume) :=
    (hw.comp measurable_fst).aestronglyMeasurable.mul (scaled_meas hs hp hg)
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x =>
    (integrable_scaled_slice hp hg x).const_mul (w x), ?_⟩
  let G (i : Fin m) (y : Vec (dims i)) := |g i y|
  refine (hi.norm.mul_const (∏ i, ∫ y, G i y)).congr (ae_of_all _ fun x => ?_)
  have eq (y : Blocks dims) : ‖sep s w g (x,y)‖ = |w x| * scaled s G (x,y) := by
    simp only [sep, scaled, G, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  dsimp only [Pi.mul_apply]
  simp_rw [eq, integral_const_mul, scaled_slice hp G, Real.norm_eq_abs, abs_mul]
  rw [abs_of_nonneg (show 0 ≤ jac dims s x from
    Finset.prod_nonneg (fun i _ => pow_nonneg (hp i x).le _)), mul_assoc]

theorem integral_sep (hp : ∀ i x, 0 < s x i) (hi : Integrable (sep s w g)) :
    (∫ z, sep s w g z) = (∫ x, w x * jac dims s x) * ∏ i, ∫ u, g i u := by
  refine (integral_prod _ hi).trans ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ y, w x * scaled s g (x,y)) = _
  rw [integral_const_mul, scaled_slice hp, ← mul_assoc]

end Fibers.BlocksLaw
