-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Gamma
public import CubeLocal.Proofs.ShellScale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

private theorem kernel_times_pow (n k : ℕ) :
    IntegrableOn (fun t => shellKernel n t * t ^ k) (Ioi (0 : ℝ)) := by
  have h := (gamma_nat_integrable (k + 1)).sub
    ((gamma_nat_integrable k).const_mul ((n : ℝ) + 1))
  exact h.congr_fun (fun t _ => by simp only [shellKernel, Pi.sub_apply]; ring) measurableSet_Ioi

private theorem kernel_integrable (n : ℕ) : IntegrableOn (shellKernel n) (Ioi (0 : ℝ)) := by
  simpa using kernel_times_pow n 0

private theorem kernel_tail (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ t in Ici q, shellKernel n t) = (q - n) * Real.exp (-q) := by
  let P := fun t : ℝ => ((n : ℝ) - t) * Real.exp (-t)
  have hder : ∀ t ∈ Ici q, HasDerivAt P (shellKernel n t) t := by
    intro t _
    have hd := ((hasDerivAt_id' t).const_sub (n : ℝ)).mul ((hasDerivAt_id' t).neg.exp)
    convert hd using 1
    simp only [shellKernel, Pi.neg_apply]
    ring
  have h₀ : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h₁ : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlim : Tendsto P atTop (𝓝 0) := by
    simpa [P, sub_mul] using (h₀.const_mul (n : ℝ)).sub h₁
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' hder
    ((kernel_integrable n).mono_set (Ioi_subset_Ioi hq.le)) hlim]
  unfold P
  ring

private def sliced (f : Density n) (u : ℝ) (z : ℝ × Space n) : ℝ :=
  (shell f u z.1).indicator (fun _ => shellKernel n z.1) z.2

private theorem sliced_at_point (f : Density n) (u : ℝ) (hu : 0 < u)
    (x : Space n) (hx : 0 ≤ f x) :
    tailExcess f u x = u * ∫ t in Ioi (0 : ℝ), sliced f u (t,x) := by
  by_cases hlt : f x < u
  · rcases hx.eq_or_lt with hz | hp
    · have he : ∀ t, sliced f u (t,x) = 0 := by
        intro t
        have h : x ∉ shell f u t := fun h => (mul_pos hu (Real.exp_pos (-t))).not_ge
          (h.1.trans (le_of_eq hz.symm))
        exact indicator_of_notMem h _
      simp [tailExcess, he, ← hz]
    let q := Real.log (u / f x)
    have hq : 0 < q := Real.log_pos ((one_lt_div hp).mpr hlt)
    have hqexp : Real.exp (-q) = f x / u := by
      rw [Real.exp_neg, Real.exp_log (div_pos hu hp), inv_div]
    have he : (fun t => sliced f u (t,x)) = (Ici q).indicator (shellKernel n) := by
      ext t
      have hm : x ∈ shell f u t ↔ t ∈ Ici q := by
        change u * Real.exp (-t) ≤ f x ∧ f x < u ↔ q ≤ t
        rw [and_iff_left hlt, mul_comm, ← le_div_iff₀ hu, ← hqexp, Real.exp_le_exp, neg_le_neg_iff]
      by_cases ht : t ∈ Ici q
      · simp [sliced, hm.mpr ht, ht]
      · simp [sliced, mt hm.mp ht, ht]
    rw [he, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ioi.mpr hq), kernel_tail n hq, hqexp, tailExcess, if_pos hlt]
    change f x * (q - n) = _
    field_simp
  · have he : ∀ t, sliced f u (t,x) = 0 :=
      fun t => indicator_of_notMem (show x ∉ shell f u t from fun h => hlt h.2) _
    simp [tailExcess, hlt, he]

private theorem shell_small (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {u : ℝ} (hu : 0 < u) (hu0 : u < f 0) {t : ℝ} (ht : 0 < t) :
    vol (shell f u t) ≤ (1 + t ^ n) * vol (shell f u 1) := by
  have hv : 0 ≤ vol (shell f u 1) := measureReal_nonneg
  rw [add_mul, one_mul]
  rcases le_total t 1 with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hsub : shell f u t ⊆ shell f u 1 := fun _ hx =>
      ⟨cut_mono f hu h hx.1, hx.2⟩
    exact measureReal_mono hsub
      (measure_ne_top_of_subset (fun x hx => hx.1) (cut_finite hf hu 1))
  · apply le_add_of_nonneg_of_le hv
    simpa only [one_pow, mul_one, mul_comm] using shell_scale hn hf hu hu0 zero_lt_one h

private theorem shell_measurable {f : Density n} (hf : EvenLaw f) (u t : ℝ) :
    MeasurableSet (shell f u t) :=
  (cut_measurable hf u t).inter (measurableSet_lt hf.usc.measurable measurable_const)

private theorem sliced_integral (f : Density n) (hf : EvenLaw f) (u t : ℝ) :
    (∫ x, sliced f u (t, x)) = shellKernel n t * vol (shell f u t) := by
  change (∫ x, (shell f u t).indicator (fun _ => shellKernel n t) x) = _
  rw [integral_indicator (shell_measurable hf u t), setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private theorem sliced_integrable (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {u : ℝ} (hu : 0 < u) (hu0 : u < f 0) :
    Integrable (sliced f u) ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (sliced f u) := by
    have hf' := hf.usc.measurable
    let D : Set (ℝ × Space n) := {z | z.2 ∈ shell f u z.1}
    have hD : MeasurableSet D :=
      (measurableSet_le (measurable_const.mul (measurable_fst.neg.exp)) (hf'.comp measurable_snd)).inter
        (measurableSet_lt (hf'.comp measurable_snd) measurable_const)
    have he : sliced f u = D.indicator (fun z => shellKernel n z.1) := by
      ext z
      by_cases hz : z.2 ∈ shell f u z.1 <;> simp [D, sliced, hz]
    rw [he]
    apply Measurable.indicator _ hD
    unfold shellKernel
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards with t
    have hfin : volume (shell f u t) ≠ ∞ :=
      measure_ne_top_of_subset (fun x hx => hx.1) (cut_finite hf hu t)
    exact (integrable_indicator_iff (shell_measurable hf u t)).mpr
      (integrableOn_const (C := shellKernel n t) hfin)
  · have ha := (((kernel_integrable n).norm.add (kernel_times_pow n n).norm).mul_const
      (vol (shell f u 1)))
    have hmeas : AEStronglyMeasurable (sliced f u)
        ((volume.restrict (Ioi 0)).prod volume) := hm.aestronglyMeasurable
    refine ha.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpt : (fun x => ‖sliced f u (t, x)‖) =
        (shell f u t).indicator (fun _ => |shellKernel n t|) := by
      ext x
      by_cases hx : x ∈ shell f u t <;> simp [sliced, hx]
    rw [hpt, integral_indicator (shell_measurable hf u t), setIntegral_const,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg measureReal_nonneg]
    have ht' : 0 < t := ht
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht' n)]
    change vol (shell f u t) * |shellKernel n t| ≤ _
    have hh := mul_le_mul_of_nonneg_right (shell_small hn hf hu hu0 ht') (abs_nonneg (shellKernel n t))
    linarith

theorem shell_integral {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {u : ℝ} (hu : 0 < u) (hu0 : u < f 0) :
    IntegrableOn (fun t => shellKernel n t * vol (shell f u t)) (Ioi (0 : ℝ)) ∧
    (∫ x, tailExcess f u x) = u * ∫ t in Ioi (0 : ℝ), shellKernel n t * vol (shell f u t) := by
  have hi := sliced_integrable hn hf hu hu0
  have he : (fun t => ∫ x, sliced f u (t, x)) =
      (fun t => shellKernel n t * vol (shell f u t)) := funext (sliced_integral f hf u)
  constructor
  · rw [← he]
    exact hi.integral_prod_left
  · rw [← he, ← integral_prod _ hi, integral_prod_symm _ hi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun x => sliced_at_point f u hu x (hf.nonneg x)))

theorem tail_bound {n : ℕ} (hn : 2 ≤ n) {f : Density n} (hf : EvenLaw f)
    {u : ℝ} (hu : 0 < u) (hu0 : u < f 0) : (∫ x, tailExcess f u x) ≤ 0 := by
  obtain ⟨hi, he⟩ := shell_integral hn hf hu hu0
  exact tail_of_shell_bounds f hu (shell_scale hn hf hu hu0) hi he

end CubeLocal
