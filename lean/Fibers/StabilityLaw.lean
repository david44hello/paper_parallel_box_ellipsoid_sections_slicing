-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.StabilityWidth
public import Fibers.StabilityLeastSquares

@[expose] public section

noncomputable section
open Set MeasureTheory Filter

namespace Fibers.Stability

/-- Law with density h on the positive interval. -/
def law (L : ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 L)).withDensity (fun x => ENNReal.ofReal (h x))

def delta (μ : Measure ℝ) (f : ℝ → ℝ) := 1 / square μ f - 1

def deficit (f : ℝ → ℝ) (x : ℝ) := 1 - f x

variable {L : ℝ} {h f H : ℝ → ℝ}

namespace Width

variable (W : Width L h f H)
include W

theorem int_density : Integrable h (volume.restrict (Ioo 0 L)) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le W.len.le).mp W.int

theorem expectation (g : ℝ → ℝ) :
    (∫ x, g x ∂law L h) = prim (fun x => g x * h x) L := by
  unfold law prim
  rw [integral_withDensity_eq_integral_toReal_smul₀ W.int_density.aemeasurable.ennreal_ofReal
    (by simp), intervalIntegral.integral_of_le W.len.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp [ENNReal.toReal_ofReal (W.density_pos x hx).le, mul_comm]

theorem prob : IsProbabilityMeasure (law L h) := by
  have hi := W.expectation (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, W.mass, Measure.real] at hi
  have ht := (ENNReal.toReal_pos_iff.mp (show 0 < (law L h univ).toReal by rw [hi]; norm_num)).2
  rw [isProbabilityMeasure_iff, ← ENNReal.ofReal_toReal ht.ne, hi, ENNReal.ofReal_one]

theorem ae_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂law L h, P x) ↔ ∀ᵐ x ∂volume.restrict (Ioo 0 L), P x := by
  rw [law, ae_withDensity_iff' W.int_density.aemeasurable.ennreal_ofReal]
  constructor
  · intro hp
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with x hx hi
    exact hx (ENNReal.ofReal_pos.mpr (W.density_pos x hi)).ne'
  intro hp
  exact hp.mono fun _ hx _ => hx

theorem supp : ∀ᵐ x ∂law L h, x ∈ Ioo 0 L :=
  W.ae_iff.mpr (ae_restrict_mem measurableSet_Ioo)

theorem mem {g : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn g (Ioo 0 L))
    (hb : ∀ x ∈ Ioo 0 L, |g x| ≤ C) : MemLp g 2 (law L h) := by
  have := W.prob
  apply MemLp.of_bound (μ := law L h) ((hc.aestronglyMeasurable measurableSet_Ioo).mono_ac
    (withDensity_absolutelyContinuous _ _)) C
  filter_upwards [W.supp] with x hx
  exact (Real.norm_eq_abs _).trans_le (hb x hx)

theorem mem_id : MemLp id 2 (law L h) := by
  apply W.mem (C := L) continuousOn_id
  intro x hx
  simpa [abs_of_pos hx.1] using hx.2.le

theorem square_id : 0 < square (law L h) id := by
  have := W.prob
  rw [square, integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) W.mem_id.integrable_sq]
  have he : Function.support (fun x : ℝ => id x ^ 2) =ᵐ[law L h] univ := by
    filter_upwards [W.supp] with x hx
    simp [hx.1.ne']
  rw [measure_congr he, measure_univ]
  norm_num

theorem range (x : ℝ) (hx : x ∈ Ioo 0 L) : f x ∈ Icc (0 : ℝ) 1 := by
  have hle := W.anti ⟨le_rfl, W.len.le⟩ (Ioo_subset_Icc_self hx) hx.1.le
  rw [W.init] at hle
  exact ⟨(W.pos x hx).le, hle⟩

theorem mem_width : MemLp f 2 (law L h) :=
  W.mem (C := 1) (W.cont.mono Ioo_subset_Icc_self) fun x hx => by
    rw [abs_of_pos (W.pos x hx)]
    exact (W.range x hx).2

theorem mem_deficit : MemLp (deficit f) 2 (law L h) := by
  have := W.prob
  exact (memLp_const (1 : ℝ)).sub W.mem_width

theorem square_bounds : square (law L h) f ∈ Icc (1 / 2 : ℝ) 1 := by
  have := W.prob
  constructor
  · obtain ⟨d, hd, hmono, hn⟩ := W.derivative
    have hq := W.quantile hd hmono hn
    have hl := hq.peak ⟨le_rfl, W.len.le⟩
    rw [hq.start, W.mean] at hl
    rw [square, W.expectation]
    linarith
  have he := integral_mono_ae W.mem_width.integrable_sq
    (integrable_const (μ := law L h) (1 : ℝ)) (by
      filter_upwards [W.supp] with x hx
      exact pow_le_one₀ (W.range x hx).1 (W.range x hx).2)
  simpa [square] using he

theorem delta_bounds : delta (law L h) f ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := W.square_bounds
  have hp : 0 < square (law L h) f := by linarith
  unfold delta
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]; linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hp]; linarith

omit W in
theorem sq_eq (μ : Measure ℝ) (g : ℝ → ℝ) : square μ g = 1 / (1 + delta μ g) := by
  simp [delta]

theorem mean_deficit :
    (∫ x, deficit f x ∂law L h) ≤ delta (law L h) f ∧
    square (law L h) (deficit f) ≤ delta (law L h) f := by
  have := W.prob
  have h1 := W.mem_deficit.integrable (by norm_num)
  have h2 := W.mem_width.integrable_sq
  have h3 : Integrable (fun x => 1 - f x ^ 2) (law L h) := (integrable_const _).sub h2
  have hb : (∫ x, 1 - f x ^ 2 ∂law L h) ≤ delta (law L h) f := by
    rw [integral_sub (integrable_const _) h2, integral_const]
    simp only [probReal_univ, one_smul]
    change 1 - square (law L h) f ≤ _
    rw [sq_eq (law L h) f]
    have hn := W.delta_bounds.1
    field_simp
    nlinarith
  constructor
  · apply le_trans (integral_mono_ae h1 h3 _) hb
    filter_upwards [W.supp] with x hx
    unfold deficit
    nlinarith [(W.range x hx).1, (W.range x hx).2]
  apply le_trans (integral_mono_ae W.mem_deficit.integrable_sq h3 _) hb
  filter_upwards [W.supp] with x hx
  unfold deficit
  nlinarith [(W.range x hx).1, (W.range x hx).2]

theorem ordinary : loss (law L h) (deficit f) ≤ delta (law L h) f := by
  have hh := loss_le W.mem_id W.square_id W.mem_deficit 0
  simpa using hh.trans (by simpa using W.mean_deficit.2)

end Width

end Fibers.Stability
