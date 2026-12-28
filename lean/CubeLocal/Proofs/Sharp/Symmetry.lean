-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Sharp.Body

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Sharp

variable {n : ℕ} {ε : ℝ}

private theorem covariance_change {T : Space n → Space n} (hT : MeasurePreserving T)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x i, |T x i| = |x (σ i)|) (i j : Fin n) :
    cov (unif (cornerCut n ε)) i j =
      ∫ x, T x i * T x j * unif (cornerCut n ε) x := by
  have hmem (x : Space n) : T x ∈ cornerCut n ε ↔ x ∈ cornerCut n ε := by
    have hs : (∑ k, |x (σ k)|) = ∑ k, |x k| := Equiv.sum_comp σ (fun k => |x k|)
    change (T x ∈ cube n ∧ _ ≤ _) ↔ (x ∈ cube n ∧ _ ≤ _)
    simp only [mem_cube, hσ, hs]
    refine and_congr_left' ⟨?_, fun h k => h (σ k)⟩
    intro h k
    obtain ⟨l, rfl⟩ := σ.surjective k
    exact h l
  have hu (x : Space n) : unif (cornerCut n ε) (T x) = unif (cornerCut n ε) x := by
    by_cases h : x ∈ cornerCut n ε <;> simp [unif, h, hmem]
  let g : Space n → ℝ := fun x => x i * x j * unif (cornerCut n ε) x
  have hg : Measurable g := by
    have hm : Measurable (unif (cornerCut n ε)) :=
      measurable_const.indicator (cut_closed n ε).measurableSet
    have hij : Measurable (fun x : Space n => x i * x j) := by fun_prop
    exact hij.mul hm
  have h := integral_map hT.measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := volume.map T))
  rw [hT.map_eq] at h
  change (∫ x, g x) = _
  rw [h]
  simp only [g, hu]

theorem cov_offDiag (ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    cov (unif (cornerCut n ε)) i j = 0 := by
  let f (k : Fin n) (x : ℝ) : ℝ := if k = i then -x else x
  have hf (k : Fin n) : MeasurePreserving (f k) := by
    by_cases h : k = i
    · simpa [f, h] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · rw [show f k = id by ext; simp [f, h]]
      exact MeasurePreserving.id _
  have h := covariance_change (ε := ε) (volume_preserving_pi hf) (Equiv.refl _)
    (by intro x k; simp [f, apply_ite (abs : ℝ → ℝ)]) i j
  simp only [f, ite_eq_left rfl, ite_eq_right (Ne.symm hij), neg_mul, integral_neg] at h
  change cov (unif (cornerCut n ε)) i j = - cov (unif (cornerCut n ε)) i j at h
  linarith

theorem cov_diag_eq (ε : ℝ) (i j : Fin n) :
    cov (unif (cornerCut n ε)) i i = cov (unif (cornerCut n ε)) j j := by
  let σ := Equiv.swap i j
  have hp : MeasurePreserving (fun x : Space n => fun k => x (σ k)) :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  rw [covariance_change hp σ (by intros; rfl)]
  simp only [σ, Equiv.swap_apply_left]
  rfl

theorem cov_scalar (ε : ℝ) (i : Fin n) :
    cov (unif (cornerCut n ε)) =
      Matrix.diagonal (fun _ => cov (unif (cornerCut n ε)) i i) := by
  ext j k
  by_cases h : j = k
  · subst k
    rw [Matrix.diagonal_apply_eq, cov_diag_eq ε j i]
  · rw [Matrix.diagonal_apply_ne _ h, cov_offDiag ε h]

end Sharp
end CubeLocal
