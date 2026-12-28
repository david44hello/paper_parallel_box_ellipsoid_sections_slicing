-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.CenterComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Fibers.Stability
variable {n : ℕ} {b r θ : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

private theorem rigid_rescale (hr : 0 < r) :
    Shape (.finite (b/r)) (rescale r V) (rescale r f) (fun _ => 1) ↔
      Shape (.finite b) V f (fun _ => 1) := by
  have hm := Length.mem_scale hr (.finite b)
  constructor
  · rintro ⟨s,hs,hv,hf⟩
    cases hs
    have ht (x) (hx : x ∈ (Length.finite b).axis) :
        x/r ∈ (Length.finite (b/r)).axis := (hm _).mpr (by rwa [mul_div_cancel₀ _ hr.ne'])
    refine ⟨b,rfl,fun x hx => ?_,?_⟩
    · simpa only [rescale,mul_div_cancel₀ _ hr.ne',mul_zero] using hv _ (ht x hx)
    rcases hf with h | ⟨j,hj,he⟩
    · exact Or.inl fun x hx i => by simpa only [rescale,mul_div_cancel₀ _ hr.ne'] using h _ (ht x hx) i
    · refine Or.inr ⟨j,hj,fun x hx i => ?_⟩
      simpa only [rescale,mul_div_cancel₀ _ hr.ne',div_div_div_cancel_right₀ hr.ne'] using he _ (ht x hx) i
  · rintro ⟨s,hs,hv,hf⟩
    cases hs
    refine ⟨b/r,rfl,fun x hx => ?_,?_⟩
    · simpa only [rescale,mul_zero] using hv _ ((hm x).mp hx)
    rcases hf with h | ⟨j,hj,he⟩
    · exact Or.inl fun x hx i => h _ ((hm x).mp hx) i
    · refine Or.inr ⟨j,hj,fun x hx i => ?_⟩
      simpa only [rescale, div_div_eq_mul_div, mul_comm x r] using he _ ((hm x).mp hx) i

private theorem linear_rescale (hr : 0 < r) :
    (∃ v : Vec n, ∀ x : ℝ, |x| ∈ (Length.finite (b/r)).axis → rescale r m x = x • v) ↔
    (∃ v : Vec n, ∀ x : ℝ, |x| ∈ (Length.finite b).axis → m x = x • v) := by
  have hm := Length.mem_scale hr (.finite b)
  constructor
  · rintro ⟨v,h⟩
    refine ⟨r⁻¹ • v,fun x hx => ?_⟩
    have he := h (x/r) ((hm _).mpr (by rwa [abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']))
    rw [rescale,mul_div_cancel₀ _ hr.ne',div_eq_mul_inv,mul_smul] at he
    exact he
  · rintro ⟨v,h⟩
    refine ⟨r • v,fun x hx => ?_⟩
    rw [rescale,h (r*x) (by rw [abs_mul,abs_of_pos hr]; exact (hm _).mp hx),
      mul_comm,mul_smul]

theorem center_rescale (hr : 0 < r)
    (hc : CenterResult θ (.finite (b/r)) (rescale r V) (rescale r f) (rescale r m)) :
    CenterResult θ (.finite b) V f m := by
  obtain ⟨hz,hz₀,hcond⟩ := hc
  have hzero : rescale r (0 : ℝ → Vec n) = 0 := rfl
  obtain ⟨hZ,hG⟩ := (transport_scale (b := b) (V := V) (f := f) (m := m) hr).2 hz
  obtain ⟨hZ₀,hG₀⟩ := (transport_scale (b := b) (V := V) (f := f) (m := 0) hr).2 hz₀
  refine ⟨hZ,hZ₀,fun h => ?_⟩
  obtain ⟨hgap,he⟩ := hcond (controlled_rescale hr h)
  rw [hG,hG₀,hzero,he,rigid_rescale hr,linear_rescale hr]
  exact ⟨hgap,Iff.rfl⟩

def FiniteBound (C : ℝ) : Prop :=
  ∀ {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}, 0 < n →
    HalfProfile b V (fun i t => f t i) → Compatible (.finite b) f m →
      distance (movingDensity (.finite b) V f m) ≤ C * G (movingDensity (.finite b) V f 0)

theorem finite_reduction {C : ℝ} (htv : FiniteBound C) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n},
      BoxData (.finite b) V f → Compatible (.finite b) f m →
        CenterResult θ (.finite b) V f m ∧
        distance (movingDensity (.finite b) V f m) ≤ C * G (movingDensity (.finite b) V f 0) := by
  obtain ⟨θ,hθ,hc⟩ := normalized_center
  refine ⟨θ,hθ,?_⟩
  intro n b V f m h hm
  let r := halfMass b V f
  have hr : 0 < r := halfMass_pos h
  have hp := half_rescale h hr rfl
  have hmr := compatible_rescale hr hm
  have hcenter := hc h.dimension hp hmr
  have hzero : rescale r (0 : ℝ → Vec n) = 0 := rfl
  have hg := ((transport_scale (b := b) (V := V) (f := f) (m := 0) hr).2 hcenter.2.1).2
  refine ⟨center_rescale hr hcenter,?_⟩
  rw [(transport_scale (b := b) (V := V) (f := f) (m := m) hr).1,hg,hzero]
  exact htv h.dimension hp hmr

end Fibers.Stability
