-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Real LogConcaveEntropy278
open scoped Classical
namespace Fibers.OneDimensional
open BlocksLaw

/-- The centered scalar gap for an even density. -/
def scalarGap (g : ℝ → ℝ) := 2 * entropy volume g - log 12 - log (∫ x, x^2 * g x)

/-- Normalized even law with potential V on the half-interval. -/
def density (L : Length) (V : ℝ → ℝ) (x : ℝ) :=
  if |x| ∈ L.axis then exp (-V |x|) / (2 * ∫ t in L.axis, exp (-V t)) else 0

variable {L : Length} {V : ℝ → ℝ} {d : ℕ} {p : Profile d}
  {m : ℕ} {dims : Fin m → ℕ} {f : ℝ → Vec m}

theorem fold (h : Input p f dims) {u q : ℝ → ℝ}
    (hq : IntegrableOn (fun t => p.h t * q t) p.L.axis)
    (hu : ∀ x : ℝ, |x| ∈ p.L.axis → u x = q |x|) :
    Integrable (fun x => u x * BaseDensity p x) ∧
      (∫ x, u x * BaseDensity p x) = p.avg 0 q := by
  have he (x) : (weight p x * u x) * jac dims (width p.L f) x =
      u x * BaseDensity p x := by rw [mul_comm (weight p x),mul_assoc,h.jac_eq]
  simpa only [he] using h.base_test hq hu

theorem stats (h : Input p f dims) (hh : ∀ t ∈ p.L.axis, p.h t = exp (-p.V t)) :
    Law volume (BaseDensity p) ∧ Integrable (fun x => x^2 * BaseDensity p x) ∧
    (∫ x, x^2 * BaseDensity p x) = p.avg 0 (fun t => t^2) ∧
    entropy volume (BaseDensity p) = log (2*p.mass 0) + p.avg 0 p.V := by
  have hmass : Integrable (BaseDensity p) ∧ (∫ x, BaseDensity p x) = 1 := by
    simpa only [h.jac_eq] using h.normal
  have hsecond := fold h (u := fun x => x^2) (q := fun x => x^2) h.second
    (fun x _ => (sq_abs x).symm)
  have hv := fold h (u := fun x => p.V |x|) (q := p.V) h.potInt (fun _ _ => rfl)
  have hp := h.mass
  have he : (fun x => BaseDensity p x * log (BaseDensity p x)) =
      fun x => -(p.V |x| * BaseDensity p x) - log (2*p.mass 0) * BaseDensity p x := by
    funext x
    rw [BaseDensity]
    split
    · next hx =>
      rw [hh _ hx,log_div (exp_pos _).ne' (by positivity),log_exp]
      ring
    · ring
  have hi := hmass.1.const_mul (log (2*p.mass 0))
  refine ⟨⟨?_,hmass.1,hmass.2,by rw [he]; exact hv.1.neg.sub hi⟩,
    hsecond.1,hsecond.2,?_⟩
  · intro x
    unfold BaseDensity
    split
    · next hx => exact div_nonneg (h.hPos _ hx).le (by positivity)
    · exact le_rfl
  · have hn : Integrable (fun x => -(p.V |x| * BaseDensity p x)) := hv.1.neg
    rw [entropy,he,integral_sub hn hi,integral_neg,hv.2,integral_const_mul,hmass.2]
    ring

theorem constant_width (h : Input p f dims) (hf : ∀ x i, f x i = 1) :
    widthDet p f dims = 1 := by
  have h1 : p.avg 0 (fun _ => 1) = 1 := by
    simp only [Profile.avg,mul_one]
    exact div_self h.mass.ne'
  simp only [widthDet,hf,one_pow,h1,Finset.prod_const_one]

/-- The one-dimensional entropy consequence of Theorem 4.1. The density is
written on its open support, hence all equalities of laws disregard endpoints. -/
theorem entropy_bound (hl : L.valid) (hw : Weight L V) (hz : V 0 = 0)
    (hi : IntegrableOn (fun t => exp (-V t)) L.axis) :
    let g := density L V
    Law volume g ∧ Integrable (fun x => x^2 * g x) ∧
    0 < (∫ x, x^2 * g x) ∧ 0 ≤ scalarGap g ∧
    (scalarGap g = 0 ↔ ∃ b, L = .finite b ∧ ∀ t ∈ L.axis, V t = V 0) := by
  let w : ℝ → Vec 1 := fun _ _ => 1
  let dims : Fin 1 → ℕ := fun _ => 1
  let e := (Fintype.equivFin (Σ i, Fin (dims i))).symm
  let p := scaleProfile L V w dims e
  have hs : Scales L V w dims := by
    refine ⟨one_pos,fun _ => one_pos,hl,hw,hz,fun _ =>
      ⟨rfl,fun _ _ => one_pos,concaveOn_const _ hw.1.1,fun _ _ _ _ _ => le_rfl⟩,?_⟩
    simpa [w] using hi
  have hr := hs.regular e
  have hc := hs.comparison e
  have h : Input p w dims :=
    ⟨hs,fun _ _ => rfl,Clock.mass_pos hr hr.interval,hc.1,hs.int_potential⟩
  have hh : ∀ x, p.h x = exp (-V x) := by simp [p,scaleProfile,axialDensity,w]
  obtain ⟨hg,hm,hsq,hent⟩ := stats h (fun x _ => hh x)
  have hd : density L V = BaseDensity p := by
    funext x
    simp only [density,BaseDensity,hh,Profile.mass]
    rfl
  have hd' : (p.A 0).det = 1 := (Scales.avg_matrix e).trans (constant_width h (fun _ _ => rfl))
  have hv := h.avg_sq_pos
  have hp := h.mass
  have hlog : scalarGap (BaseDensity p) = log p.rhs - log p.lhs := by
    rw [scalarGap,hsq,hent,Profile.rhs,Profile.lhs,hd',mul_one,
      log_mul (by positivity) hp.ne',log_mul (by positivity) (exp_pos _).ne',
      log_exp,log_pow,log_mul (by norm_num) hv.ne',
      show log 12 = 2*log 2 + log 3 by
        rw [show (12:ℝ) = 2^2 * 3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
        norm_num]
    change 2 * (log 2 + log (p.mass 0) + p.avg 0 p.V) - _ - _ = _
    push_cast
    ring
  obtain ⟨hpos,hle,he⟩ := hs.ratio e
  dsimp only
  rw [hd,hlog,hsq]
  refine ⟨hg,hm,hv,sub_nonneg.mpr (log_le_log hpos hle),?_⟩
  rw [sub_eq_zero,eq_comm,Real.log_injOn_pos.eq_iff
    (show p.lhs ∈ Ioi (0:ℝ) from hpos) (show p.rhs ∈ Ioi (0:ℝ) from hpos.trans_le hle),he]
  exact ⟨fun ⟨b,hb,hv,_⟩ => ⟨b,hb,hv⟩, fun ⟨b,hb,hv⟩ => ⟨b,hb,hv,.inl (fun _ _ _ => rfl)⟩⟩

end Fibers.OneDimensional
