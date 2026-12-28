-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendFunction

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

/-- The unnormalized residual moment Z = p r and sum B₁ = B / p. -/
def Z (j u l : ℝ) := l-u^2/j
def B₁ (c b : Vec n) := ∑ i, b i^2/c i

def value (p j u l : ℝ) (c b : Vec n) :=
  Real.log 3 + Real.log j + (∑ i, Real.log (c i)) + Real.log (1+3*Z j u l*B₁ c b)
    - ((n:ℝ)+3)*Real.log p

def changeValue (d : Data n) (dp dj du dl : ℝ) (dc db : Vec n) :=
  (dj/d.Q + alpha d * (dl - 2*(d.U/d.Q)*du + (d.U/d.Q)^2*dj) +
    (∑ i, diagWeight d i * dc i) - ((n:ℝ)+3)*dp) / d.p +
    beta d * ∑ i, 2*d.b i*db i/d.A i

variable (d : Data n)

theorem factor_pos : 0 < 1+3*d.r*d.B d.b := by
  have hb : 0 ≤ d.B d.b :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (d.A_pos i).le
  have := d.r_nonneg
  positivity

theorem Z_eq : Z (d.p*d.Q) (d.p*d.U) (d.p*d.T) = d.p*d.r := by
  unfold Z Data.r
  have := d.p_pos
  have := d.Q_pos
  field_simp

theorem B₁_eq : B₁ (fun i => d.p*d.A i) d.b = d.B d.b / d.p := by
  rw [B₁, Data.B, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_div, mul_comm d.p]

theorem factor_eq :
    1 + 3 * Z (d.p*d.Q) (d.p*d.U) (d.p*d.T) * B₁ (fun i => d.p*d.A i) d.b =
    1 + 3*d.r*d.B d.b := by
  rw [Z_eq, B₁_eq]
  have := d.p_pos
  field_simp

private theorem collect (dp dj du dl : ℝ) (dc db : Vec n) :
    0 + dj/(d.p*d.Q) + (∑ i, dc i/(d.p*d.A i)) +
        (0 + (0 * (d.p*d.r) +
          3 * (dl - ((2*(d.p*d.U)*du)*(d.p*d.Q) - (d.p*d.U)^2*dj)/(d.p*d.Q)^2)) *
          (d.B d.b / d.p) +
          3*(d.p*d.r)*(∑ i, ((2*d.b i*db i)*(d.p*d.A i) - d.b i^2*dc i)/(d.p*d.A i)^2)) /
          (1+3*d.r*d.B d.b) - ((n:ℝ)+3)*(dp/d.p) =
      changeValue d dp dj du dl dc db := by
  have hp := d.p_pos
  have hq := d.Q_pos
  have hf := factor_pos d
  have hc : (∑ i, dc i/(d.p*d.A i)) +
      (3*(d.p*d.r)*(∑ i, ((2*d.b i*db i)*(d.p*d.A i) - d.b i^2*dc i)/(d.p*d.A i)^2)) /
        (1+3*d.r*d.B d.b) =
      (∑ i, diagWeight d i * dc i)/d.p + beta d * ∑ i, 2*d.b i*db i/d.A i := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := d.A_pos i
    unfold diagWeight beta
    field_simp
    ring
  have hz : (3 * (dl - ((2*(d.p*d.U)*du)*(d.p*d.Q) - (d.p*d.U)^2*dj)/(d.p*d.Q)^2)) *
      (d.B d.b / d.p) / (1+3*d.r*d.B d.b) =
      alpha d * (dl - 2*(d.U/d.Q)*du + (d.U/d.Q)^2*dj) / d.p := by
    unfold alpha
    field_simp
    ring
  unfold changeValue
  rw [div_mul_eq_div_div, add_div]
  linear_combination hc + hz

set_option maxHeartbeats 1000000 in
theorem value_deriv {x dp dj du dl : ℝ} {dc db : Vec n}
    {p j u l : ℝ → ℝ} {c b : ℝ → Vec n}
    (hp : HasDerivAt p dp x) (hj : HasDerivAt j dj x)
    (hu : HasDerivAt u du x) (hl : HasDerivAt l dl x)
    (hc : ∀ i, HasDerivAt (fun y => c y i) (dc i) x)
    (hb : ∀ i, HasDerivAt (fun y => b y i) (db i) x)
    (ep : p x = d.p) (ej : j x = d.p*d.Q) (eu : u x = d.p*d.U) (el : l x = d.p*d.T)
    (ec : ∀ i, c x i = d.p*d.A i) (eb : b x = d.b) :
    HasDerivAt (fun y => value (p y) (j y) (u y) (l y) (c y) (b y))
      (changeValue d dp dj du dl dc db) x := by
  have pj : j x ≠ 0 := by rw [ej]; exact (mul_pos d.p_pos d.Q_pos).ne'
  have pc (i) : c x i ≠ 0 := by rw [ec]; exact (mul_pos d.p_pos (d.A_pos i)).ne'
  have hZ := hl.sub ((hu.pow 2).div hj pj)
  have hB := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hb i).pow 2).div (hc i) (pc i))
  have hC := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hc i).log (pc i))
  have hG := (hasDerivAt_const x (1:ℝ)).add (((hasDerivAt_const x (3:ℝ)).mul hZ).mul hB)
  have e : c x = fun i => d.p*d.A i := funext ec
  have hfact : 1+3*Z (j x) (u x) (l x)*B₁ (c x) (b x) ≠ 0 := by
    rw [ej,eu,el,e,eb,factor_eq]
    exact (factor_pos d).ne'
  have hv := ((((hasDerivAt_const x (Real.log 3)).add (hj.log pj)).add hC).add
    (hG.log hfact)).sub ((hp.log (ep ▸ d.p_pos.ne')).const_mul ((n:ℝ)+3))
  have hz := Z_eq d
  have hb' := B₁_eq d
  unfold Z at hz
  unfold B₁ at hb'
  convert hv using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
    ep, ej, eu, el, e, eb, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [hz, hb']
  have he := factor_eq d
  rw [Z_eq, B₁_eq] at he
  rw [he]
  simpa only [zero_add] using (collect d dp dj du dl dc db).symm

end Fibers.BendVary.Gradient
