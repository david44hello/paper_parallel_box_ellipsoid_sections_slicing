-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
@[expose] public section

namespace Fibers.BendCert

/-- Integer polynomial expressions in the three variables m, u, y (in that order). -/
inductive E where
  | num : ℕ → E
  | var : Fin 3 → E
  | plus : E → E → E
  | minus : E → E → E
  | times : E → E → E
  | power : E → ℕ → E

instance (k : ℕ) : OfNat E k := ⟨E.num k⟩
instance : Add E := ⟨E.plus⟩
instance : Sub E := ⟨E.minus⟩
instance : Mul E := ⟨E.times⟩
instance : Pow E ℕ := ⟨E.power⟩

def E.value {R : Type} [CommRing R] (x : Fin 3 → R) : E → R
  | .num k => k
  | .var i => x i
  | .plus a b => a.value x + b.value x
  | .minus a b => a.value x - b.value x
  | .times a b => a.value x * b.value x
  | .power a n => a.value x ^ n

open MvPolynomial Finset

abbrev Poly := MvPolynomial (Fin 3) ℤ
abbrev Mon := Fin 3 →₀ ℕ
noncomputable def E.poly (p : E) : Poly := p.value X

theorem E.eval₂_poly {R : Type} [CommRing R] (p : E) (x : Fin 3 → R) :
    eval₂Hom (Int.castRingHom R) x p.poly = p.value x := by
  unfold poly
  induction p <;> simp_all [value]

theorem E.eval_poly (p : E) (x : Fin 3 → ℤ) : eval x p.poly = p.value x := by
  unfold poly
  induction p <;> simp_all [value]

/-- Upper bound on each variable's degree, counting both sides of a subtraction. -/
def E.deg (i : Fin 3) : E → ℕ
  | .num _ => 0
  | .var j => if i = j then 1 else 0
  | .plus a b | .minus a b => max (a.deg i) (b.deg i)
  | .times a b => a.deg i + b.deg i
  | .power a n => n * a.deg i

theorem E.degree_le (p : E) (i : Fin 3) : degreeOf i p.poly ≤ p.deg i := by
  unfold poly
  induction p with
  | num k =>
    change degreeOf i (k : Poly) ≤ 0
    rw [← map_natCast (C : ℤ →+* Poly), degreeOf_C]
  | var j => exact (degreeOf_X (R := ℤ) i j).le
  | plus a b ha hb => exact (degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | minus a b ha hb => exact (degreeOf_sub_le i _ _).trans (max_le_max ha hb)
  | times a b ha hb => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | power a n ha => exact (degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left n ha)

/-- Replacing all subtractions by additions gives a coefficientwise majorant. -/
def E.major : E → E
  | .num k => .num k
  | .var i => .var i
  | .plus a b | .minus a b => .plus a.major b.major
  | .times a b => .times a.major b.major
  | .power a n => .power a.major n

def Majorizes (p q : Poly) := ∀ d, |p.coeff d| ≤ q.coeff d

theorem Majorizes.mul {p q r s : Poly} (h : Majorizes p q) (g : Majorizes r s) :
    Majorizes (p*r) (q*s) := by
  intro d
  rw [coeff_mul, coeff_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (h _) (g _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem Majorizes.pow {p q : Poly} (h : Majorizes p q) (n : ℕ) :
    Majorizes (p^n) (q^n) := by
  induction n with
  | zero =>
    intro d
    simp only [pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem E.majorizes (p : E) : Majorizes p.poly p.major.poly := by
  unfold poly
  induction p with
  | num k =>
    intro d
    simp only [major, value, ← map_natCast (C : ℤ →+* Poly), coeff_C]
    split <;> simp
  | var i =>
    intro d
    simp only [major, value, coeff_X]
    split <;> simp
  | plus a b ha hb =>
    intro d
    simp only [major, value, AddMonoidAlgebra.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ha d) (hb d))
  | minus a b ha hb =>
    intro d
    simp only [major, value, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub]
    exact (abs_sub _ _).trans (add_le_add (ha d) (hb d))
  | times a b ha hb => exact ha.mul hb
  | power a n ha => exact ha.pow n

/-- The value at all ones of the majorant bounds every coefficient, even off support. -/
theorem E.abs_coeff_le (p : E) (d : Mon) :
    |p.poly.coeff d| ≤ p.major.value (fun _ => (1 : ℤ)) := by
  rw [← E.eval_poly, eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  have h (e : Mon) := (abs_nonneg _).trans (p.majorizes e)
  by_cases hd : d ∈ p.major.poly.support
  · exact (p.majorizes d).trans (single_le_sum (fun e _ => h e) hd)
  · have hz := notMem_support_iff.mp hd
    exact (p.majorizes d).trans (hz.le.trans (sum_nonneg fun e _ => h e))

end Fibers.BendCert
