-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.CubicPoly
public import Fibers.BendCertPack

@[expose] public section
namespace Fibers.Cubic.Table
open BendCert

def Y (e w l : E) : E :=
  3 * e ^ 3 + 6 * w * e ^ 2 + 6 * w ^ 2 * e + 4 * w ^ 3 + 2 * w * l ^ 2

def C (m l n : E) : E := m * (m + l) * Y (2 * m + l) (n - l) l

def A (m l n : E) : E :=
  (6 * m ^ 2 - 4 * n * m + n ^ 2 + n * l) * (m + l) * Y (2 * m + l) (n - l) l
    - 18 * m ^ 3 * (2 * m + l) ^ 3

def B (m l n : E) : E :=
  A m l n * (A m l n - (n - m) * C m l n) - n * l * C m l n ^ 2

section
variable (x : Fin 3 → ℝ) (p q : E) (k : ℕ)
private theorem val_add : (p+q).value x = p.value x + q.value x := rfl
private theorem val_sub : (p-q).value x = p.value x - q.value x := rfl
private theorem val_mul : (p*q).value x = p.value x * q.value x := rfl
private theorem val_pow : (p^k).value x = p.value x ^ k := rfl
private theorem val2 : (2 : E).value x = 2 := Nat.cast_ofNat
private theorem val3 : (3 : E).value x = 3 := Nat.cast_ofNat
private theorem val4 : (4 : E).value x = 4 := Nat.cast_ofNat
private theorem val6 : (6 : E).value x = 6 := Nat.cast_ofNat
private theorem val18 : (18 : E).value x = 18 := Nat.cast_ofNat

/-- These expressions evaluate to the same polynomials used for Lemma 2.2. -/
theorem equations (m l n : E) :
    (A m l n).value x = Cubic.A (m.value x) (l.value x) (n.value x) ∧
    (B m l n).value x = Cubic.B (m.value x) (l.value x) (n.value x) := by
  simp only [B,A,C,Y,Cubic.B,Cubic.A,Cubic.C,Cubic.Y,
    val_add,val_sub,val_mul,val_pow,val2,val3,val4,val6,val18,and_self]

end

def u := E.var 0
def v := E.var 1
def m : E := 1 + u + v

def Count (p : E) (k : ℕ) : Prop :=
  p.poly.support.card = k ∧ ∀ d ∈ p.poly.support, 0 < p.poly.coeff d

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem count (p : E) (k : ℕ) (hf : Fits p 13 8)
    (hs : score 8 (packed p 13 8) = k) (hl : k < 20000) : Count p k :=
  hf.sound hs hl

/-- The six entries of the table in Section 2. The unused third variable
has degree zero. The two active exponents are packed with stride 13. -/
theorem counts :
    (Count (A m u (u+v)) 27 ∧ Count (B m u (u+v)) 88) ∧
    (Count (A m 1 (m+u)) 28 ∧ Count (B m 1 (m+u)) 90) ∧
    (Count (A m (1+v) (m+u+v)) 28 ∧ Count (B m (1+v) (m+u+v)) 90) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals apply count
  all_goals first | exact (by decide +kernel) | constructor <;> decide +kernel

end Fibers.Cubic.Table
