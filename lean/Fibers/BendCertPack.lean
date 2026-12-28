-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCertExpr
public import Fibers.BendCertDigits
@[expose] public section

namespace Fibers.BendCert
open MvPolynomial Finset

/-- The m-exponent varies fastest, followed by u and then y. A stride of 18
accommodates every u-exponent. The first stride a depends on the case. -/
def index (a : ℕ) (d : Mon) : ℕ := d 0 + a * (d 1 + 18 * d 2)

noncomputable def decode (a i : ℕ) : Mon :=
  Finsupp.equivFunOnFinite.symm ![i % a, i / a % 18, i / a / 18]

theorem index_decode (a i : ℕ) : index a (decode a i) = i := by
  change i % a + a * (i / a % 18 + 18 * (i / a / 18)) = i
  rw [Nat.mod_add_div, Nat.mod_add_div]

theorem decode_index {a : ℕ} {d : Mon} (hm : d 0 < a) (hu : d 1 < 18) :
    decode a (index a d) = d := by
  have ha : 0 < a := by omega
  have div : index a d / a = d 1 + 18 * d 2 := by
    rw [index, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hm, zero_add]
  ext j
  fin_cases j
  · change index a d % a = d 0
    rw [index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  · change index a d / a % 18 = d 1
    rw [div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · change index a d / a / 18 = d 2
    rw [div, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu, zero_add]

def packPoint (a : ℕ) : Fin 3 → ℤ := ![radix, (radix : ℤ)^a, (radix : ℤ)^(18*a)]

def packed (p : E) (a k : ℕ) := (p.value (packPoint a) + (bias k : ℤ)).toNat

theorem packPoint_prod (a : ℕ) (d : Mon) :
    ∏ i, packPoint a i ^ d i = (radix : ℤ)^index a d := by
  rw [Fin.prod_univ_three]
  change (radix : ℤ)^d 0 * ((radix : ℤ)^a)^d 1 * ((radix : ℤ)^(18*a))^d 2 = _
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  unfold index
  ring

/-- Bounds verified independently of the packed integer. -/
structure Fits (p : E) (a k : ℕ) : Prop where
  m : p.deg 0 < a
  u : p.deg 1 < 18
  last : p.deg 0 + a * (p.deg 1 + 18 * p.deg 2) < 2^k
  size : p.major.value (fun _ => (1 : ℤ)) < (half : ℤ)

namespace Fits
variable {p : E} {a k : ℕ} (h : Fits p a k)
include h

theorem left {d : Mon} (hd : d ∈ p.poly.support) : decode a (index a d) = d :=
  decode_index ((monomial_le_degreeOf 0 hd).trans (p.degree_le 0) |>.trans_lt h.m)
    ((monomial_le_degreeOf 1 hd).trans (p.degree_le 1) |>.trans_lt h.u)

theorem slot {d : Mon} (hd : d ∈ p.poly.support) : index a d < 2^k := by
  have b (i) := (monomial_le_degreeOf i hd).trans (p.degree_le i)
  apply lt_of_le_of_lt _ h.last
  unfold index
  exact Nat.add_le_add (b 0) (Nat.mul_le_mul_left _
    (Nat.add_le_add (b 1) (Nat.mul_le_mul_left _ (b 2))))

theorem sum_slots {A : Type} [AddCommMonoid A] (g : ℕ → ℤ → A) (hz : ∀ i, g i 0 = 0) :
    (∑ i ∈ range (2^k), g i (p.poly.coeff (decode a i))) =
      ∑ d ∈ p.poly.support, g (index a d) (p.poly.coeff d) := by
  have incl : p.poly.support.image (index a) ⊆ range (2^k) := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (h.slot hd)
  have inj : Set.InjOn (index a) p.poly.support := by
    intro d hd e he eq
    exact (h.left hd).symm.trans ((congrArg (decode a) eq).trans (h.left he))
  rw [← sum_subset incl, sum_image inj]
  · apply sum_congr rfl
    intro d hd
    rw [h.left hd]
  · intro i _ hnot
    have hn : decode a i ∉ p.poly.support :=
      fun hi => hnot (mem_image.mpr ⟨_, hi, index_decode a i⟩)
    rw [notMem_support_iff.mp hn, hz]

theorem digits_eq : packed p a k =
    digits (2^k) (fun i => shift (p.poly.coeff (decode a i))) := by
  unfold packed
  rw [← E.eval_poly, eval_eq']
  simp_rw [packPoint_prod]
  have hs := h.sum_slots (fun i c => c * (radix : ℤ)^i) (by simp)
  rw [← hs]
  exact packed_eq_digits k _ (fun i => (p.abs_coeff_le _).trans_lt h.size)

theorem score_eq : score k (packed p a k) = ∑ d ∈ p.poly.support, charge (p.poly.coeff d) := by
  rw [h.digits_eq, score_digits _ _ (fun i => shift_lt ((p.abs_coeff_le _).trans_lt h.size))]
  simp_rw [score_shift]
  exact h.sum_slots (fun _ c => charge c) (by simp [charge])

/-- No negative coefficient can occur when the total is below the penalty.
All remaining nonzero coefficients contribute exactly one. -/
theorem sound {count : ℕ} (hc : score k (packed p a k) = count) (hl : count < 20000) :
    p.poly.support.card = count ∧ ∀ d ∈ p.poly.support, 0 < p.poly.coeff d := by
  rw [h.score_eq] at hc
  have pos (d) (hd : d ∈ p.poly.support) : 0 < p.poly.coeff d := by
    have he : charge (p.poly.coeff d) ≤ count := by
      rw [← hc]
      exact single_le_sum (f := fun e => charge (p.poly.coeff e)) (fun _ _ => Nat.zero_le _) hd
    have hn := mem_support_iff.mp hd
    unfold charge at he
    split at he <;> omega
  refine ⟨?_, pos⟩
  rw [← hc, card_eq_sum_ones]
  apply sum_congr rfl
  intro d hd
  simp [charge, pos d hd, not_lt.mpr (pos d hd).le]

/-- Extract an individual signed coefficient, for the strict positivity witnesses. -/
theorem read {d : Mon} (hm : d 0 < a) (hu : d 1 < 18) (hi : index a d < 2^k) :
    packed p a k / radix^(index a d) % radix = shift (p.poly.coeff d) := by
  rw [h.digits_eq, digits_get hi _ (fun i => shift_lt ((p.abs_coeff_le _).trans_lt h.size)),
    decode_index hm hu]

theorem coeff_pos {d : Mon} (hm : d 0 < a) (hu : d 1 < 18) (hi : index a d < 2^k)
    (hp : half < packed p a k / radix^(index a d) % radix) : 0 < p.poly.coeff d := by
  rw [h.read hm hu hi] at hp
  unfold shift at hp
  omega

end Fits
end Fibers.BendCert
