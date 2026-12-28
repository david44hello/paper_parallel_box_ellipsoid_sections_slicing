-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendCenterOne
public import Fibers.BendCenterReduce

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Fibers.BendCenter
variable {n : ℕ}

theorem box_of_linear {K : Set (Vec n)} (L : Vec n →ₗ[ℝ] Vec n)
    (hi : Function.Injective L) (h : ∀ x, x ∈ K ↔ L x ∈ cube n) : CenteredBox K := by
  let e := LinearEquiv.ofInjectiveEndo L hi
  refine ⟨e.symm, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨e x, (h x).mp hx, e.symm_apply_apply _⟩
  · rintro ⟨y,hy,rfl⟩
    apply (h _).mpr
    change e (e.symm y) ∈ cube n
    rwa [e.apply_symm_apply]

namespace Data
variable (d : Data n) {m : ℝ → Vec n} {a η : Vec n}

theorem full_form (ho : d.Odd m) (hf : d.Form m a η) {x : ℝ} (hx : |x| ≤ d.t+1)
    (i : Fin n) : m x i = a i*x + η i*(d.z x - d.z (-x)) := by
  rcases le_total 0 x with h|h
  · rw [hf x ⟨h,(abs_le.mp hx).2⟩, show d.z (-x) = 0 from max_eq_right
      (by linarith [d.ht]), sub_zero]
  have hm := congrFun (ho x (abs_le.mp hx)) i
  rw [Pi.neg_apply, hf (-x) ⟨by linarith, by linarith [(abs_le.mp hx).1]⟩] at hm
  rw [show d.z x = 0 from max_eq_right (by linarith [d.ht])]
  linarith

theorem linear_at_zero (ho : d.Odd m) (hc : Convex ℝ (d.K m)) (ht : d.t = 0) :
    ∃ v : Vec n, ∀ x : ℝ, |x| ≤ d.t+1 → m x = x • v := by
  obtain ⟨a,η,hf,_⟩ := d.form_exists hc ho
  refine ⟨a+η, fun x hx => ?_⟩
  ext i
  rw [d.full_form ho hf hx, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  have hz : d.z x - d.z (-x) = x := by unfold z; rw [ht]; grind
  rw [hz]
  ring

theorem flat_box (ho : d.Odd m) (hc : Convex ℝ (d.K m)) (hb : ∀ i, d.b i = 0) :
    CenteredBox (d.K m) := by
  obtain ⟨a,η,hf,hη⟩ := d.form_exists hc ho
  have he (i) : η i = 0 := abs_nonpos_iff.mp (by simpa [hb] using hη i)
  let L : Vec (n+1) →ₗ[ℝ] Vec (n+1) :=
    { toFun := fun x => Fin.cons (x 0 / (d.t+1)) (fun i => x i.succ - a i * x 0)
      map_add' := by
        intro x y
        ext j
        cases j using Fin.cases <;> simp <;> ring
      map_smul' := by
        intro c x
        ext j
        cases j using Fin.cases <;> simp <;> ring }
  have hi : Function.Injective L := by
    intro x y h
    have h0 : x 0 = y 0 := (div_left_inj₀ d.end_pos.ne').mp (congrFun h 0)
    ext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ i =>
      have e := congrFun h i.succ
      simpa [L,h0] using e
  apply box_of_linear L hi
  intro x
  change x ∈ d.K m ↔ ∀ i, |L x i| ≤ 1
  rw [memK, Fin.forall_fin_succ]
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
    abs_div, abs_of_pos d.end_pos, div_le_one d.end_pos]
  apply and_congr_right
  intro hx
  simp [d.full_form ho hf hx, he, w, hb]

private theorem strips (t x y : ℝ) (ht : 0 ≤ t) :
    (|x| ≤ t+1 ∧ |y - (max (x-t) 0 - max (-x-t) 0)| ≤ 1 - max (|x|-t) 0) ↔
    (|y| ≤ 1 ∧ |2*x-y| ≤ 2*t+1) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, max_eq_right (by linarith : -x-t ≤ 0)]
    rcases le_total x t with h|h
    · rw [max_eq_right (by linarith : x-t ≤ 0)]
      simp only [abs_le]; grind
    · rw [max_eq_left (by linarith : 0 ≤ x-t)]
      simp only [abs_le]; grind
  · rw [abs_of_nonpos hx, max_eq_right (by linarith : x-t ≤ 0)]
    rcases le_total (-x) t with h|h
    · rw [max_eq_right (by linarith : -x-t ≤ 0)]
      simp only [abs_le]; grind
    · rw [max_eq_left (by linarith : 0 ≤ -x-t)]
      simp only [abs_le]; grind

/-- The two strips in the nonconstant plane and the sheared intervals
in all other coordinates are an invertible linear preimage of the cube. -/
theorem strip_box (j : Fin n) (e : ℝ) (he : |e| = 1) (v : Vec n)
    (hb : d.b j = 1) (hz : ∀ i, i ≠ j → d.b i = 0)
    (hf : ∀ x, |x| ≤ d.t+1 → m x j = v j*x+e*(d.z x-d.z (-x)))
    (hflat : ∀ x, |x| ≤ d.t+1 → ∀ i, i ≠ j → m x i = v i*x) :
    CenteredBox (d.K m) := by
  have h2 : e*e = 1 := by rw [← sq, ← sq_abs, he, one_pow]
  have hp : 0 < 2*d.t+1 := by linarith [d.ht]
  let Y := fun x : Vec (n+1) => fun i : Fin n => x i.succ-v i*x 0
  let L : Vec (n+1) →ₗ[ℝ] Vec (n+1) :=
    { toFun := fun x => Fin.cons ((2*x 0-e*Y x j)/(2*d.t+1)) (Y x)
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> simp [Y] <;> ring
      map_smul' := by
        intro c x
        ext i
        cases i using Fin.cases <;> simp [Y] <;> ring }
  have hi : Function.Injective L := by
    intro x y h
    have hY (i : Fin n) : Y x i = Y y i := by simpa [L] using congrFun h i.succ
    have hX : 2*x 0 - e*Y x j = 2*y 0 - e*Y y j :=
      (div_left_inj₀ hp.ne').mp (congrFun h 0)
    rw [hY] at hX
    have h0 : x 0 = y 0 := by linarith
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => simpa [Y,h0] using hY i
  apply box_of_linear L hi
  intro x
  change x ∈ d.K m ↔ ∀ i, |L x i| ≤ 1
  rw [d.memK, Fin.forall_fin_succ]
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
    abs_div, abs_of_pos hp, div_le_one hp]
  have hj : (|x 0| ≤ d.t+1 ∧ |x j.succ - m (x 0) j| ≤ d.w j |x 0|) ↔
      (|Y x j| ≤ 1 ∧ |2*x 0 - e*Y x j| ≤ 2*d.t+1) := by
    have hY : |e*Y x j| = |Y x j| := by rw [abs_mul, he, one_mul]
    rw [← hY, ← strips _ _ _ d.ht]
    apply and_congr_right
    intro hx
    rw [hf _ hx, w, hb, one_mul]
    have eq : e*Y x j - (d.z (x 0) - d.z (-x 0)) =
        e*(x j.succ - (v j*x 0 + e*(d.z (x 0) - d.z (-x 0)))) := by
      unfold Y
      linear_combination (d.z (x 0) - d.z (-x 0))*h2
    change _ ↔ |e*Y x j - (d.z (x 0) - d.z (-x 0))| ≤ 1-d.z |x 0|
    rw [eq, abs_mul, he, one_mul]
  have eq (hx : |x 0| ≤ d.t+1) (i : Fin n) (hi : i ≠ j) :
      (|x i.succ - m (x 0) i| ≤ d.w i |x 0|) ↔ |Y x i| ≤ 1 := by
    rw [hflat _ hx i hi, w, hz i hi, zero_mul, sub_zero]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨h₁,h₂⟩ := hj.mp ⟨hx,h j⟩
    exact ⟨h₂, fun i => if hi : i = j then hi.symm ▸ h₁ else (eq hx i hi).mp (h i)⟩
  · rintro ⟨h₂,h⟩
    obtain ⟨hx,h₁⟩ := hj.mpr ⟨h j,h₂⟩
    exact ⟨hx, fun i => if hi : i = j then hi.symm ▸ h₁ else (eq hx i hi).mpr (h i)⟩

theorem parallelogram (D : Data 1) {M : ℝ → Vec 1} (hb : D.b 0 = 1) (v e : ℝ)
    (he : |e| = 1) (hf : ∀ x, |x| ≤ D.t+1 → M x 0 = v*x+e*(D.z x-D.z (-x))) :
    CenteredBox (D.K M) :=
  D.strip_box 0 e he (fun _ => v) hb (by intro i h; exact (h (Subsingleton.elim ..)).elim)
    hf (by intro x hx i h; exact (h (Subsingleton.elim ..)).elim)

end Data

end Fibers.BendCenter
