-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.InfiniteBoxAxis
public import Fibers.Blocks

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.InfiniteBox
open MeasureTheory Real
variable {n : ℕ}

open Parallel

def packed (n : ℕ) (g : ℝ → ℝ) (z : Vec (n+1)) := g |head z| * rho n (rest z)

theorem packed_integral (n : ℕ) {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0)) :
    (∫ z, packed n g z) = 2 * ∫ t in Ioi (0:ℝ), g t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have he : (packed n g ∘ e.symm) = fun p : ℝ × Vec n => g |p.1| * rho n p.2 := by
    ext p
    simp [e, packed, MeasurableEquiv.piFinSuccAbove_symm_apply,
      head]
  rw [← hmp.integral_comp' (packed n g)]
  change (∫ p, (packed n g ∘ e.symm) p) = _
  rw [he]
  have hprod := integral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => g |x|) (rho n)
  rw [rho_mass, mul_one] at hprod
  refine hprod.trans ?_
  have h := (BlocksLaw.reflect (L := .infinite) (g := g)
    (by rw [show Length.infinite.axis = Ici (0:ℝ) from rfl, integrableOn_Ici_iff_integrableOn_Ioi]; exact hi)).2
  simpa [Length.axis, Length.tail, abs_nonneg, integral_Ici_eq_integral_Ioi] using h

def prod (n : ℕ) (V : ℝ → ℝ) :=
  productDensity .infinite V (fun _ => 1) (ones n) (fun _ => rho 1) (slots n)

theorem prod_eq (n : ℕ) (V : ℝ → ℝ) :
    prod n V = normalize (packed n (fun t => exp (-V t))) := by
  unfold prod productDensity
  apply congrArg normalize
  ext z
  have hp : |z 0| ∈ Length.infinite.axis := abs_nonneg _
  have he := factors (z := rest z) (w := fun _ => (1:ℝ)) (fun _ => one_pos)
  simp only [slots_none, hp, ite_true, slots_some, packed, head, Pi.one_apply]
  have he' : (∏ i : Fin n, rho 1 (fun _ => z i.succ / 1)) = rho n (rest z) := by
    change (∏ i, rho 1 (fun _ => rest z i / 1)) = _
    rw [he]
    by_cases h : ∀ i, |rest z i| ≤ 1
    · rw [ite_eq_left h, rho, indicator_of_mem (show rest z ∈ cube n from h)]
    rw [ite_eq_right h, rho, indicator_of_notMem (show rest z ∉ cube n from h)]
  rw [he']

theorem straight_eq (n : ℕ) (V : ℝ → ℝ) :
    straight n V = prod n V := by
  rw [prod_eq]
  let g := packed n (fun t => exp (-V t))
  have he : (movingSet .infinite (fun _ => (1 : Vec n)) 0).indicator
      (fun z => exp (-V |head z|)) = fun z => (2:ℝ)^n * g z := by
    ext z
    have hm : z ∈ movingSet .infinite (fun _ => (1 : Vec n)) 0 ↔ rest z ∈ cube n := by
      simp [movingSet, Length.axis, Length.tail, abs_nonneg, cube]
    by_cases hz : rest z ∈ cube n
    · simp only [g, packed, rho, indicator_of_mem hz, indicator_of_mem (hm.mpr hz)]
      field_simp
    simp [g, packed, rho, hz, mt hm.mp hz]
  unfold straight movingDensity weighted normalize
  rw [he, integral_const_mul]
  ext
  exact mul_div_mul_left _ _ (by positivity)

theorem unit_packed (n : ℕ) (z : Vec (n+1)) :
    uniform (cube (n+1)) z = packed n unit z / 2 := by
  have he : z ∈ cube (n+1) ↔ |head z| ≤ 1 ∧ rest z ∈ cube n := by
    simp [cube, Fin.forall_fin_succ, head, rest]
  rw [uniform, Sums.cube_volume, packed, unit, rho]
  by_cases h : |head z| ≤ 1 <;> by_cases k : rest z ∈ cube n <;>
    simp [indicator, he, h, k, pow_succ]
  ring

namespace UnitRay
variable {V : ℝ → ℝ} (h : UnitRay V)
include h

theorem density (n : ℕ) (z : Vec (n+1)) :
    straight n V z = packed n (fun t => exp (-V t)) z / 2 := by
  rw [straight_eq, prod_eq, normalize, packed_integral n h.integrable, h.norm, mul_one]

theorem tv (n : ℕ) :
    totalVariation (straight n V) (uniform (cube (n+1))) =
    (∫ t in Ioi (0:ℝ), |diff V t|) / 2 := by
  have he (z : Vec (n+1)) : |straight n V z - uniform (cube (n+1)) z| =
      packed n (fun t => |diff V t|) z / 2 := by
    rw [h.density, unit_packed, packed, packed, packed, ← sub_div, ← sub_mul,
      abs_div, abs_mul, abs_of_nonneg ((rho_law n).nonneg _), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rfl
  simp only [totalVariation, he]
  rw [integral_div, packed_integral n h.diff_int.abs]
  ring

theorem distance_le (n : ℕ) : distance (straight n V) ≤ exp 1 * energy V := by
  have hb : CenteredBox (cube (n+1)) :=
    ⟨LinearEquiv.refl ℝ _, (Set.image_id _).symm⟩
  have hu : distance (straight n V) ≤ totalVariation (straight n V) (uniform (cube (n+1))) := by
    unfold distance
    refine csInf_le ?_ ?_
    swap
    · exact ⟨cube (n+1), hb, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨K,_,rfl⟩
    exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  rw [h.tv] at hu
  linarith only [hu,h.axis_bound]

end UnitRay
end Fibers.InfiniteBox
