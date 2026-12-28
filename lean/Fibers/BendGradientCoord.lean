-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendGradientEnd

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary.Gradient
open BendCenter MeasureTheory
variable {n : ℕ}

variable (d : Data n) (i : Fin n)

def restDens (z : ℝ) := ∏ k ∈ Finset.univ.erase i, (1-d.b k*z)
def rho (z : ℝ) := -z * restDens d i z
def integrate (r f : ℝ → ℝ) := ∫ z in (0:ℝ)..1, f z * r z

@[fun_prop] theorem rest_cont : Continuous (restDens d i) := by unfold restDens; fun_prop
@[fun_prop] theorem rho_cont : Continuous (rho d i) := by unfold rho; fun_prop
@[fun_prop] theorem dens_cont (b : Vec n) : Continuous (dens b) := by unfold dens; fun_prop

theorem factor_density (z : ℝ) : d.h₀ z = (1-d.b i*z)*restDens d i z :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem update_density (v z : ℝ) :
    dens (Function.update d.b i v) z = d.h₀ z + (v-d.b i)*rho d i z := by
  have e : (∏ j ∈ Finset.univ.erase i, (1-Function.update d.b i v j*z)) =
      restDens d i z := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [dens, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, e,
    factor_density d i, rho]
  ring

theorem tail_update (f : ℝ → ℝ) (hf : Continuous f) :
    HasDerivAt (fun v => tail (Function.update d.b i v) 1 f) (integrate (rho d i) f) (d.b i) := by
  have e : (fun v => tail (Function.update d.b i v) 1 f) =
      fun v => tail d.b 1 f + (v-d.b i)*integrate (rho d i) f := by
    ext v
    have he (z) : f z * dens (Function.update d.b i v) z =
        f z * dens d.b z + (v-d.b i)*(f z * rho d i z) := by
      rw [update_density]
      change f z * (d.h₀ z + _) = f z * d.h₀ z + _
      ring
    simp only [tail, integrate, he]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  rw [e]
  simpa using ((((hasDerivAt_id' (d.b i)).sub_const (d.b i)).mul_const
    (integrate (rho d i) f)).const_add (tail d.b 1 f))

theorem integrate_width {r : ℝ → ℝ} (hr : Continuous r) (b : ℝ) :
    integrate r (fun z => (1-b*z)^2) =
      integrate r (fun _ => 1) - 2*b*integrate r (fun z => z) + b^2*integrate r (fun z => z^2) := by
  have e (z) : (1-b*z)^2*r z = r z - 2*b*(z*r z) + b^2*(z^2*r z) := by ring
  simp only [integrate, e, one_mul]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem base_s : tail d.b 1 (fun z => z) = d.p*d.S := by
  rw [Data.S, d.p_avg]
  simpa [tail, dens, Data.h₀] using (d.raw_z (fun _ => 1) continuous_const).symm

def dcSlope (k : Fin n) :=
  integrate (rho d i) (fun z => (1-d.b k*z)^2)
    - 2*d.p*(d.S-d.b k*d.T)*(Pi.single i (1:ℝ) : Vec n) k

theorem width_deriv (k : Fin n) :
    HasDerivAt (fun v => d.t + tail (Function.update d.b i v) 1
      (fun z => (1-Function.update d.b i v k*z)^2)) (dcSlope d i k) (d.b i) := by
  have hb := hasDerivAt_pi.mp (hasDerivAt_update d.b i (d.b i)) k
  have hp := tail_update d i (fun _ => 1) continuous_const
  have hs := tail_update d i (fun z => z) continuous_id
  have hl := tail_update d i (fun z => z^2) (by fun_prop)
  have h := ((hp.sub ((hb.const_mul 2).mul hs)).add ((hb.pow 2).mul hl)).const_add d.t
  have hw (v : ℝ) : tail (Function.update d.b i v) 1 (fun z => (1-Function.update d.b i v k*z)^2) =
      tail (Function.update d.b i v) 1 (fun _ => 1) -
        2*Function.update d.b i v k*tail (Function.update d.b i v) 1 (fun z => z) +
        Function.update d.b i v k ^2*tail (Function.update d.b i v) 1 (fun z => z^2) :=
    integrate_width (dens_cont _) _
  simp_rw [hw]
  convert h using 1
  simp only [Pi.pow_apply, Function.update_eq_self, base_s, base_l,
    dcSlope, integrate_width (rho_cont d i), Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

def slopeChange :=
  changeValue d (integrate (rho d i) (fun _ => 1))
    (integrate (rho d i) (fun z => (d.t+z)^2)) (integrate (rho d i) (fun z => (d.t+z)*z))
    (integrate (rho d i) (fun z => z^2)) (dcSlope d i) (Pi.single i 1)

theorem path_deriv_coord :
    HasDerivAt (fun v => path d.t (Function.update d.b i v) 1) (slopeChange d i) (d.b i) := by
  apply value_deriv d (c := fun v k => d.t + tail (Function.update d.b i v) 1
      (fun z => (1-Function.update d.b i v k*z)^2)) (b := Function.update d.b i)
    ((tail_update d i (fun _ => 1) continuous_const).const_add _)
    ((tail_update d i (fun z => (d.t+z)^2) (by fun_prop)).const_add _)
    (tail_update d i (fun z => (d.t+z)*z) (by fun_prop))
    (tail_update d i (fun z => z^2) (by fun_prop))
    (width_deriv d i) (hasDerivAt_pi.mp (hasDerivAt_update d.b i (d.b i)))
  all_goals simp only [Function.update_eq_self, base_p, base_j, base_u, base_l, base_c]
  exact fun _ => trivial

theorem coord_deriv : deriv (coord d i) (d.b i) = slopeChange d i := by
  apply transfer (d.hb i) uniqueDiffOn_Icc_zero_one
    ((coord_smooth d i).differentiableAt (by norm_num)) (path_deriv_coord d i)
  intro v hv
  let e : Data n := ⟨d.t, Function.update d.b i v, d.ht, by
    intro k
    by_cases h : k = i
    · simpa [h] using hv
    simpa [h] using d.hb k⟩
  exact (path_one e).symm

end Fibers.BendVary.Gradient
