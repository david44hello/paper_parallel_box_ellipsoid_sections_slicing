-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Prerequisites
public import Fibers.BendVaryMax

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace Fibers.BendVary
open BendCenter
variable {n : ℕ}

/-- All paths below use the smooth extension of log R, so the ordinary derivative
at a unit slope also gives the derivative from the left. -/
def coord (d : Data n) (i : Fin n) (v : ℝ) :=
  objective d.t (Function.update d.b i v)

def splitVec (d : Data n) (i j : Fin n) (x : ℝ) : Vec n :=
  fun k => if k = i then d.b k + x else if k = j then d.b k - x else d.b k

def split (d : Data n) (i j : Fin n) (x : ℝ) :=
  objective d.t (splitVec d i j x)

def endpoint (d : Data n) (L : ℝ) :=
  objective (d.t/L) (fun i => L*d.b i)

theorem coord_smooth (d : Data n) (i : Fin n) :
    ContDiffAt ℝ 2 (coord d i) (d.b i) := by
  let p := fun x => (d.t, Function.update d.b i x)
  have hp : ContDiffAt ℝ 2 p (d.b i) := by
    apply ContDiffAt.prodMk contDiffAt_const
    apply contDiffAt_pi.mpr
    intro j
    by_cases h : j = i
    · simp [h]; fun_prop
    simp [h]; fun_prop
  have he : p (d.b i) = (d.t, d.b) := by simp [p]
  have h := objective_contDiffAt d
  rw [← he] at h
  exact h.comp _ hp

@[simp] theorem split_zero (d : Data n) (i j : Fin n) : splitVec d i j 0 = d.b := by
  ext k
  simp [splitVec]

theorem split_smooth (d : Data n) (i j : Fin n) : ContDiffAt ℝ 2 (split d i j) 0 := by
  let p := fun x => (d.t, splitVec d i j x)
  have hp : ContDiffAt ℝ 2 p 0 := by
    apply ContDiffAt.prodMk contDiffAt_const
    apply contDiffAt_pi.mpr
    intro k
    unfold splitVec
    split_ifs <;> fun_prop
  have he : p 0 = (d.t, d.b) := by simp [p]
  have h := objective_contDiffAt d
  rw [← he] at h
  exact h.comp _ hp

theorem endpoint_smooth (d : Data n) : ContDiffAt ℝ 2 (endpoint d) 1 := by
  let p := fun L : ℝ => (d.t/L, fun i => L*d.b i)
  have hp : ContDiffAt ℝ 2 p 1 := by unfold p; fun_prop (disch := norm_num)
  have he : p 1 = (d.t, d.b) := by simp [p]
  have h := objective_contDiffAt d
  rw [← he] at h
  exact h.comp _ hp

/-- A positive second derivative makes the first derivative positive just to
the right, contradicting the mean value theorem at a local maximum. -/
theorem second_nonpos {f : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f a)
    (hf : ContDiffAt ℝ 2 f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! h
  have hd : ContDiffAt ℝ 1 (deriv f) a := hf.derivWithin (by norm_num)
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hd.differentiableAt one_ne_zero).hasDerivAt).2
  have he : ∀ᶠ x in 𝓝[>] a, f x ≤ f a ∧ DifferentiableAt ℝ f x ∧ 0 < deriv f x := by
    have he₁ : ∀ᶠ x in 𝓝 a, f x ≤ f a := hm
    filter_upwards [he₁.filter_mono nhdsWithin_le_nhds,
      (hf.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds,
      hs.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with x h₁ h₂ h₃ hx
    refine ⟨h₁, h₂.differentiableAt (by norm_num), ?_⟩
    change 0 < slope (deriv f) a x at h₃
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero] at h₃
    simpa using (lt_div_iff₀ (sub_pos.mpr (show a < x from hx))).mp h₃
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨c, hac, hcb⟩ := exists_between (show a < b from hb)
  have hdiff : DifferentiableOn ℝ f (Icc a c) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    rcases hx.1.eq_or_lt with rfl|hx'
    · exact hf.differentiableAt (by norm_num)
    exact (hsub ⟨hx', hx.2.trans_lt hcb⟩).2.1
  obtain ⟨x, hx, hxe⟩ := exists_deriv_eq_slope f hac hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  have hp := (hsub ⟨hx.1, hx.2.trans hcb⟩).2.2
  rw [hxe] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsub ⟨hac,hcb⟩).1)
    (sub_nonneg.mpr hac.le))

variable {d : Data n}

theorem max_bound (hm : Maximizes d) (t : ℝ) (b : Vec n) (ht : 0 ≤ t)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) : objective t b ≤ objective d.t d.b := by
  let e : Data n := ⟨t,b,ht,hb⟩
  change objective e.t e.b ≤ _
  rw [objective_eq, objective_eq]
  exact Real.log_le_log (R_pos e) (hm e)

theorem coord_max (hm : Maximizes d) (i : Fin n) : IsMaxOn (coord d i) (Icc 0 1) (d.b i) := by
  intro v hv
  change coord d i v ≤ coord d i (d.b i)
  simp only [coord, Function.update_eq_self]
  apply max_bound hm _ _ d.ht
  intro j
  by_cases he : j = i
  · simpa [he] using hv
  simpa [he] using d.hb j

theorem coord_stationary (hm : Maximizes d) {i : Fin n} (hi : Interior d i) :
    HasDerivAt (coord d i) 0 (d.b i) := by
  have hm' : IsLocalMax (coord d i) (d.b i) :=
    (coord_max hm i).isLocalMax (Icc_mem_nhds hi.1 hi.2)
  exact hm'.deriv_eq_zero ▸ ((coord_smooth d i).differentiableAt (by norm_num)).hasDerivAt

theorem coord_unit (hm : Maximizes d) {i : Fin n} (hi : d.b i = 1) :
    0 ≤ deriv (coord d i) 1 := by
  have hd := coord_smooth d i
  have h := coord_max hm i
  rw [hi] at hd h
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hd.differentiableAt (by norm_num)).hasDerivAt).1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with x hx hx'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h (show x ∈ Icc (0:ℝ) 1 from
    ⟨le_of_lt hx', le_of_lt hx⟩))) (sub_nonpos.mpr (le_of_lt hx))

theorem endpoint_stationary (hm : Maximizes d) (hb : ∀ i, Interior d i) :
    HasDerivAt (endpoint d) 0 1 := by
  have he : ∀ᶠ L : ℝ in 𝓝 1, ∀ i, L*d.b i ∈ Icc (0:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    have h : ContinuousAt (fun L : ℝ => L*d.b i) 1 := by fun_prop
    exact h.eventually (Icc_mem_nhds (by simpa using (hb i).1) (by simpa using (hb i).2))
  have hmax : IsLocalMax (endpoint d) 1 := by
    filter_upwards [he, Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with L hL hp
    change endpoint d L ≤ endpoint d 1
    simp only [endpoint, div_one, one_mul]
    exact max_bound hm _ _ (div_nonneg d.ht (le_of_lt hp)) hL
  exact hmax.deriv_eq_zero ▸ ((endpoint_smooth d).differentiableAt (by norm_num)).hasDerivAt

theorem split_max (hm : Maximizes d) {i j : Fin n} (hi : Interior d i) (hj : Interior d j) :
    IsLocalMax (split d i j) 0 := by
  have hp : ∀ᶠ x : ℝ in 𝓝 0, d.b i+x ∈ Icc (0:ℝ) 1 :=
    (show ContinuousAt (fun x => d.b i+x) 0 by fun_prop).eventually
      (Icc_mem_nhds (by simpa using hi.1) (by simpa using hi.2))
  have hn : ∀ᶠ x : ℝ in 𝓝 0, d.b j-x ∈ Icc (0:ℝ) 1 :=
    (show ContinuousAt (fun x => d.b j-x) 0 by fun_prop).eventually
      (Icc_mem_nhds (by simpa using hj.1) (by simpa using hj.2))
  filter_upwards [hp,hn] with x hx hy
  change split d i j x ≤ split d i j 0
  rw [split, split, split_zero]
  apply max_bound hm _ _ d.ht
  intro k
  by_cases hki : k = i
  · simpa [splitVec,hki] using hx
  by_cases hkj : k = j
  · subst k
    simpa [splitVec,hki] using hy
  simpa [splitVec,hki,hkj] using d.hb k

theorem split_nonpos (hm : Maximizes d) {i j : Fin n} (hi : Interior d i) (hj : Interior d j) :
    deriv (deriv (split d i j)) 0 ≤ 0 :=
  second_nonpos (split_max hm hi hj) (split_smooth d i j)

end Fibers.BendVary
