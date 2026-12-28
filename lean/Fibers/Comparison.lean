-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Regularity
public import Fibers.Spectral

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Matrix Matrix.Norms.Operator
namespace Fibers
open Global

theorem Global.RayAC.congr_ray {f g : ℝ → ℝ} (hf : RayAC f 0)
    (h : ∀ t, 0 ≤ t → f t = g t) : RayAC g 0 := by
  intro b hb
  apply (hf b hb).congr
  rw [uIcc_of_le hb]
  exact fun t ht => h _ ht.1

namespace Tail
variable {d : ℕ} (p : Tail d)

/-- A real time curve of conditional expectations with the usual tail equations. -/
structure Regular : Prop where
  clock : RayAC p.x 0
  scale : RayAC p.z 0
  scale_pos : ∀ t, 0 ≤ t → 0 < p.z t
  first : RayAC p.Et 0
  second : RayAC p.Et2 0
  potential : RayAC p.V 0
  avg : RayAC p.EV 0
  density : RayAC p.logh 0
  A : MatrixAC p.A
  M : MatrixAC p.M
  apos : ∀ t, 0 ≤ t → (p.A t).PosDef
  mpos : ∀ t, 0 ≤ t → (p.M t).PosDef
  upper : ∀ t, 0 ≤ t → (p.M t - p.A t).PosSemidef
  lower : ∀ t, 0 ≤ t → (2 • p.A t - p.M t).PosSemidef
  gap : ∀ t, 0 ≤ t → Real.log (p.M t).det ≤ 2*p.logh t + 2*p.V t
  meanGap : ∀ t, 0 ≤ t → Real.log (p.M t).det ≤ 2*p.logh t + 2*p.EV t
  r : ∀ t, 0 ≤ t → (p.Et t-p.x t)/p.z t ≤ 1
  q : ∀ t, 0 ≤ t → (p.Et2 t-2*p.x t*p.Et t+p.x t^2)/p.z t^2 ≤ 2
  motion : ∀ᵐ t, 0 ≤ t → ∃ V, p.Velocity t V ∧ V.IsSymm ∧
    (((p.M t)⁻¹ * V)^2).trace / 4 ≤ p.a t * (1-p.a t)

variable {p} {δ : ℝ → Vec d} {T : ℝ → Mat d}
variable (h : p.Regular)
include h

theorem Regular.frames : ∃ (T : ℝ → Mat d) (δ : ℝ → Vec d),
    ∀ t, 0 ≤ t → p.Frame t (δ t) (T t) := by
  have step (t : ℝ) : ∃ (B : Mat d) (v : Vec d), 0 ≤ t → p.Frame t v B := by
    by_cases ht : 0 ≤ t
    · obtain ⟨B,v,hM,hA,hv⟩ := Spectral.exists_congruence
        (h.apos t ht) (h.mpos t ht) (h.upper t ht) (h.lower t ht)
      exact ⟨B,v,fun _ => ⟨hv,hM,hA⟩⟩
    exact ⟨0,0,fun h' => (ht h').elim⟩
  choose B v hb using step
  exact ⟨B,v,hb⟩

theorem Regular.squares (fr : ∀ t, 0 ≤ t → p.Frame t (δ t) (T t)) (α : ℝ → Vec d) :
    RayAC (p.path δ α).σ 0 := by
  have hc := (h.A.inv (fun t ht => (h.apos t ht).det_pos)).mul h.M
  refine (((hc.mul hc).trace.sub ((RayAC.const 2).mul hc.trace)).add
    (RayAC.const (d:ℝ))).congr_ray ?_
  intro t ht
  have hf := fr t ht
  have hp := Spectral.trace_pow_relative hf.normM hf.normA (fun i => (hf.interval i).1) 2
  have he := Spectral.eta_eq_trace hf.normM hf.normA (fun i => (hf.interval i).1)
  have hsum : (∑ i, (1 + δ t i)^2) = d + 2 * (∑ i, δ t i) + ∑ i, δ t i^2 := by
    simp_rw [show ∀ x : ℝ, (1+x)^2 = 1 + 2*x + x^2 by intro x; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [pow_two, hsum] at hp
  simp only [Path.σ, path]
  linarith only [hp,he]

theorem Regular.normalized (fr : ∀ t, 0 ≤ t → p.Frame t (δ t) (T t)) :
    ∃ α, (p.path δ α).Regular := by
  let α := fun t => Spectral.alpha (T t) (deriv p.M t)
  have ha := fun t ht => (h.apos t ht).det_pos
  have hm := fun t ht => (h.mpos t ht).det_pos
  have hXi : RayAC (p.path δ α).Xi 0 :=
    (h.A.Xi h.M ha hm).congr_ray (fun t ht => (fr t ht).Xi.symm)
  have hl : RayAC p.logP 0 := (((RayAC.const 2).mul h.density).add
    ((RayAC.const 2).mul h.avg)).sub (h.A.det.log ha)
  have hD : RayAC (p.path δ α).D 0 := (((RayAC.const 2).mul h.density).add
    ((RayAC.const 2).mul h.potential)).sub (h.M.det.log hm)
  refine ⟨α, (h.first.sub h.clock).div h.scale h.scale_pos, ?_, h.avg, hXi,
    (hXi.add hl).congr_ray (fun t ht => (fr t ht).sum.symm), hD.continuousOn,
    (h.squares fr α).continuousOn, fun t ht => ⟨h.r t ht,h.q t ht⟩, ?_,
    fun t ht => (fr t ht).interval, ?_⟩
  · simp only [path, sq]
    exact ((h.second.sub (((RayAC.const 2).mul h.clock).mul h.first)).add
      (h.clock.mul h.clock)).div (h.scale.mul h.scale) (fun t ht => mul_pos
        (h.scale_pos t ht) (h.scale_pos t ht))
  · intro t ht
    simp only [path, Path.Dstar]
    constructor <;> linarith [h.gap t ht, h.meanGap t ht]
  · filter_upwards [h.motion, show ∀ᵐ t : ℝ, t ≠ 0 from volume.ae_ne 0] with t ht hn ht0
    obtain ⟨V,hv,hs,hle⟩ := ht ht0
    have he : α t = Spectral.alpha (T t) V := by simp only [α,hv.current.deriv]
    refine hv.motion ?_ (fr t ht0) (by rw [he]; intro i; rfl) ?_
    · filter_upwards [lt_mem_nhds (lt_of_le_of_ne ht0 (Ne.symm hn))] with u hu
      exact ⟨T u, fr u hu.le⟩
    · rw [he]
      exact (Spectral.sum_alpha_sq_le (fr t ht0).normM hs).trans hle

theorem Regular.comparison :
    3*((p.Et2 0-2*p.x 0*p.Et 0+p.x 0^2)/p.z 0^2) ≤ Real.exp (p.logP 0) := by
  obtain ⟨T,δ,fr⟩ := h.frames
  obtain ⟨α,ha⟩ := h.normalized fr
  exact (Path.comparison ha).trans_eq (fr 0 le_rfl).P

theorem Regular.rigidity
    (he : 3*((p.Et2 0-2*p.x 0*p.Et 0+p.x 0^2)/p.z 0^2) = Real.exp (p.logP 0)) :
    (∀ t, 0 ≤ t → p.V t = p.V 0 ∧ Real.log (p.M t).det = 2*p.logh t + 2*p.V t) ∧
    ((∀ t, 0 ≤ t → p.A t = p.M t) ∨
     (∀ t, 0 ≤ t → ∃ (B : Mat d) (i : Fin d), Bᵀ * p.M t * B = 1 ∧
       Bᵀ * p.A t * B = Matrix.diagonal (fun j => if j = i then 1/2 else 1))) := by
  obtain ⟨T,δ,fr⟩ := h.frames
  obtain ⟨α,ha⟩ := h.normalized fr
  obtain ⟨hd,hcases⟩ := Path.rigidity ha (he.trans (fr 0 le_rfl).P.symm)
  refine ⟨fun t ht => ⟨(hd t ht).2.2, (sub_eq_zero.mp (hd t ht).1).symm⟩, ?_⟩
  rcases hcases with h0 | h1
  · left
    intro t ht
    have hf := fr t ht
    have hA := hf.normA
    have h0t : ∀ i, δ t i = 0 := h0 t ht
    simp only [h0t, add_zero, inv_one, Matrix.diagonal_one] at hA
    have heq := Spectral.inv_of_normalization hf.normM
    have hinv : (p.A t)⁻¹ = (p.M t)⁻¹ := (Spectral.inv_of_normalization hA).trans heq.symm
    have ha := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.apos t ht).det_pos.ne')
    have hm := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.mpos t ht).det_pos.ne')
    rw [hinv] at ha
    calc
      p.A t = p.A t * ((p.M t)⁻¹ * p.M t) := by rw [hm, Matrix.mul_one]
      _ = p.M t := by rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
  · right
    intro t ht
    obtain ⟨i,hi,hj⟩ := h1 t ht
    refine ⟨T t,i,(fr t ht).normM,?_⟩
    rw [(fr t ht).normA]
    congr 1
    funext j
    change δ t i = 1 at hi
    change ∀ j, j ≠ i → δ t j = 0 at hj
    by_cases hj' : j = i
    · subst j
      norm_num [hi]
    · simp [hj',hj j hj']

end Tail
end Fibers
