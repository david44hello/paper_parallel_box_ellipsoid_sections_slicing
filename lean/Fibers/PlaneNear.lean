-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.LocalImport
public import CubeLocal.Proofs.Overlap

@[expose] public section
noncomputable section

open MeasureTheory Set Real LogConcaveEntropy278
namespace Fibers.Plane
open Sums

variable {n : ℕ} {K L : Set (Vec n)}

theorem ref_eq (n : ℕ) : Fibers.cube n = CubeLocal.cube n := by
  ext x
  simp only [Fibers.cube, CubeLocal.cube, mem_ofPred_eq, mem_Icc, Pi.le_def, abs_le, forall_and]

theorem dist_eq (f : Vec n → ℝ) : distance f = CubeLocal.distCube f := by
  unfold distance CubeLocal.distCube iInf
  congr 1
  ext t
  constructor
  · rintro ⟨S, ⟨A, rfl⟩, rfl⟩
    rw [ref_eq]
    exact ⟨A, rfl⟩
  · rintro ⟨A,rfl⟩
    exact ⟨A '' CubeLocal.cube n, ⟨A,by rw [ref_eq]⟩, rfl⟩

theorem uniform_eq (K : Set (Vec n)) : Fibers.uniform K = CubeLocal.unif K := rfl

theorem body_iff : CubeLocal.Body K ↔ Fibers.Body K ∧ Fibers.Symmetric K := by
  constructor
  · intro h
    exact ⟨⟨h.compact,h.convex,h.interiorNonempty⟩,fun x => ⟨h.symm x, fun hx =>
      by simpa using h.symm (-x) hx⟩⟩
  · exact fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,fun x => (h.2 x).mp⟩

theorem cov_eq (hs : Fibers.Symmetric K) :
    Affine.cov (Fibers.uniform K) = CubeLocal.cov (CubeLocal.unif K) := by
  simp only [Affine.cov,uniform_mean_zero hs,sub_zero]
  rfl

theorem gap_eq (hs : Fibers.Symmetric K) : G (Fibers.uniform K) = CubeLocal.gap (CubeLocal.unif K) := by
  rw [G, cov_eq hs, LogConcaveEntropy278.gap, Fintype.card_fin]
  rfl

theorem distance_nonneg (f : Vec n → ℝ) : 0 ≤ distance f := by
  rw [dist_eq]
  exact CubeLocal.distCube_nonneg _

theorem distance_le_one (hk : CubeLocal.Body K) : distance (Fibers.uniform K) ≤ 1 := by
  rw [dist_eq, uniform_eq]
  apply (CubeLocal.distCube_le _ (LinearEquiv.refl ℝ (Vec n))).trans
  rw [CubeLocal.tv_unif_overlap hk (CubeLocal.frame_cube _)]
  exact sub_le_self _ (div_nonneg (measureReal_nonneg) (le_max_of_le_left hk.vol_pos.le))

theorem triangle {f g h : Vec n → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    CubeLocal.tv f h ≤ CubeLocal.tv f g + CubeLocal.tv g h := by
  unfold CubeLocal.tv
  have hfg : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have hgh : Integrable (fun x => |g x - h x|) := (hg.sub hh).abs
  have hfh : Integrable (fun x => |f x - h x|) := (hf.sub hh).abs
  rw [← add_div, ← integral_add hfg hgh]
  exact div_le_div_of_nonneg_right (integral_mono hfh (hfg.add hgh)
      (fun x => abs_sub_le _ _ _)) (by norm_num)

theorem abs_distance_sub (hk : CubeLocal.Body K) (hl : CubeLocal.Body L) :
    |distance (Fibers.uniform K) - distance (Fibers.uniform L)| ≤
      CubeLocal.tv (CubeLocal.unif K) (CubeLocal.unif L) := by
  have bound {S T : Set (Vec n)} (hs : CubeLocal.Body S) (ht : CubeLocal.Body T) :
      CubeLocal.distCube (CubeLocal.unif S) - CubeLocal.distCube (CubeLocal.unif T) ≤
        CubeLocal.tv (CubeLocal.unif S) (CubeLocal.unif T) := by
    rw [sub_le_comm]
    refine le_ciInf fun A => ?_
    have h := triangle hs.evenLaw.integrable ht.evenLaw.integrable (CubeLocal.frame_cube A).evenLaw.integrable
    linarith only [h,CubeLocal.distCube_le (CubeLocal.unif S) A]
  have hcomm : CubeLocal.tv (CubeLocal.unif L) (CubeLocal.unif K) =
      CubeLocal.tv (CubeLocal.unif K) (CubeLocal.unif L) := by
    rw [CubeLocal.tv_unif_overlap hl hk,CubeLocal.tv_unif_overlap hk hl, inter_comm,max_comm]
  rw [dist_eq,dist_eq,uniform_eq,uniform_eq]
  exact abs_sub_le_iff.mpr ⟨bound hk hl,(bound hl hk).trans_eq hcomm⟩

abbrev Region := Set (Vec 2)
def D (K : Region) := distance (Fibers.uniform K)
def gapOf (K : Region) := G (Fibers.uniform K)

/-- The local estimate and exact equality criterion applied to dimension two. -/
theorem local_estimate :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1 ∧ ∀ K : Region, CubeLocal.Body K → D K < r →
      c * D K ≤ gapOf K ∧ (gapOf K = 0 ↔ CenteredBox K) := by
  obtain ⟨c,hc,h⟩ := CubeLocal.theorem_1_1
  let δ : ℝ := 1 / 16000000
  refine ⟨c,δ^2,hc,by norm_num [δ],by norm_num [δ],?_⟩
  intro K hk hd
  have hs := (body_iff.mp hk).2
  unfold D at hd
  rw [dist_eq,uniform_eq] at hd
  obtain ⟨A,ha⟩ := (CubeLocal.distCube_lt_iff _ _).mp hd
  have hm := CubeLocal.NearBM.bm_lt_of_tv_frame_lt_pow hk A (r := δ)
    (by norm_num [δ]) (by norm_num [δ]) ha
  obtain ⟨h1,_,heq⟩ := h 2 le_rfl K hk (hm.le.trans (by norm_num [δ,CubeLocal.radius]))
  unfold D gapOf
  rw [dist_eq,gap_eq hs,uniform_eq]
  refine ⟨h1,?_,?_⟩
  · intro hz
    have hp := (cov_uniform_pos hk.compact (body_volume_pos (body_iff.mp hk).1) hs).det_pos
    rw [cov_eq hs] at hp
    rw [CubeLocal.gap,hk.entropy] at hz
    have he : (CubeLocal.vol K)^2 = 12^2 * (CubeLocal.cov (CubeLocal.unif K)).det := by
      apply Real.log_injOn_pos (pow_pos hk.vol_pos _) (mul_pos (by norm_num) hp)
      rw [Real.log_mul (by norm_num) hp.ne',Real.log_pow,Real.log_pow]
      push_cast at hz ⊢
      linarith
    rw [CenteredBox,ref_eq]
    exact heq.mp he
  · intro hK
    rw [← gap_eq hs]
    exact G_centeredBox hK

end Fibers.Plane
