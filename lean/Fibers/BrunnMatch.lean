-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BrunnMesh

@[expose] public section
noncomputable section
open MeasureTheory Set LogConcaveEntropy278
open scoped Classical Pointwise ENNReal

namespace Fibers.Volume

variable {n : ℕ} {A B : Set (Vec n)}

namespace Brunn

variable {L : Vec n →L[ℝ] ℝ} {m : ℝ} {f g : ℝ → ℝ}

def halfSum (A B : Set (Vec n)) : Set (Vec n) :=
  (1/2 : ℝ) • A + (1/2 : ℝ) • B

lemma body_half (hA : Body A) (hB : Body B) : Body (halfSum A B) := by
  refine ⟨(hA.1.smul _).add (hB.1.smul _), (hA.2.1.smul _).add (hB.2.1.smul _), ?_⟩
  unfold halfSum
  apply Set.Nonempty.mono subset_interior_add
  rw [interior_smul₀ (by norm_num : (1/2 : ℝ) ≠ 0),
    interior_smul₀ (by norm_num : (1/2 : ℝ) ≠ 0)]
  exact hA.2.2.smul_set.add hB.2.2.smul_set

lemma cut_half (hn : 0 < n) (hA : Body A) (hB : Body B) {u v : ℝ}
    (hu : 0 < root (cut A L u)) (hv : 0 < root (cut B L v)) :
    (1/2) * root (cut A L u) + (1/2) * root (cut B L v) ≤
      root (cut (halfSum A B) L ((u+v)/2)) := by
  apply subset_weighted hn (compact_cut hA.1 L u) (compact_cut hB.1 L v)
    (compact_cut (body_half hA hB).1 L _) hu hv (by norm_num) (by norm_num)
  rintro _ ⟨_, ⟨x, ⟨hx, (hxu : L x ≤ u)⟩, rfl⟩, _, ⟨y, ⟨hy, (hyv : L y ≤ v)⟩, rfl⟩, rfl⟩
  refine ⟨⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
  change L ((1/2 : ℝ) • x + (1/2 : ℝ) • y) ≤ (u+v)/2
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

lemma real_half (hn : 0 < n) (hA : Body A) (hB : Body B) {u v : ℝ}
    (hu : 0 < volume.real (cut A L u))
    (he : volume.real (cut A L u) = volume.real (cut B L v)) :
    volume.real (cut A L u) ≤ volume.real (cut (halfSum A B) L ((u+v)/2)) := by
  have hi := cut_half hn hA hB (root_pos hu) (root_pos (he ▸ hu : 0 < volume.real (cut B L v)))
  have hr : root (cut B L v) = root (cut A L u) := by unfold root; rw [he]
  rw [hr] at hi
  apply (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
    (by positivity : 0 < (n : ℝ)⁻¹)).mp
  change root (cut A L u) ≤ root (cut (halfSum A B) L ((u+v)/2))
  linarith

/-- The complementary halves have equal volumes too. Their two lower bounds
exhaust the volume of the entire midpoint body, so each bound is exact. -/
lemma exact_half (hn : 0 < n) (hL : L ≠ 0) (hA : Body A) (hB : Body B)
    (hab : volume.real A = volume.real B)
    (hc : volume.real (halfSum A B) = volume.real A) {u v : ℝ}
    (hu : root (cut A L u) ∈ Ioo 0 (root A))
    (he : root (cut A L u) = root (cut B L v)) :
    root (cut (halfSum A B) L ((u+v)/2)) = root (cut A L u) := by
  have hp : 0 < volume.real (cut A L u) := by
    rw [← root_pow hn]
    exact pow_pos hu.1 _
  have hlt : volume.real (cut A L u) < volume.real A :=
    (Real.rpow_lt_rpow_iff measureReal_nonneg measureReal_nonneg
      (by positivity : 0 < (n : ℝ)⁻¹)).mp hu.2
  have he' : volume.real (cut A L u) = volume.real (cut B L v) := by
    rw [← root_pow hn, ← root_pow hn (cut B L v), he]
  have ha := cut_split hA.1 hL u
  have hb := cut_split hB.1 hL v
  have hmid := cut_split (body_half hA hB).1 hL ((u+v)/2)
  have hlo := real_half hn hA hB hp he'
  have hhi := real_half (L := -L) (u := -u) (v := -v) hn hA hB
    (by linarith) (by linarith)
  rw [show (-u + -v)/2 = -((u+v)/2) by ring] at hhi
  have hv : volume.real (cut (halfSum A B) L ((u+v)/2)) = volume.real (cut A L u) :=
    by linarith
  unfold root
  rw [hv]

lemma matched_of_equal (hn : 0 < n) (hL : L ≠ 0) (hf : Quantile A L m f)
    (hg : Quantile B L m g) (hab : volume.real A = volume.real B)
    (hc : volume.real (halfSum A B) = volume.real A) : Matched m f g := by
  intro s hs t ht r hr hst
  have hC := body_half hf.body hg.body
  have htot : root (halfSum A B) = m := by rw [← hf.total]; unfold root; rw [hc]
  have he : root (cut (halfSum A B) L ((f r + g r)/2)) = r := by
    rw [exact_half hn hL hf.body hg.body hab hc (by rw [hf.level r hr, hf.total]; exact hr)
      (by rw [hf.level r hr, hg.level r hr]), hf.level r hr]
  have hi := cut_half (L := L) (u := f s) (v := g t) hn hf.body hg.body
    (by rw [hf.level s hs]; exact hs.1) (by rw [hg.level t ht]; exact ht.1)
  rw [hf.level s hs, hg.level t ht] at hi
  have hlow : r ≤ root (cut (halfSum A B) L ((f s + g t)/2)) := by linarith
  by_contra! h
  have hlt : (f s + g t)/2 < (f r + g r)/2 := by linarith
  have hhigh := (root_cut_mono hC.1 L hlt.le).trans_eq he
  have hval : root (cut (halfSum A B) L ((f s + g t)/2)) ∈ Ioo 0 (root (halfSum A B)) :=
    ⟨hr.1.trans_le hlow, hhigh.trans_lt (hr.2.trans_eq htot.symm)⟩
  exact (cut_strict hn hC hval hlt).not_ge (he.trans_le hlow)

end Brunn
end Fibers.Volume
