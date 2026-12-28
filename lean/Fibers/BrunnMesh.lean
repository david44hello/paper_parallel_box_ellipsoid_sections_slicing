-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.BrunnCuts

@[expose] public section
noncomputable section
open MeasureTheory Set LogConcaveEntropy278
open scoped Classical Pointwise ENNReal

namespace Fibers.Volume

variable {n : ℕ} {A B : Set (Vec n)}

namespace Brunn

variable {L : Vec n →L[ℝ] ℝ} {m : ℝ} {f g : ℝ → ℝ}

/-- The parameter is the nth root of the mass below the cut. -/
structure Quantile (A : Set (Vec n)) (L : Vec n →L[ℝ] ℝ) (m : ℝ) (f : ℝ → ℝ) : Prop where
  body : Body A
  total : root A = m
  level : ∀ r ∈ Ioo 0 m, root (cut A L (f r)) = r

lemma quantile_exists (hn : 0 < n) (hA : Body A) (hL : L ≠ 0) (hm : root A = m) :
    ∃ f, Quantile A L m f := by
  subst m
  have hex : ∀ r ∈ Ioo 0 (root A), ∃ t, root (cut A L t) = r :=
    fun _ hr => exists_cut hn hA hL hr
  choose! f hf using hex
  exact ⟨f, hA, rfl, hf⟩

lemma Quantile.mono (hf : Quantile A L m f) : MonotoneOn f (Ioo 0 m) := by
  intro r hr s hs h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_contra! hlt
  have hle := root_cut_mono hf.body.1 L hlt.le
  dsimp only at hle
  rw [hf.level r hr, hf.level s hs] at hle
  exact h.not_ge hle

lemma Quantile.right (hg : Quantile B L m g) (hn : 0 < n)
    {y u : ℝ} (hy : y ∈ Ioo 0 m) (hu : g y < u) :
    ∃ z ∈ Ioo 0 m, y < z ∧ g z < u := by
  have hy' : root (cut B L (g y)) ∈ Ioo 0 (root B) := by
    rw [hg.level y hy, hg.total]
    exact hy
  have hi := cut_strict hn hg.body hy' hu
  rw [hg.level y hy] at hi
  obtain ⟨z, hyz, hz⟩ := exists_between hi
  have hzm : z ∈ Ioo 0 m :=
    ⟨hy.1.trans hyz, hz.trans_le
      ((root_mono hg.body.1 (cut_subset B L u)).trans_eq hg.total)⟩
  refine ⟨z, hzm, hyz, ?_⟩
  by_contra! h
  exact hz.not_ge ((root_cut_mono hg.body.1 L h).trans_eq (hg.level z hzm))

/-- At a common level, pairing the two quantiles minimizes the sum among all
pairs of levels with the same arithmetic mean. -/
def Matched (m : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo 0 m, ∀ t ∈ Ioo 0 m, ∀ r ∈ Ioo 0 m, s + t = r + r →
    f r + g r ≤ f s + g t

lemma Matched.symm (H : Matched m f g) : Matched m g f := by
  intro s hs t ht r hr h
  rw [add_comm (g r), add_comm (g s)]
  exact H t ht s hs r hr ((add_comm _ _).trans h)

/-- The midpoint inequality bounds each increment of f by the *next*
increment of g. Add these bounds along equally spaced points. -/
lemma Matched.telescope (H : Matched m f g) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (k : ℕ) (hk : x + k * h + h < m) :
    f (x + k * h) - f x ≤ g (x + k * h + h) - g (x + h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hk ⊢
    have hpos : 0 < x + k * h := by positivity
    have hstep := H (x + k * h) ⟨hpos, by linarith⟩
      (x + k * h + h + h) ⟨by positivity, hk⟩
      (x + k * h + h) ⟨by positivity, by linarith⟩ (by ring)
    linarith only [hstep, ih (by linarith)]

/-- If the desired comparison failed, it would still fail after moving
the right endpoint of g a little to the right. Choose a mesh finer than
this allowance and use the telescoped inequality. -/
lemma Matched.incr_le (H : Matched m f g) (hn : 0 < n) (hg : Quantile B L m g)
    {x y : ℝ} (hx : x ∈ Ioo 0 m) (hy : y ∈ Ioo 0 m) (hxy : x < y) :
    f y - f x ≤ g y - g x := by
  by_contra! h
  obtain ⟨z, hz, hyz, hg'⟩ :=
    hg.right hn hy (show g y < f y - f x + g x by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((y - x) / (z - y))
  have hk' : 0 < (k : ℝ) := (div_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz)).trans hk
  let d := (y - x) / k
  have hd : 0 < d := div_pos (sub_pos.mpr hxy) hk'
  have he : x + k * d = y := by
    unfold d
    rw [mul_div_cancel₀ _ hk'.ne']
    ring
  have hdz : y + d < z := by
    have : d < z - y := by
      rw [show d = (y - x) / k from rfl, div_lt_iff₀ hk', mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr hyz)).mp hk
    linarith
  have ht := H.telescope hx.1 hd k (by rw [he]; exact hdz.trans hz.2)
  rw [he] at ht
  have h₁ := hg.mono hx (show x + d ∈ Ioo 0 m from ⟨by linarith [hx.1], by linarith [hz.2]⟩)
    (by linarith)
  have h₂ := hg.mono (show y + d ∈ Ioo 0 m from ⟨by linarith [hy.1], hdz.trans hz.2⟩)
    hz hdz.le
  linarith only [ht, h₁, h₂, hg']

lemma Matched.shift (H : Matched m f g) (hn : 0 < n)
    (hf : Quantile A L m f) (hg : Quantile B L m g) :
    ∃ c : ℝ, ∀ r ∈ Ioo 0 m, g r = f r + c := by
  have hm : 0 < m := hf.total ▸ root_pos (body_pos hf.body)
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hm
  have he {x y : ℝ} (hx : x ∈ Ioo 0 m) (hy : y ∈ Ioo 0 m) (hxy : x < y) :
      f y - f x = g y - g x :=
    (H.incr_le hn hg hx hy hxy).antisymm (H.symm.incr_le hn hf hx hy hxy)
  refine ⟨g s - f s, fun r hr => ?_⟩
  rcases lt_trichotomy s r with h | rfl | h
  · linarith [he hs hr h]
  · ring
  · linarith [he hr hs h]

end Brunn
end Fibers.Volume
