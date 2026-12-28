-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.ScaleLaw
public import Fibers.Slack
public import Fibers.MovingLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Fibers.Stability

variable {n : ℕ} {b θ : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n}

private theorem extend_concavity {g : ℝ → ℝ} (hg : ContinuousOn g (Ico 0 b))
    (hc : ConcaveOn ℝ (Ico 0 b ∩ Ioi 0) g) : ConcaveOn ℝ (Ico 0 b) g := by
  refine ⟨convex_Ico _ _,?_⟩
  intro x hx y hy a c ha hc' he
  let z := a • x + c • y
  have hz : z ∈ Ico 0 b := (convex_Ico _ _ : Convex ℝ (Ico 0 b)) hx hy ha hc' he
  have hw {w : ℝ} (h : w ∈ Ico 0 b) : ∀ᶠ u in 𝓝[>] (0:ℝ), w+u ∈ Ico 0 b ∩ Ioi 0 := by
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (sub_pos.mpr h.2))] with u hu hu'
    have hp : 0 < w+u := add_pos_of_nonneg_of_pos h.1 hu
    exact ⟨⟨hp.le,by linarith [show u < b-w from hu']⟩,hp⟩
  have ht {w : ℝ} (h : w ∈ Ico 0 b) :
      Tendsto (fun u => g (w+u)) (𝓝[>] (0:ℝ)) (𝓝 (g w)) := by
    apply (hg w h).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(hw h).mono fun _ hu => hu.1⟩
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := w)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  refine le_of_tendsto_of_tendsto ((ht hx).const_smul a |>.add ((ht hy).const_smul c)) (ht hz) ?_
  filter_upwards [hw hx,hw hy] with u hu hv
  have hs := hc.2 hu hv ha hc' he
  change a • g (x+u) + c • g (y+u) ≤ g (z+u)
  rw [show z+u = a • (x+u) + c • (y+u) by
    unfold z; simp only [smul_eq_mul]; linear_combination -u*he]
  exact hs

theorem curvature_of_control (p : HalfProfile b V (fun i t => f t i))
    (h : Compatible (.finite b) f m) (ht : Controlled θ (.finite b) f m) :
    Curvature b θ (fun i t => f t i) (fun i t => m t i) := by
  have h0 (i) : m 0 i = 0 := by
    have he := congrFun (h.1 0 (by rw [abs_zero]; exact ⟨le_rfl,p.len⟩)) i
    simp only [neg_zero,Pi.neg_apply] at he
    linarith
  have hf (i) : ContinuousOn (fun t => f t i) (Ico 0 b) :=
    by
      have hd := Fibers.convex_ac (L := .finite b) (p.conc i).neg
        (fun _ hx _ hy hxy => neg_le_neg (p.anti i hx hy hxy))
      simpa only [neg_neg,Length.axis,Length.tail] using hd.neg.continuousOn
  have hm (i) : ContinuousOn (fun t => m t i) (Ico 0 b) := by
    have hc := (h.2 i).1
    rw [MovingLaw.axis_eq] at hc
    have hc' := hc.continuousOn_interior
    rw [isOpen_Ioo.interior_eq] at hc'
    refine ((hc'.mono (show Ico 0 b ⊆ Ioo (-b) b from
      fun _ hx => ⟨(neg_lt_zero.mpr p.len).trans_le hx.1,hx.2⟩)).sub (hf i)).congr ?_
    intro t hx
    simp [abs_of_nonneg hx.1]
  exact Curvature.of_concavity h0
    (fun i => extend_concavity ((continuousOn_const.mul (hf i)).add (hm i)) (ht i).1)
    (fun i => extend_concavity ((continuousOn_const.mul (hf i)).sub (hm i)) (ht i).2)

theorem extremal_iff (p : HalfProfile b V (fun i t => f t i))
    (h : Compatible (.finite b) f m) :
    Extremal b V (fun i t => f t i) (fun i t => m t i) ↔
      Shape (.finite b) V f (fun _ => 1) ∧
      ∃ v : Vec n, ∀ x : ℝ, |x| ∈ (Length.finite b).axis → m x = x • v := by
  constructor
  · rintro ⟨hv,hm,hf⟩
    choose v he using hm
    refine ⟨⟨b,rfl,fun t ht => (hv t ht).trans p.zero.symm,?_⟩,v,?_⟩
    · rcases hf with hc | ⟨j,hj,hr⟩
      · exact Or.inl fun x hx i => hc i x hx
      · refine Or.inr ⟨j,rfl,?_⟩
        intro x hx i
        by_cases hi : i = j
        · subst i; simpa using hj x hx
        · rw [ite_eq_right hi]; exact hr i hi x hx
    · intro x hx
      funext i
      have ht : m |x| i = v i * |x| := he i |x| hx
      rcases le_total 0 x with ht' | ht'
      · rw [abs_of_nonneg ht'] at ht
        simpa [mul_comm] using ht
      · rw [abs_of_nonpos ht',h.1 x hx,Pi.neg_apply] at ht
        simp only [Pi.smul_apply,smul_eq_mul]
        linarith
  · rintro ⟨⟨c,he,hv,hf⟩,v,hm⟩
    cases he
    refine ⟨fun x hx => (hv x hx).trans p.zero,?_,?_⟩
    · intro i
      refine ⟨v i,fun x hx => ?_⟩
      change m x i = v i * x
      rw [hm x (by rw [abs_of_nonneg hx.1];exact hx),Pi.smul_apply,smul_eq_mul,mul_comm]
    · rcases hf with hc | ⟨j,_,hj⟩
      · exact Or.inl fun i x hx => hc x hx i
      · exact Or.inr ⟨j,fun x hx => by simpa using hj x hx j,
          fun i hi x hx => by simpa [hi] using hj x hx i⟩

def CenterResult (θ : ℝ) (L : Length) (V : ℝ → ℝ) (f m : ℝ → Vec n) : Prop :=
  let Z := movingDensity L V f m
  let Z₀ := movingDensity L V f 0
  FiniteLaw Z ∧ FiniteLaw Z₀ ∧
  (Controlled θ L f m → G Z₀ / 2 ≤ G Z ∧
    (G Z = 0 ↔ Shape L V f (fun _ => 1) ∧ ∃ v : Vec n, ∀ x : ℝ, |x| ∈ L.axis → m x = x • v))

theorem normalized_center :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {n : ℕ} {b : ℝ} {V : ℝ → ℝ} {f m : ℝ → Vec n},
    0 < n → HalfProfile b V (fun i t => f t i) → Compatible (.finite b) f m →
      CenterResult θ (.finite b) V f m := by
  obtain ⟨θ,hθ,he⟩ := Slack.stability
  refine ⟨θ,hθ.1,?_⟩
  intro n b V f m hn p hc
  obtain ⟨hZ,hZ₀,hg,hg₀⟩ := MovingLaw.bridge p hc hn
  refine ⟨hZ,hZ₀,fun ht => ?_⟩
  obtain ⟨_,hhalf,hr⟩ := he hn p (curvature_of_control p hc ht)
  unfold movingDensity
  rw [hg,hg₀]
  exact ⟨hhalf,hr.trans (extremal_iff p hc)⟩

end Fibers.Stability
