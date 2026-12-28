-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Fibers.Prerequisites

@[expose] public section

namespace Fibers.Shape

open scoped Matrix

theorem taper_nonneg {L t : ℝ} (hL : 0 < L) (ht : t ∈ Set.Ico 0 L) :
    0 ≤ 1 - t / L :=
  sub_nonneg.mpr ((div_le_one hL).mpr ht.2.le)

theorem eq_one_of_nonneg_sq_eq_one {x : ℝ}
    (hx : 0 ≤ x) (hsq : x ^ 2 = 1) : x = 1 := by
  apply (sq_eq_sq₀ hx (zero_le_one : (0 : ℝ) ≤ 1)).mp
  rw [one_pow, hsq]

section Congruence

variable {κ : Type*} [DecidableEq κ]

noncomputable def taperMatrix (e : κ) (L t : ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun i => if i = e then (1 - t / L) ^ 2 else 1)

variable [Fintype κ]

/-- The two matrix alternatives in the equality case of the profile theorem. -/
def ProfileCongruence (L : ℝ) (M : ℝ → Matrix κ κ ℝ) : Prop :=
  ∃ C : Matrix κ κ ℝ, IsUnit C ∧
    ((∃ A : Matrix κ κ ℝ,
        ∀ t ∈ Set.Ico 0 L, Cᵀ * M t * C = A) ∨
     (∃ e : κ,
        ∀ t ∈ Set.Ico 0 L, Cᵀ * M t * C = taperMatrix e L t))

/-- A difference of diagonal matrices has rank one precisely when exactly
one diagonal coordinate changes. -/
theorem diagonal_sub_rank_one_iff (a b : κ → ℝ) :
    (Matrix.diagonal a - Matrix.diagonal b).rank = 1 ↔
      ∃! i : κ, a i ≠ b i := by
  classical
  rw [Matrix.diagonal_sub, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.val, sub_ne_zero.mp p.property, ?_⟩
    intro i hi
    exact congrArg Subtype.val (hp ⟨i, sub_ne_zero.mpr hi⟩)
  · rintro ⟨k, hk, h⟩
    refine ⟨⟨k, sub_ne_zero.mpr hk⟩, ?_⟩
    intro p
    exact Subtype.ext (h p.val (sub_ne_zero.mp p.property))

/-- Normalization at zero makes the congruence orthogonal.
Every difference at distinct times has rank one, and the determinant
is the square of the linear width. -/
theorem rank_det_of_normalized_congruence
    {L : ℝ} {M : ℝ → Matrix κ κ ℝ}
    {C : Matrix κ κ ℝ} {e : κ}
    (hL : 0 < L)
    (hM0 : M 0 = 1)
    (h : ∀ t ∈ Set.Ico 0 L, Cᵀ * M t * C = taperMatrix e L t) :
    Cᵀ * C = 1 ∧
    (∀ s ∈ Set.Ico 0 L, ∀ t ∈ Set.Ico 0 L,
      s ≠ t → (M s - M t).rank = 1) ∧
    (∀ t ∈ Set.Ico 0 L, (M t).det = (1 - t / L) ^ 2) := by
  have hC : Cᵀ * C = 1 := by
    simpa only [hM0, Matrix.mul_one, taperMatrix, zero_div, sub_zero,
      one_pow, ite_self, Matrix.diagonal_one] using
      (h 0 ⟨le_rfl, hL⟩)
  have hprod : (Cᵀ).det * C.det = 1 := by
    rw [← Matrix.det_mul, hC, Matrix.det_one]
  have hne : (Cᵀ).det * C.det ≠ 0 := by
    rw [hprod]
    exact one_ne_zero
  obtain ⟨hCtne, hCne⟩ := mul_ne_zero_iff.mp hne
  refine ⟨hC, ?_, ?_⟩
  · intro s hs t ht hst
    have hdiff : (1 - s / L) ^ 2 ≠ (1 - t / L) ^ 2 := by
      intro he
      have he' :=
        (sq_eq_sq₀ (taper_nonneg hL hs) (taper_nonneg hL ht)).mp he
      exact hst ((div_left_inj₀ hL.ne').mp (sub_right_inj.mp he'))
    calc
      (M s - M t).rank = (Cᵀ * (M s - M t) * C).rank := by
        rw [Matrix.rank_mul_eq_left_of_det_ne_zero C _ hCne,
          Matrix.rank_mul_eq_right_of_det_ne_zero (Cᵀ) _ hCtne]
      _ = 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, h s hs, h t ht]
        unfold taperMatrix
        apply (diagonal_sub_rank_one_iff _ _).mpr
        refine ⟨e, ?_, ?_⟩
        · simpa using hdiff
        · intro i hi
          by_contra hie
          exact hi (by simp only [ite_eq_right hie])
  · intro t ht
    calc
      (M t).det = (Cᵀ * M t * C).det := by
        rw [Matrix.det_mul, Matrix.det_mul,
          mul_comm (Cᵀ).det (M t).det, mul_assoc, hprod, mul_one]
      _ = (1 - t / L) ^ 2 := by
        rw [h t ht, taperMatrix, Matrix.det_diagonal]
        exact Fintype.prod_ite_eq' e
          (fun _ : κ => (1 - t / L) ^ 2)

/-- In particular the deficit from the normalized initial matrix has rank one. -/
theorem deficit_rank_one_of_normalized_congruence
    {L : ℝ} {M : ℝ → Matrix κ κ ℝ}
    {C : Matrix κ κ ℝ} {e : κ}
    (hL : 0 < L)
    (hM0 : M 0 = 1)
    (h : ∀ t ∈ Set.Ico 0 L, Cᵀ * M t * C = taperMatrix e L t)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 L) :
    (1 - M t).rank = 1 := by
  obtain ⟨_, hrank, _⟩ :=
    rank_det_of_normalized_congruence hL hM0 h
  simpa only [hM0] using
    (hrank 0 ⟨le_rfl, hL⟩ t ⟨ht.1.le, ht.2⟩ ht.1.ne)

/-- Rank one for every pair of distinct times prevents the exceptional
coordinate from changing with time. This uses the fixed congruence and
requires no monotonicity hypothesis. -/
theorem fixed_diagonal_coordinate
    {S : Set ℝ} {u : ℝ → κ → ℝ} {r : ℝ}
    (h0 : (0 : ℝ) ∈ S)
    (hr : r ∈ S)
    (hr0 : r ≠ 0)
    (hrank : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (Matrix.diagonal (u s) - Matrix.diagonal (u t)).rank = 1) :
    ∃ a : κ, u r a ≠ u 0 a ∧
      ∀ b : κ, b ≠ a → ∀ t ∈ S, u t b = u 0 b := by
  have hunique (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S)
      (a b : κ) (ha : u s a ≠ u t a) (hb : u s b ≠ u t b) :
      a = b := by
    have hst : s ≠ t := by
      intro he
      exact ha (congrArg (fun x => u x a) he)
    obtain ⟨c, _, hc⟩ :=
      (diagonal_sub_rank_one_iff (u s) (u t)).mp
        (hrank s hs t ht hst)
    exact (hc a ha).trans (hc b hb).symm
  obtain ⟨a, ha, honly⟩ :=
    (diagonal_sub_rank_one_iff (u r) (u 0)).mp
      (hrank r hr 0 h0 hr0)
  refine ⟨a, ha, ?_⟩
  intro b hba t ht
  by_contra htb
  have hrb : u r b = u 0 b := by
    by_contra he
    exact hba (honly b he)
  have hta : u t a = u 0 a := by
    by_contra he
    exact hba (hunique t ht 0 h0 b a htb he)
  have hb : u t b ≠ u r b := by
    intro he
    exact htb (he.trans hrb)
  have ha' : u t a ≠ u r a := by
    intro he
    exact ha (he.symm.trans hta)
  exact hba (hunique t ht r hr b a hb ha')

end Congruence

section Blocks

variable {ι : Type*}

/-- A coordinate consists of a block index and a coordinate inside that block. -/
abbrev BlockCoord (d : ι → ℕ) :=
  Sigma (fun i => Fin (d i))

/-- The normalized equality alternatives for the widths in Theorem 4.1. -/
def BlockShape (d : ι → ℕ) (f : ι → ℝ → ℝ) (L : ℝ) : Prop :=
  (∀ i, ∀ t ∈ Set.Ico 0 L, f i t = 1) ∨
  (∃ j : ι, d j = 1 ∧
    (∀ t ∈ Set.Ico 0 L, f j t = 1 - t / L) ∧
    (∀ i, i ≠ j → ∀ t ∈ Set.Ico 0 L, f i t = 1))

variable [DecidableEq ι]

/-- The direct sum of the matrices fᵢ(t)² I_{dᵢ}. -/
noncomputable def blockMatrix (d : ι → ℕ) (f : ι → ℝ → ℝ)
    (t : ℝ) : Matrix (BlockCoord d) (BlockCoord d) ℝ :=
  Matrix.diagonal (fun a : BlockCoord d => f a.1 t ^ 2)

variable {d : ι → ℕ} {f : ι → ℝ → ℝ} {L : ℝ}

theorem blockMatrix_zero (hf0 : ∀ i, f i 0 = 1) :
    blockMatrix d f 0 = 1 := by
  simp only [blockMatrix, hf0, one_pow, Matrix.diagonal_one]

theorem block_entry_of_one {t : ℝ}
    (hm : blockMatrix d f t = 1) (a : BlockCoord d) :
    f a.1 t ^ 2 = 1 := by
  have he := congrArg
    (fun A : Matrix (BlockCoord d) (BlockCoord d) ℝ => A a a) hm
  simpa only [blockMatrix, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    using he

variable [Fintype ι]

/-- The algebraic classification from pairwise ranks and determinants.
The multiplicity of a changing diagonal entry forces its block to have
dimension one. -/
theorem diagonal_blocks_of_rank_det
    (hL : 0 < L)
    (hd : ∀ i, 0 < d i)
    (hf : ∀ i, ∀ t ∈ Set.Ico 0 L, 0 ≤ f i t)
    (hM0 : blockMatrix d f 0 = 1)
    (hrank : ∀ s ∈ Set.Ico 0 L, ∀ t ∈ Set.Ico 0 L,
      s ≠ t → (blockMatrix d f s - blockMatrix d f t).rank = 1)
    (hdet : ∀ t ∈ Set.Ico 0 L,
      (blockMatrix d f t).det = (1 - t / L) ^ 2) :
    ∃ j : ι, d j = 1 ∧
      (∀ t ∈ Set.Ico 0 L, f j t = 1 - t / L) ∧
      (∀ i, i ≠ j → ∀ t ∈ Set.Ico 0 L, f i t = 1) := by
  let u : ℝ → BlockCoord d → ℝ := fun t a => f a.1 t ^ 2
  have hmid : L / 2 ∈ Set.Ico 0 L :=
    ⟨(half_pos hL).le, half_lt_self hL⟩
  change ∀ s ∈ Set.Ico 0 L, ∀ t ∈ Set.Ico 0 L,
    s ≠ t → (Matrix.diagonal (u s) - Matrix.diagonal (u t)).rank = 1
    at hrank
  obtain ⟨⟨j, k⟩, hchange, hfixed⟩ :=
    fixed_diagonal_coordinate (S := Set.Ico 0 L) (u := u)
      ⟨le_rfl, hL⟩ hmid (half_pos hL).ne' hrank
  have hrest (a : BlockCoord d) (ha : a ≠ ⟨j, k⟩)
      (t : ℝ) (ht : t ∈ Set.Ico 0 L) : u t a = 1 :=
    (hfixed a ha t ht).trans (block_entry_of_one hM0 a)
  have hdim : d j = 1 := by
    rw [← Fintype.card_fin (d j), Fintype.card_eq_one_iff]
    refine ⟨k, ?_⟩
    intro l
    have he : (⟨j, l⟩ : BlockCoord d) = ⟨j, k⟩ := by
      by_contra hne
      exact hchange (hfixed ⟨j, l⟩ hne (L / 2) hmid)
    exact eq_of_heq (Sigma.mk.inj he).2
  refine ⟨j, hdim, ?_, ?_⟩
  · intro t ht
    have hprod : (∏ a, u t a) = u t ⟨j, k⟩ :=
      Finset.prod_eq_single_of_mem (f := u t)
        (⟨j, k⟩ : BlockCoord d) (Finset.mem_univ _)
        (fun a _ ha => hrest a ha t ht)
    have he := hdet t ht
    change (Matrix.diagonal (u t)).det = (1 - t / L) ^ 2 at he
    rw [Matrix.det_diagonal, hprod] at he
    exact (sq_eq_sq₀ (hf j t ht) (taper_nonneg hL ht)).mp he
  · intro i hi t ht
    let a : BlockCoord d := ⟨i, ⟨0, hd i⟩⟩
    have hne : a ≠ ⟨j, k⟩ := by
      intro he
      exact hi (congrArg (fun p : BlockCoord d => p.1) he)
    exact eq_one_of_nonneg_sq_eq_one (hf i t ht) (hrest a hne t ht)

/-- Both profile congruence alternatives imply the asserted block shape. -/
theorem diagonal_blocks_of_profile_congruence
    (hL : 0 < L)
    (hd : ∀ i, 0 < d i)
    (hf : ∀ i, ∀ t ∈ Set.Ico 0 L, 0 ≤ f i t)
    (hM0 : blockMatrix d f 0 = 1)
    (hcong : ProfileCongruence L (blockMatrix d f)) :
    BlockShape d f L := by
  unfold BlockShape
  rcases hcong with ⟨C, hC, hconst | hmodel⟩
  · left
    obtain ⟨A, hA⟩ := hconst
    intro i t ht
    have hm : blockMatrix d f t = 1 := by
      calc
        blockMatrix d f t = blockMatrix d f 0 := by
          apply ((Matrix.isUnit_transpose C).mpr hC).mul_left_cancel
          apply hC.mul_right_cancel
          exact (hA t ht).trans (hA 0 ⟨le_rfl, hL⟩).symm
        _ = 1 := hM0
    exact eq_one_of_nonneg_sq_eq_one (hf i t ht)
      (block_entry_of_one hm (⟨i, ⟨0, hd i⟩⟩ : BlockCoord d))
  · right
    obtain ⟨e, he⟩ := hmodel
    obtain ⟨_, hrank, hdet⟩ :=
      rank_det_of_normalized_congruence
        (M := blockMatrix d f) (C := C) (e := e) hL hM0 he
    exact diagonal_blocks_of_rank_det hL hd hf hM0 hrank hdet

/-- Equality implication in Theorem 4.1 from the equality conclusion of
the profile theorem. The real endpoint witnessing S = [0,L) records
finiteness of the interval. -/
theorem diagonal_blocks_equality
    {S : Set ℝ} {V : ℝ → ℝ}
    (hd : ∀ i, 0 < d i)
    (hf0 : ∀ i, f i 0 = 1)
    (hf : ∀ i, ∀ t ∈ S, 0 < f i t)
    (hprofile : ∃ L : ℝ, 0 < L ∧ S = Set.Ico 0 L ∧
      (∀ t ∈ S, V t = V 0) ∧
      ProfileCongruence L (blockMatrix d f)) :
    ∃ L : ℝ, 0 < L ∧ S = Set.Ico 0 L ∧
      (∀ t ∈ S, V t = V 0) ∧ BlockShape d f L := by
  obtain ⟨L, hL, hS, hV, hcong⟩ := hprofile
  subst S
  refine ⟨L, hL, rfl, hV, ?_⟩
  exact diagonal_blocks_of_profile_congruence hL hd
    (fun i t ht => (hf i t ht).le)
    (blockMatrix_zero (d := d) hf0) hcong

end Blocks

end Fibers.Shape
