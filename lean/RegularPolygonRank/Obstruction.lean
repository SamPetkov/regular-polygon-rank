/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RegularPolygonRank.SlackMatrix
import RegularPolygonRank.UpperBound

/-!
# Exact Lower-Bound Obstructions and Degeneration Persistence

This file formalizes the exact algebraic and combinatorial lower-bound obstructions used
throughout the paper and its zero-float verifiers:

1. **Support-covering obstruction (`SUPPORT_VIOL`)**: every strictly positive cell `M i j > 0`
   must be covered by at least one shared factor index `k ∈ A i ∩ B j`.
2. **Fooling-set lower bound**: any fooling set `F` of size `|F|` forces `|F| ≤ nonnegRank M`.
   Combined with `UpperBound`, this yields exact values `rank₊(S_3) = 3`, `rank₊(S_4) = 4`,
   `rank₊(S_5) = 5`, and universal lower bounds `3 ≤ rank₊(S_n)` (`n ≥ 3`),
   `4 ≤ rank₊(S_n)` (`n ≥ 4`).
3. **2-Singleton determinant inequality (`DET_VIOL`)**: if two cells `(i₁, j₁)` and `(i₂, j₂)`
   are both `k`-singletons (`A i₁ ∩ B j₁ ⊆ {k}` and `A i₂ ∩ B j₂ ⊆ {k}`), then every
   nonnegative factorization respecting `(A, B)` satisfies
   `M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0`.
4. **Degeneration persistence**: the same nonpositive determinant inequality persists for any
   matrix `M` obtained as an entrywise limit of matrices `M_s` admitting factorizations
   respecting `(A, B)`, certifying the limiting-pair refutation logic for `n ≤ L`.
5. **Soundness of short-arc CEGAR and dropped-vertex fixed-row pruning**.
-/

namespace RegularPolygonRank

/-! ### 1. Support-covering obstruction (`SUPPORT_VIOL`) -/

/-- If `(W, H)` is a nonnegative factorization of `M` respecting `(A, B)` and `M i j > 0`,
then `A i` and `B j` share at least one factor index `k`. -/
theorem support_inter_nonempty_of_pos {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {W : Fin m → Fin r → ℝ} {H : Fin r → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    (hfac : FactorizationRespectsSupport M W H A B)
    {i : Fin m} {j : Fin n} (hpos : 0 < M i j) :
    ∃ k : Fin r, A i k ∧ B j k := by
  rcases hfac with ⟨hW, hH, hWH, hA, hB⟩
  by_contra hno
  push Not at hno
  have hzero : (∑ k : Fin r, W i k * H k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hw : W i k = 0
    · simp [hw]
    · have hw_pos : 0 < W i k := lt_of_le_of_ne (hW i k) (Ne.symm hw)
      have ha : A i k := hA i k hw_pos
      have hnb : ¬ B j k := hno k ha
      have hh : H k j = 0 := by
        by_contra hne
        exact hnb (hB k j (lt_of_le_of_ne (hH k j) (Ne.symm hne)))
      simp [hh]
  rw [hWH i j] at hzero
  linarith

/-- If `(W, H)` is a nonnegative factorization of `M` and `M i j = 0`, then no factor `k` can
be simultaneously positive in row `i` and column `j`. -/
theorem support_disjoint_of_zero {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {W : Fin m → Fin r → ℝ} {H : Fin r → Fin n → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (hH : ∀ k j, 0 ≤ H k j)
    (hWH : ∀ i j, (∑ k : Fin r, W i k * H k j) = M i j)
    {i : Fin m} {j : Fin n} (hzero : M i j = 0) (k : Fin r) :
    W i k = 0 ∨ H k j = 0 := by
  have hle : W i k * H k j ≤ ∑ k' : Fin r, W i k' * H k' j :=
    Finset.single_le_sum (fun k' _ => mul_nonneg (hW i k') (hH k' j)) (Finset.mem_univ k)
  rw [hWH i j, hzero] at hle
  have hnn : 0 ≤ W i k * H k j := mul_nonneg (hW i k) (hH k j)
  have hprod : W i k * H k j = 0 := le_antisymm hle hnn
  exact mul_eq_zero.mp hprod

/-- Contrapositive support obstruction (`SUPPORT_VIOL`): if `M i j > 0` yet `A i ∩ B j = ∅`,
then no nonnegative factorization of `M` can respect `(A, B)`. -/
theorem no_factorization_of_support_viol {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    {i : Fin m} {j : Fin n} (hpos : 0 < M i j) (hdisj : ∀ k : Fin r, ¬ (A i k ∧ B j k)) :
    ¬ ∃ (W : Fin m → Fin r → ℝ) (H : Fin r → Fin n → ℝ),
        FactorizationRespectsSupport M W H A B := by
  rintro ⟨W, H, hfac⟩
  obtain ⟨k, hk⟩ := support_inter_nonempty_of_pos hfac hpos
  exact hdisj k hk

/-- Specialization of `SUPPORT_VIOL` to the regular `n`-gon slack matrix `S_n` (`n ≥ 3`). -/
theorem no_slack_factorization_of_support_viol {n r : ℕ} (hn : 3 ≤ n)
    {A B : Fin n → Fin r → Prop}
    {i j : Fin n} (hne1 : j.val ≠ i.val) (hne2 : j.val ≠ (i.val + 1) % n)
    (hdisj : ∀ k : Fin r, ¬ (A i k ∧ B j k)) :
    ¬ ∃ (W : Fin n → Fin r → ℝ) (H : Fin r → Fin n → ℝ),
        FactorizationRespectsSupport (slackMatrix n) W H A B :=
  no_factorization_of_support_viol ((slackMatrix_pos_iff hn i j).mpr ⟨hne1, hne2⟩) hdisj

/-! ### 2. Fooling-set lower bound and exact small-`n` ranks -/

/-- A fooling set of `M` is a finite set `F` of positive cells whose pairwise cross-entries
each contain at least one zero. -/
def IsFoolingSet {m n : ℕ} (M : Fin m → Fin n → ℝ) (F : Finset (Fin m × Fin n)) : Prop :=
  (∀ p ∈ F, 0 < M p.1 p.2) ∧
  (∀ p ∈ F, ∀ q ∈ F, p ≠ q → M p.1 q.2 = 0 ∨ M q.1 p.2 = 0)

/-- Any nonnegative factorization of `M` has inner dimension at least the size of any
fooling set `F`. -/
theorem fooling_set_le_of_hasNonnegFactorization {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {F : Finset (Fin m × Fin n)} (hF : IsFoolingSet M F)
    (hfac : HasNonnegFactorization M r) : F.card ≤ r := by
  by_cases hEmpty : F = ∅
  · subst hEmpty
    simp
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    rcases hfac with ⟨W, H, hW, hH, hWH⟩
    have hspec : FactorizationRespectsSupport M W H (fun i k => 0 < W i k) (fun j k => 0 < H k j) :=
      ⟨hW, hH, hWH, fun _ _ h => h, fun _ _ h => h⟩
    have hex : ∀ p ∈ F, ∃ k : Fin r, 0 < W p.1 k ∧ 0 < H k p.2 :=
      fun p hp => support_inter_nonempty_of_pos hspec (hF.1 p hp)
    obtain ⟨p₀, hp₀⟩ := hne
    let k₀ : Fin r := Classical.choose (hex p₀ hp₀)
    let f : Fin m × Fin n → Fin r := fun p =>
      if hp : p ∈ F then Classical.choose (hex p hp) else k₀
    have hf_inj : Set.InjOn f ↑F := by
      intro p hp q hq hfpq
      have hp' : p ∈ F := Finset.mem_coe.mp hp
      have hq' : q ∈ F := Finset.mem_coe.mp hq
      have hpk : 0 < W p.1 (f p) ∧ 0 < H (f p) p.2 := by
        simpa only [f, dif_pos hp'] using Classical.choose_spec (hex p hp')
      have hqk : 0 < W q.1 (f q) ∧ 0 < H (f q) q.2 := by
        simpa only [f, dif_pos hq'] using Classical.choose_spec (hex q hq')
      by_contra hpq
      have hzero := hF.2 p hp' q hq' hpq
      rw [hfpq] at hpk
      rcases hzero with hz | hz
      · have hor := support_disjoint_of_zero hW hH hWH hz (f q)
        rcases hor with hw0 | hh0 <;> linarith [hpk.1, hqk.2]
      · have hor := support_disjoint_of_zero hW hH hWH hz (f q)
        rcases hor with hw0 | hh0 <;> linarith [hqk.1, hpk.2]
    have hcard_img : (F.image f).card = F.card := Finset.card_image_of_injOn hf_inj
    have hle : (F.image f).card ≤ (Finset.univ : Finset (Fin r)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [hcard_img, Finset.card_univ, Fintype.card_fin] at hle
    exact hle

/-- Fooling-set lower bound on `nonnegRank M` for any entrywise nonnegative matrix `M`. -/
theorem fooling_set_lower_bound {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) {F : Finset (Fin m × Fin n)} (hF : IsFoolingSet M F) :
    F.card ≤ nonnegRank M :=
  fooling_set_le_of_hasNonnegFactorization hF (hasNonnegFactorization_nonnegRank hM)

/-- Every regular `n`-gon (`n ≥ 3`) satisfies `3 ≤ rank₊(S_n)`. -/
theorem three_le_nonnegRank_slackMatrix {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ nonnegRank (slackMatrix n) := by
  let g : Fin 3 → Fin n × Fin n := fun idx =>
    if idx.val = 0 then (⟨0, by omega⟩, ⟨2, by omega⟩)
    else if idx.val = 1 then (⟨1, by omega⟩, ⟨0, by omega⟩)
    else (⟨2, by omega⟩, ⟨1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hfst := congrArg (fun p => p.1.val) hab
    apply Fin.ext
    dsimp only [g] at hfst
    split_ifs at hfst <;> (dsimp only at hfst; omega)
  let F : Finset (Fin n × Fin n) := Finset.univ.image g
  have hcard : F.card = 3 := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hF : IsFoolingSet (slackMatrix n) F := by
    constructor
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      have ha_lt := a.isLt
      rw [slackMatrix_pos_iff hn]
      dsimp only [g]
      split_ifs <;> dsimp only
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]; omega
      · by_cases h3 : n = 3
        · subst h3; omega
        · rw [Nat.mod_eq_of_lt (by omega : 2 + 1 < n)]; omega
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have hab : a.val ≠ b.val := fun h => hpq (congrArg g (Fin.ext h))
      have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      have h01 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · left; rw [slackMatrix_eq_zero_iff hn]; left; dsimp only [g]; rw [ha, hb]; simp
      · left; rw [slackMatrix_eq_zero_iff hn]; right; dsimp only [g]; rw [ha, hb]; simp [h01]
      · right; rw [slackMatrix_eq_zero_iff hn]; left; dsimp only [g]; rw [ha, hb]; simp
      · exact absurd (ha.trans hb.symm) hab
      · left; rw [slackMatrix_eq_zero_iff hn]; left; dsimp only [g]; rw [ha, hb]; simp
      · right; rw [slackMatrix_eq_zero_iff hn]; right; dsimp only [g]; rw [ha, hb]; simp [h01]
      · right; rw [slackMatrix_eq_zero_iff hn]; left; dsimp only [g]; rw [ha, hb]; simp
      · exact absurd (ha.trans hb.symm) hab
  have hle := fooling_set_lower_bound (slackMatrix_nonneg (by omega)) hF
  omega

/-- Every regular `n`-gon (`n ≥ 4`) satisfies `4 ≤ rank₊(S_n)`. -/
theorem four_le_nonnegRank_slackMatrix {n : ℕ} (hn : 4 ≤ n) :
    4 ≤ nonnegRank (slackMatrix n) := by
  let g : Fin 4 → Fin n × Fin n := fun idx =>
    if idx.val = 0 then (⟨0, by omega⟩, ⟨2, by omega⟩)
    else if idx.val = 1 then (⟨1, by omega⟩, ⟨3, by omega⟩)
    else if idx.val = 2 then (⟨2, by omega⟩, ⟨0, by omega⟩)
    else (⟨n - 1, by omega⟩, ⟨1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hfst := congrArg (fun p => p.1.val) hab
    apply Fin.ext
    dsimp only [g] at hfst
    split_ifs at hfst <;> (dsimp only at hfst; omega)
  let F : Finset (Fin n × Fin n) := Finset.univ.image g
  have hcard : F.card = 4 := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hF : IsFoolingSet (slackMatrix n) F := by
    constructor
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      have ha_lt := a.isLt
      rw [slackMatrix_pos_iff (by omega)]
      dsimp only [g]
      split_ifs <;> dsimp only
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 + 1 < n)]; omega
      · have hlast : (n - 1 + 1) % n = 0 := by
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [hlast]
        omega
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have hab : a.val ≠ b.val := fun h => hpq (congrArg g (Fin.ext h))
      have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
      have h01 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h12 : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
      have h23 : (2 + 1) % n = 3 := Nat.mod_eq_of_lt (by omega)
      have hlast : (n - 1 + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h12]
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; left; dsimp only [g]; rw [ha, hb]; simp
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h01]
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h12]
      · exact absurd (ha.trans hb.symm) hab
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h23]
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; left; dsimp only [g]; rw [ha, hb]; simp
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; left; dsimp only [g]; rw [ha, hb]; simp
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h23]
      · exact absurd (ha.trans hb.symm) hab
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [hlast]
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [h01]
      · right; rw [slackMatrix_eq_zero_iff (by omega)]; left; dsimp only [g]; rw [ha, hb]; simp
      · left; rw [slackMatrix_eq_zero_iff (by omega)]; right; dsimp only [g]; rw [ha, hb]; simp [hlast]
      · exact absurd (ha.trans hb.symm) hab
  have hle := fooling_set_lower_bound (slackMatrix_nonneg (by omega)) hF
  omega

/-- Exact nonnegative rank of the regular triangle: `rank₊(S_3) = 3`. -/
theorem nonnegRank_slackMatrix_3 : nonnegRank (slackMatrix 3) = 3 := by
  apply le_antisymm
  · have h := nonnegRank_slackMatrix_le_vgg (n := 3) (by omega)
    rwa [vggRank_of_le_four (by omega)] at h
  · exact three_le_nonnegRank_slackMatrix (by omega)

/-- Exact nonnegative rank of the regular square: `rank₊(S_4) = 4`. -/
theorem nonnegRank_slackMatrix_4 : nonnegRank (slackMatrix 4) = 4 := by
  apply le_antisymm
  · have h := nonnegRank_slackMatrix_le_vgg (n := 4) (by omega)
    rwa [vggRank_of_le_four (by omega)] at h
  · exact four_le_nonnegRank_slackMatrix (by omega)

/-- Exact nonnegative rank of the regular pentagon: `rank₊(S_5) = 5`. -/
theorem nonnegRank_slackMatrix_5 : nonnegRank (slackMatrix 5) = 5 := by
  apply le_antisymm
  · have h := nonnegRank_slackMatrix_le_vgg (n := 5) (by omega)
    rw [vggRank_of_gt_four (by omega), vggRank_of_le_four (by omega)] at h
    exact h
  · let g : Fin 5 → Fin 5 × Fin 5 := fun i => (i, ⟨(i.val + 2) % 5, by omega⟩)
    have hg_inj : Function.Injective g := fun _ _ hab => congrArg Prod.fst hab
    let F : Finset (Fin 5 × Fin 5) := Finset.univ.image g
    have hcard : F.card = 5 := by
      dsimp [F]
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hF : IsFoolingSet (slackMatrix 5) F := by
      constructor
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        have hi := i.isLt
        rw [slackMatrix_pos_iff (by omega)]
        dsimp [g]
        omega
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        have hi := i.isLt
        have hj := j.isLt
        have hij : i.val ≠ j.val := fun h => hpq (congrArg g (Fin.ext h))
        rw [slackMatrix_eq_zero_iff (by omega), slackMatrix_eq_zero_iff (by omega)]
        dsimp [g]
        omega
    have hle := fooling_set_lower_bound (slackMatrix_nonneg (by omega)) hF
    omega

/-! ### 3. The 2-Singleton Determinant Obstruction (`DET_VIOL`) -/

/-- Core 2-singleton determinant inequality: if `(W, H)` is a nonnegative factorization of `M`
and both `(i₁, j₁)` and `(i₂, j₂)` receive nonzero contributions only from a single factor `k`,
then `M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0`. -/
theorem singleton_det_le_zero {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {W : Fin m → Fin r → ℝ} {H : Fin r → Fin n → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (hH : ∀ k j, 0 ≤ H k j)
    (hWH : ∀ i j, (∑ k : Fin r, W i k * H k j) = M i j)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, k' ≠ k → W i₁ k' * H k' j₁ = 0)
    (h2 : ∀ k' : Fin r, k' ≠ k → W i₂ k' * H k' j₂ = 0) :
    M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0 := by
  have hM11 : M i₁ j₁ = W i₁ k * H k j₁ := by
    rw [← hWH i₁ j₁]
    exact Finset.sum_eq_single k (fun k' _ hk' => h1 k' hk')
      (fun hk => absurd (Finset.mem_univ k) hk)
  have hM22 : M i₂ j₂ = W i₂ k * H k j₂ := by
    rw [← hWH i₂ j₂]
    exact Finset.sum_eq_single k (fun k' _ hk' => h2 k' hk')
      (fun hk => absurd (Finset.mem_univ k) hk)
  have hM12 : W i₁ k * H k j₂ ≤ M i₁ j₂ := by
    rw [← hWH i₁ j₂]
    exact Finset.single_le_sum (fun k' _ => mul_nonneg (hW i₁ k') (hH k' j₂))
      (Finset.mem_univ k)
  have hM21 : W i₂ k * H k j₁ ≤ M i₂ j₁ := by
    rw [← hWH i₂ j₁]
    exact Finset.single_le_sum (fun k' _ => mul_nonneg (hW i₂ k') (hH k' j₁))
      (Finset.mem_univ k)
  have hnn12 : 0 ≤ W i₁ k * H k j₂ := mul_nonneg (hW i₁ k) (hH k j₂)
  have hnn21 : 0 ≤ W i₂ k * H k j₁ := mul_nonneg (hW i₂ k) (hH k j₁)
  have hprod : (W i₁ k * H k j₂) * (W i₂ k * H k j₁) ≤ M i₁ j₂ * M i₂ j₁ :=
    mul_le_mul hM12 hM21 hnn21 (le_trans hnn12 hM12)
  have heq : (W i₁ k * H k j₁) * (W i₂ k * H k j₂) =
      (W i₁ k * H k j₂) * (W i₂ k * H k j₁) := by ring
  rw [hM11, hM22, heq]
  linarith

/-- Support-pattern form of the 2-singleton determinant inequality: whenever `A i₁ ∩ B j₁ ⊆ {k}`
and `A i₂ ∩ B j₂ ⊆ {k}`, every nonnegative factorization of `M` respecting `(A, B)` satisfies
`M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0`. -/
theorem singleton_det_le_zero_of_support {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {W : Fin m → Fin r → ℝ} {H : Fin r → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    (hfac : FactorizationRespectsSupport M W H A B)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, A i₁ k' ∧ B j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A i₂ k' ∧ B j₂ k' → k' = k) :
    M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0 := by
  rcases hfac with ⟨hW, hH, hWH, hA, hB⟩
  apply singleton_det_le_zero hW hH hWH (k := k)
  · intro k' hk'
    by_cases hw : W i₁ k' = 0
    · simp [hw]
    · by_cases hh : H k' j₁ = 0
      · simp [hh]
      · have hw_pos : 0 < W i₁ k' := lt_of_le_of_ne (hW i₁ k') (Ne.symm hw)
        have hh_pos : 0 < H k' j₁ := lt_of_le_of_ne (hH k' j₁) (Ne.symm hh)
        exact absurd (h1 k' ⟨hA i₁ k' hw_pos, hB k' j₁ hh_pos⟩) hk'
  · intro k' hk'
    by_cases hw : W i₂ k' = 0
    · simp [hw]
    · by_cases hh : H k' j₂ = 0
      · simp [hh]
      · have hw_pos : 0 < W i₂ k' := lt_of_le_of_ne (hW i₂ k') (Ne.symm hw)
        have hh_pos : 0 < H k' j₂ := lt_of_le_of_ne (hH k' j₂) (Ne.symm hh)
        exact absurd (h2 k' ⟨hA i₂ k' hw_pos, hB k' j₂ hh_pos⟩) hk'

/-! ### 4. Degeneration Persistence under Sequential Convergence -/

/-- Elementary `ε–N` sequential convergence in `ℝ`. -/
def SeqConverges (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : ℕ, N ≤ s → |a s - L| < ε

/-- Nonpositivity persists in the limit. -/
lemma seqConverges_le_zero {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ s : ℕ, a s ≤ 0) (hconv : SeqConverges a L) : L ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := hconv (L / 2) (by linarith)
  have h1 := hN N le_rfl
  have h2 := ha N
  rw [abs_lt] at h1
  linarith

/-- Sequential limit of a difference. -/
lemma seqConverges_sub {a b : ℕ → ℝ} {A B : ℝ}
    (ha : SeqConverges a A) (hb : SeqConverges b B) :
    SeqConverges (fun s => a s - b s) (A - B) := by
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (by linarith)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (by linarith)
  refine ⟨max Na Nb, fun s hs => ?_⟩
  have h1 := hNa s (le_trans (le_max_left Na Nb) hs)
  have h2 := hNb s (le_trans (le_max_right Na Nb) hs)
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- Sequential limit of a product. -/
lemma seqConverges_mul {a b : ℕ → ℝ} {A B : ℝ}
    (ha : SeqConverges a A) (hb : SeqConverges b B) :
    SeqConverges (fun s => a s * b s) (A * B) := by
  intro ε hε
  let M : ℝ := |A| + |B| + 2
  have hM_pos : 0 < M := by
    dsimp [M]
    linarith [abs_nonneg A, abs_nonneg B]
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · linarith
    · have hm : ε / (3 * M) * (3 * M) = ε := div_mul_cancel₀ _ (by linarith)
      nlinarith
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (3 * M) := min_le_right _ _
  have hδM : δ * (|A| + |B| + 1) < ε := by
    have hmul : δ * (3 * M) ≤ ε := by
      have hm : ε / (3 * M) * (3 * M) = ε := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hlt : |A| + |B| + 1 < 3 * M := by
      dsimp [M]
      linarith [abs_nonneg A, abs_nonneg B]
    nlinarith
  obtain ⟨Na, hNa⟩ := ha δ hδ_pos
  obtain ⟨Nb, hNb⟩ := hb δ hδ_pos
  refine ⟨max Na Nb, fun s hs => ?_⟩
  have h1 := hNa s (le_trans (le_max_left Na Nb) hs)
  have h2 := hNb s (le_trans (le_max_right Na Nb) hs)
  rw [abs_lt] at h1 h2
  set da : ℝ := a s - A
  set db : ℝ := b s - B
  have hdecomp : a s * b s - A * B = da * db + da * B + A * db := by
    dsimp [da, db]; ring
  have hdadb_hi : da * db ≤ δ := by
    by_cases hda : 0 ≤ da <;> nlinarith
  have hdadb_lo : -δ ≤ da * db := by
    by_cases hda : 0 ≤ da <;> nlinarith
  have hdaB_hi : da * B ≤ δ * |B| := by
    have hB1 : B ≤ |B| := le_abs_self B
    have hB2 : -|B| ≤ B := neg_abs_le B
    by_cases hB : 0 ≤ B <;> nlinarith
  have hdaB_lo : -(δ * |B|) ≤ da * B := by
    have hB1 : B ≤ |B| := le_abs_self B
    have hB2 : -|B| ≤ B := neg_abs_le B
    by_cases hB : 0 ≤ B <;> nlinarith
  have hAdb_hi : A * db ≤ δ * |A| := by
    have hA1 : A ≤ |A| := le_abs_self A
    have hA2 : -|A| ≤ A := neg_abs_le A
    by_cases hA : 0 ≤ A <;> nlinarith
  have hAdb_lo : -(δ * |A|) ≤ A * db := by
    have hA1 : A ≤ |A| := le_abs_self A
    have hA2 : -|A| ≤ A := neg_abs_le A
    by_cases hA : 0 ≤ A <;> nlinarith
  rw [hdecomp, abs_lt]
  constructor <;> linarith

/-- **Degeneration Persistence Theorem**: if `M` is the entrywise limit of a sequence of
matrices `M_s`, each admitting a nonnegative factorization respecting `(A, B)`, and both
`(i₁, j₁)` and `(i₂, j₂)` are `k`-singletons of `(A, B)`, then the `2 × 2` determinant
inequality `M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0` persists in the limit `M`. -/
theorem singleton_det_le_zero_of_limit {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {Mseq : ℕ → Fin m → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    (hseq : ∀ s : ℕ, ∃ W H, FactorizationRespectsSupport (Mseq s) W H A B)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, A i₁ k' ∧ B j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A i₂ k' ∧ B j₂ k' → k' = k)
    (hc11 : SeqConverges (fun s => Mseq s i₁ j₁) (M i₁ j₁))
    (hc22 : SeqConverges (fun s => Mseq s i₂ j₂) (M i₂ j₂))
    (hc12 : SeqConverges (fun s => Mseq s i₁ j₂) (M i₁ j₂))
    (hc21 : SeqConverges (fun s => Mseq s i₂ j₁) (M i₂ j₁)) :
    M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≤ 0 := by
  have hle : ∀ s : ℕ,
      Mseq s i₁ j₁ * Mseq s i₂ j₂ - Mseq s i₁ j₂ * Mseq s i₂ j₁ ≤ 0 := by
    intro s
    obtain ⟨W, H, hfac⟩ := hseq s
    exact singleton_det_le_zero_of_support hfac h1 h2
  have hconv :
      SeqConverges
        (fun s => Mseq s i₁ j₁ * Mseq s i₂ j₂ - Mseq s i₁ j₂ * Mseq s i₂ j₁)
        (M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) :=
    seqConverges_sub (seqConverges_mul hc11 hc22) (seqConverges_mul hc12 hc21)
  exact seqConverges_le_zero hle hconv

/-- Exact contrapositive (`DET_VIOL`): a single strictly positive `2 × 2` determinant on two
`k`-singletons rules out EVERY nonnegative factorization of `M` respecting `(A, B)`. -/
theorem no_factorization_of_singleton_det_pos {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, A i₁ k' ∧ B j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A i₂ k' ∧ B j₂ k' → k' = k)
    (hdet : 0 < M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) :
    ¬ ∃ (W : Fin m → Fin r → ℝ) (H : Fin r → Fin n → ℝ),
        FactorizationRespectsSupport M W H A B := by
  rintro ⟨W, H, hfac⟩
  have hle := singleton_det_le_zero_of_support hfac h1 h2
  linarith

/-- Limiting-degeneration contrapositive (`DET_VIOL` under degeneration): a strictly positive
`2 × 2` determinant on two `k`-singletons rules out EVERY sequence of factorizations
respecting `(A, B)` converging entrywise to `M`. -/
theorem no_limiting_factorization_of_singleton_det_pos {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, A i₁ k' ∧ B j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A i₂ k' ∧ B j₂ k' → k' = k)
    (hdet : 0 < M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) :
    ¬ ∃ Mseq : ℕ → Fin m → Fin n → ℝ,
        (∀ s : ℕ, ∃ W H, FactorizationRespectsSupport (Mseq s) W H A B) ∧
        (∀ i j, SeqConverges (fun s => Mseq s i j) (M i j)) := by
  rintro ⟨Mseq, hseq, hconv⟩
  have hle := singleton_det_le_zero_of_limit hseq h1 h2
    (hconv i₁ j₁) (hconv i₂ j₂) (hconv i₁ j₂) (hconv i₂ j₁)
  linarith

/-- Specialization of `DET_VIOL` (with degeneration persistence) to `S_n` via `slackDet`. -/
theorem no_slack_limiting_factorization_of_singleton_det_pos {n r : ℕ}
    {A B : Fin n → Fin r → Prop}
    {i₁ i₂ j₁ j₂ : Fin n} {k : Fin r}
    (h1 : ∀ k' : Fin r, A i₁ k' ∧ B j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A i₂ k' ∧ B j₂ k' → k' = k)
    (hdet : 0 < slackDet n
      (((i₁.val : ℤ) - (j₁.val : ℤ)) % (n : ℤ))
      (((i₂.val : ℤ) - (j₂.val : ℤ)) % (n : ℤ))
      (((i₁.val : ℤ) - (j₂.val : ℤ)) % (n : ℤ))
      (((i₂.val : ℤ) - (j₁.val : ℤ)) % (n : ℤ))) :
    ¬ ∃ Mseq : ℕ → Fin n → Fin n → ℝ,
        (∀ s : ℕ, ∃ W H, FactorizationRespectsSupport (Mseq s) W H A B) ∧
        (∀ i j, SeqConverges (fun s => Mseq s i j) (slackMatrix n i j)) := by
  have hdet' :
      0 < slackMatrix n i₁ j₁ * slackMatrix n i₂ j₂ -
          slackMatrix n i₁ j₂ * slackMatrix n i₂ j₁ := by
    unfold slackDet at hdet
    rw [slackMatrix_circulant n i₁ j₁, slackMatrix_circulant n i₂ j₂,
        slackMatrix_circulant n i₁ j₂, slackMatrix_circulant n i₂ j₁]
    exact hdet
  exact no_limiting_factorization_of_singleton_det_pos h1 h2 hdet'

/-! ### 5. Soundness of Short-Arc CEGAR and Dropped-Vertex Fixed-Row Pruning -/

/-- Soundness of short-arc CEGAR pruning (`cegar_short_arc_exact.cpp`): if a partial subset
of rows/columns (such as a short contiguous arc of a cycle) already realizes a 2-singleton
positive determinant witness, then EVERY full support completion extending that partial pattern
is refuted — both for exact factorizations and for limiting degenerations. -/
theorem short_arc_obstruction_sound {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {A_arc : Fin m → Fin r → Prop} {B_arc : Fin n → Fin r → Prop}
    {rowActive : Fin m → Prop} {colActive : Fin n → Prop}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {k : Fin r}
    (hi₁ : rowActive i₁) (hi₂ : rowActive i₂)
    (hj₁ : colActive j₁) (hj₂ : colActive j₂)
    (h1 : ∀ k' : Fin r, A_arc i₁ k' ∧ B_arc j₁ k' → k' = k)
    (h2 : ∀ k' : Fin r, A_arc i₂ k' ∧ B_arc j₂ k' → k' = k)
    (hdet : 0 < M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁)
    {A : Fin m → Fin r → Prop} {B : Fin n → Fin r → Prop}
    (hA_ext : ∀ i, rowActive i → ∀ k', A i k' → A_arc i k')
    (hB_ext : ∀ j, colActive j → ∀ k', B j k' → B_arc j k') :
    ¬ ∃ Mseq : ℕ → Fin m → Fin n → ℝ,
        (∀ s : ℕ, ∃ W H, FactorizationRespectsSupport (Mseq s) W H A B) ∧
        (∀ i j, SeqConverges (fun s => Mseq s i j) (M i j)) := by
  apply no_limiting_factorization_of_singleton_det_pos (i₁ := i₁) (i₂ := i₂)
    (j₁ := j₁) (j₂ := j₂) (k := k)
  · intro k' ⟨hAk, hBk⟩
    exact h1 k' ⟨hA_ext i₁ hi₁ k' hAk, hB_ext j₁ hj₁ k' hBk⟩
  · intro k' ⟨hAk, hBk⟩
    exact h2 k' ⟨hA_ext i₂ hi₂ k' hAk, hB_ext j₂ hj₂ k' hBk⟩
  · exact hdet

/-- Soundness of dropped-vertex fixed-row pruning (`certify_dropped_exact.cpp`): if the fixed
rows of a kept `n`-subset of an `L`-cycle already contain a `SUPPORT_VIOL` or `DET_VIOL`, then
no edge-choice completion on the remaining rows can yield a nonnegative factorization of `M`. -/
theorem dropped_vertex_fixed_rows_sound {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {fixedRow : Fin m → Prop}
    {A_fixed : Fin m → Fin r → Prop} {B_kept : Fin n → Fin r → Prop}
    {A_full : Fin m → Fin r → Prop}
    (hagree : ∀ i, fixedRow i → ∀ k, A_full i k ↔ A_fixed i k)
    (hviol :
      (∃ i j, fixedRow i ∧ 0 < M i j ∧ ∀ k, ¬ (A_fixed i k ∧ B_kept j k)) ∨
      (∃ i₁ i₂ j₁ j₂ k, fixedRow i₁ ∧ fixedRow i₂ ∧
        (∀ k', A_fixed i₁ k' ∧ B_kept j₁ k' → k' = k) ∧
        (∀ k', A_fixed i₂ k' ∧ B_kept j₂ k' → k' = k) ∧
        0 < M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁)) :
    ¬ ∃ (W : Fin m → Fin r → ℝ) (H : Fin r → Fin n → ℝ),
        FactorizationRespectsSupport M W H A_full B_kept := by
  rcases hviol with ⟨i, j, hi, hpos, hdisj⟩ | ⟨i₁, i₂, j₁, j₂, k, hi₁, hi₂, h1, h2, hdet⟩
  · apply no_factorization_of_support_viol hpos
    intro k ⟨hAk, hBk⟩
    exact hdisj k ⟨(hagree i hi k).mp hAk, hBk⟩
  · apply no_factorization_of_singleton_det_pos (i₁ := i₁) (i₂ := i₂)
      (j₁ := j₁) (j₂ := j₂) (k := k)
    · intro k' ⟨hAk, hBk⟩
      exact h1 k' ⟨(hagree i₁ hi₁ k').mp hAk, hBk⟩
    · intro k' ⟨hAk, hBk⟩
      exact h2 k' ⟨(hagree i₂ hi₂ k').mp hAk, hBk⟩
    · exact hdet

end RegularPolygonRank
