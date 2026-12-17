/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RegularPolygonRank.SlackMatrix

/-!
# Constructive Vandaele–Gillis–Glineur Folding Upper Bounds

This file proves the general reflection / folding factorization theorem of
Vandaele, Gillis, and Glineur directly over `ℝ` for the regular `n`-gon slack matrix `S_n`:

* Every folding step halves the effective index range `ℓ ↦ (ℓ + 1) / 2` at the cost of
  two rank-1 nonnegative sine layers.
* Consequently, for all `n ≥ 1`, `nonnegRank (slackMatrix n) ≤ vggRank n`, where
  `vggRank n = 2k - 1` for `n ≤ 3 · 2^(k-2)` and `vggRank n = 2k` for `n ≤ 2^k` (`k ≥ 2`).
* As immediate unconditional corollaries over `ℝ`:
  - `nonnegRank (slackMatrix 16) ≤ 8` (dimension-4 positive control `S_16`),
  - `nonnegRank (slackMatrix 24) ≤ 9` (dimension-5 positive control `S_24`),
  - `nonnegRank (slackMatrix n) ≤ 10` for all `25 ≤ n ≤ 32` (all eight upper bounds
    of the manuscript, strengthening Pillar 1 from `Z[x]/(x^{2n}+1)` to exact real
    nonnegative factorizations `W * H = S_n`).
-/

namespace RegularPolygonRank

/-- Positive-part sine factor used in the Vandaele–Gillis–Glineur reflection layers:
`sin(aπ / n)` when `0 < a < n`, and `0` otherwise. -/
noncomputable def posSin (n : ℕ) (a : ℤ) : ℝ :=
  if 0 < a ∧ a < (n : ℤ) then Real.sin ((a : ℝ) * Real.pi / (n : ℝ)) else 0

/-- `posSin n a` is always nonnegative when `n > 0`. -/
lemma posSin_nonneg {n : ℕ} (hn : 0 < n) (a : ℤ) : 0 ≤ posSin n a := by
  unfold posSin
  split_ifs with h
  · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_lt h.1)
    have han : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt h.2)
    have hlo : 0 ≤ (a : ℝ) * Real.pi / (n : ℝ) := by
      have hm : (a : ℝ) * Real.pi / (n : ℝ) * (n : ℝ) = (a : ℝ) * Real.pi :=
        div_mul_cancel₀ _ (ne_of_gt hnr)
      nlinarith
    have hhi : (a : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
      have hm : (a : ℝ) * Real.pi / (n : ℝ) * (n : ℝ) = (a : ℝ) * Real.pi :=
        div_mul_cancel₀ _ (ne_of_gt hnr)
      nlinarith
    exact Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
  · exact le_rfl

/-- `posSin n a = 0` whenever `a ≤ 0`. -/
lemma posSin_of_nonpos {n : ℕ} {a : ℤ} (h : a ≤ 0) : posSin n a = 0 := by
  unfold posSin
  rw [if_neg (by omega)]

/-- On the entire closed range `0 ≤ a ≤ n` (`n > 0`), `posSin n a = sin(aπ / n)`. -/
lemma posSin_eq_sin {n : ℕ} (hn : 0 < n) {a : ℤ} (h0 : 0 ≤ a) (han : a ≤ (n : ℤ)) :
    posSin n a = Real.sin ((a : ℝ) * Real.pi / (n : ℝ)) := by
  unfold posSin
  by_cases ha0 : a = 0
  · subst ha0
    simp [Real.sin_zero]
  · by_cases han' : a = (n : ℤ)
    · subst han'
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [if_neg (by omega)]
      have harg : ((n : ℤ) : ℝ) * Real.pi / (n : ℝ) = Real.pi := by
        push_cast
        field_simp [hnr]
      rw [harg, Real.sin_pi]
    · rw [if_pos (by omega)]

/-- Exact single-step reflection identity of the Vandaele–Gillis–Glineur folding construction. -/
theorem vgg_fold_step_identity (n ℓ x y : ℕ) (hn : 0 < n) (hℓ : ℓ ≤ n)
    (hx : x < ℓ) (hy : y ≤ ℓ) :
    slackProfile n ((x : ℤ) - (y : ℤ)) =
      slackProfile n (((min x (ℓ - 1 - x) : ℕ) : ℤ) - ((min y (ℓ - y) : ℕ) : ℤ)) +
        posSin n (2 * (x : ℤ) + 1 - (ℓ : ℤ)) * (2 * posSin n ((ℓ : ℤ) - 2 * (y : ℤ))) +
        posSin n ((ℓ : ℤ) - 2 * (x : ℤ) - 1) * (2 * posSin n (2 * (y : ℤ) - (ℓ : ℤ))) := by
  by_cases hα : 2 * x + 1 ≤ ℓ
  · have hminx : min x (ℓ - 1 - x) = x := min_eq_left (by omega)
    rw [hminx]
    by_cases hβ : 2 * y ≤ ℓ
    · have hminy : min y (ℓ - y) = y := min_eq_left (by omega)
      rw [hminy, posSin_of_nonpos (a := 2 * (x : ℤ) + 1 - (ℓ : ℤ)) (by omega),
          posSin_of_nonpos (a := 2 * (y : ℤ) - (ℓ : ℤ)) (by omega)]
      ring
    · have hminy : min y (ℓ - y) = ℓ - y := min_eq_right (by omega)
      have hycast : ((ℓ - y : ℕ) : ℤ) = (ℓ : ℤ) - (y : ℤ) := by omega
      rw [hminy, hycast,
          posSin_of_nonpos (a := 2 * (x : ℤ) + 1 - (ℓ : ℤ)) (by omega),
          posSin_eq_sin hn (a := (ℓ : ℤ) - 2 * (x : ℤ) - 1) (by omega) (by omega),
          posSin_eq_sin hn (a := 2 * (y : ℤ) - (ℓ : ℤ)) (by omega) (by omega)]
      let A : ℝ := ((ℓ : ℝ) - 2 * (x : ℝ) - 1) * Real.pi / (n : ℝ)
      let B : ℝ := (2 * (y : ℝ) - (ℓ : ℝ)) * Real.pi / (n : ℝ)
      have hA : (((ℓ : ℤ) - 2 * (x : ℤ) - 1 : ℤ) : ℝ) * Real.pi / (n : ℝ) = A := by
        dsimp [A]; push_cast; ring
      have hB : ((2 * (y : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) = B := by
        dsimp [B]; push_cast; ring
      have h1 : (2 * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) = -(B + A) := by
        dsimp [A, B]; push_cast; ring
      have h2 :
          (2 * (((x : ℤ) - ((ℓ : ℤ) - (y : ℤ)) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) = B - A := by
        dsimp [A, B]; push_cast; ring
      unfold slackProfile
      rw [hA, hB, h1, h2, Real.cos_neg, Real.cos_add, Real.cos_sub]
      ring
  · have hminx : min x (ℓ - 1 - x) = ℓ - 1 - x := min_eq_right (by omega)
    have hxcast : ((ℓ - 1 - x : ℕ) : ℤ) = (ℓ : ℤ) - 1 - (x : ℤ) := by omega
    rw [hminx, hxcast]
    by_cases hβ : 2 * y ≤ ℓ
    · have hminy : min y (ℓ - y) = y := min_eq_left (by omega)
      rw [hminy,
          posSin_of_nonpos (a := (ℓ : ℤ) - 2 * (x : ℤ) - 1) (by omega),
          posSin_eq_sin hn (a := 2 * (x : ℤ) + 1 - (ℓ : ℤ)) (by omega) (by omega),
          posSin_eq_sin hn (a := (ℓ : ℤ) - 2 * (y : ℤ)) (by omega) (by omega)]
      let A : ℝ := (2 * (x : ℝ) + 1 - (ℓ : ℝ)) * Real.pi / (n : ℝ)
      let B : ℝ := ((ℓ : ℝ) - 2 * (y : ℝ)) * Real.pi / (n : ℝ)
      have hA : ((2 * (x : ℤ) + 1 - (ℓ : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) = A := by
        dsimp [A]; push_cast; ring
      have hB : (((ℓ : ℤ) - 2 * (y : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) = B := by
        dsimp [B]; push_cast; ring
      have h1 : (2 * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) = B + A := by
        dsimp [A, B]; push_cast; ring
      have h2 :
          (2 * ((((ℓ : ℤ) - 1 - (x : ℤ)) - (y : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) = B - A := by
        dsimp [A, B]; push_cast; ring
      unfold slackProfile
      rw [hA, hB, h1, h2, Real.cos_add, Real.cos_sub]
      ring
    · have hminy : min y (ℓ - y) = ℓ - y := min_eq_right (by omega)
      have hycast : ((ℓ - y : ℕ) : ℤ) = (ℓ : ℤ) - (y : ℤ) := by omega
      rw [hminy, hycast,
          posSin_of_nonpos (a := (ℓ : ℤ) - 2 * (x : ℤ) - 1) (by omega),
          posSin_of_nonpos (a := (ℓ : ℤ) - 2 * (y : ℤ)) (by omega)]
      have harg :
          (2 * ((((ℓ : ℤ) - 1 - (x : ℤ)) - ((ℓ : ℤ) - (y : ℤ)) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) =
            -((2 * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ)) := by
        push_cast
        ring
      unfold slackProfile
      rw [harg, Real.cos_neg]
      ring

/-- Inner dimension produced by the Vandaele–Gillis–Glineur folding recursion. -/
def vggRank (ℓ : ℕ) : ℕ :=
  if h : ℓ ≤ 4 then ℓ else 2 + vggRank ((ℓ + 1) / 2)
termination_by ℓ
decreasing_by omega

lemma vggRank_of_le_four {ℓ : ℕ} (h : ℓ ≤ 4) : vggRank ℓ = ℓ := by
  rw [vggRank, dif_pos h]

lemma vggRank_of_gt_four {ℓ : ℕ} (h : 4 < ℓ) : vggRank ℓ = 2 + vggRank ((ℓ + 1) / 2) := by
  rw [vggRank, dif_neg (by omega)]

/-- Residual slack matrix at an intermediate folding stage with index maps `x, y`. -/
noncomputable def foldMatrix (n m p : ℕ) (x : Fin m → ℕ) (y : Fin p → ℕ) : Fin m → Fin p → ℝ :=
  fun i j => slackProfile n ((x i : ℤ) - (y j : ℤ))

/-- Base case of the folding recursion: when `x i < ℓ` for all `i`, the residual matrix
admits a nonnegative factorization of inner dimension `ℓ`. -/
lemma hasNonnegFactorization_foldMatrix_base {n m p ℓ : ℕ} (hn : 0 < n)
    (x : Fin m → ℕ) (y : Fin p → ℕ) (hx : ∀ i, x i < ℓ) :
    HasNonnegFactorization (foldMatrix n m p x y) ℓ := by
  refine ⟨fun i k => if x i = k.val then (1 : ℝ) else 0,
          fun k j => slackProfile n ((k.val : ℤ) - (y j : ℤ)), ?_, ?_, ?_⟩
  · intro i k
    dsimp only
    split_ifs <;> linarith
  · intro k j
    exact slackProfile_nonneg hn _
  · intro i j
    unfold foldMatrix
    rw [Finset.sum_eq_single (⟨x i, hx i⟩ : Fin ℓ)]
    · simp
    · intro k _ hk
      have hne : x i ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- General iterated folding theorem: for any `ℓ ≤ n` and index maps `x i < ℓ`, `y j ≤ ℓ`,
`foldMatrix n m p x y` admits a nonnegative factorization of inner dimension `vggRank ℓ`. -/
theorem hasNonnegFactorization_foldMatrix {n m p : ℕ} (hn : 0 < n) :
    ∀ ℓ : ℕ, ℓ ≤ n → ∀ (x : Fin m → ℕ) (y : Fin p → ℕ),
      (∀ i, x i < ℓ) → (∀ j, y j ≤ ℓ) →
      HasNonnegFactorization (foldMatrix n m p x y) (vggRank ℓ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
    intro hℓ x y hx hy
    by_cases hle : ℓ ≤ 4
    · rw [vggRank_of_le_four hle]
      exact hasNonnegFactorization_foldMatrix_base hn x y hx
    · have hgt : 4 < ℓ := by omega
      let ℓ' : ℕ := (ℓ + 1) / 2
      have hℓ'_lt : ℓ' < ℓ := by dsimp [ℓ']; omega
      have hℓ'_le : ℓ' ≤ n := by dsimp [ℓ']; omega
      let x' : Fin m → ℕ := fun i => min (x i) (ℓ - 1 - x i)
      let y' : Fin p → ℕ := fun j => min (y j) (ℓ - y j)
      have hx' : ∀ i, x' i < ℓ' := by
        intro i
        have hi := hx i
        dsimp [x', ℓ']
        omega
      have hy' : ∀ j, y' j ≤ ℓ' := by
        intro j
        have hj := hy j
        dsimp [y', ℓ']
        omega
      have hrec := ih ℓ' hℓ'_lt hℓ'_le x' y' hx' hy'
      have hlayer1 :
          HasNonnegFactorization
            (fun i j =>
              posSin n (2 * (x i : ℤ) + 1 - (ℓ : ℤ)) *
                (2 * posSin n ((ℓ : ℤ) - 2 * (y j : ℤ)))) 1 :=
        hasNonnegFactorization_rank_one
          (fun i => posSin_nonneg hn _)
          (fun j => by linarith [posSin_nonneg hn ((ℓ : ℤ) - 2 * (y j : ℤ))])
      have hlayer2 :
          HasNonnegFactorization
            (fun i j =>
              posSin n ((ℓ : ℤ) - 2 * (x i : ℤ) - 1) *
                (2 * posSin n (2 * (y j : ℤ) - (ℓ : ℤ)))) 1 :=
        hasNonnegFactorization_rank_one
          (fun i => posSin_nonneg hn _)
          (fun j => by linarith [posSin_nonneg hn (2 * (y j : ℤ) - (ℓ : ℤ))])
      have hsum := hasNonnegFactorization_add (hasNonnegFactorization_add hrec hlayer1) hlayer2
      have hmat :
          (fun i j =>
            foldMatrix n m p x' y' i j +
              posSin n (2 * (x i : ℤ) + 1 - (ℓ : ℤ)) *
                (2 * posSin n ((ℓ : ℤ) - 2 * (y j : ℤ))) +
              posSin n ((ℓ : ℤ) - 2 * (x i : ℤ) - 1) *
                (2 * posSin n (2 * (y j : ℤ) - (ℓ : ℤ)))) =
          foldMatrix n m p x y := by
        funext i j
        exact (vgg_fold_step_identity n ℓ (x i) (y j) hn hℓ (hx i) (hy j)).symm
      have hrank : vggRank ℓ' + 1 + 1 = vggRank ℓ := by
        rw [vggRank_of_gt_four hgt]
        dsimp [ℓ']
        omega
      rw [hmat, hrank] at hsum
      exact hsum

/-- Main constructive upper bound: for every `n ≥ 1`, the regular `n`-gon slack matrix `S_n`
admits a nonnegative factorization of inner dimension `vggRank n`. -/
theorem hasNonnegFactorization_slackMatrix_vgg {n : ℕ} (hn : 1 ≤ n) :
    HasNonnegFactorization (slackMatrix n) (vggRank n) := by
  have h := hasNonnegFactorization_foldMatrix (n := n) (m := n) (p := n)
    (by omega) n le_rfl (fun i => i.val) (fun j => j.val)
    (fun i => i.isLt) (fun j => le_of_lt j.isLt)
  exact h

/-- For every `n ≥ 1`, `rank₊(S_n) ≤ vggRank n`. -/
theorem nonnegRank_slackMatrix_le_vgg {n : ℕ} (hn : 1 ≤ n) :
    nonnegRank (slackMatrix n) ≤ vggRank n :=
  nonnegRank_le_of_hasNonnegFactorization (hasNonnegFactorization_slackMatrix_vgg hn)

/-- Closed-form bound: `n ≤ 2^k` (`k ≥ 2`) implies `vggRank n ≤ 2k`. -/
theorem vggRank_le_two_mul : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, n ≤ 2 ^ k → vggRank n ≤ 2 * k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk n hn
    by_cases hk2 : k = 1
    · subst hk2
      have hle : n ≤ 4 := by norm_num at hn; omega
      rw [vggRank_of_le_four hle]
      omega
    · have hk' : 2 ≤ k := by omega
      by_cases hle : n ≤ 4
      · rw [vggRank_of_le_four hle]
        omega
      · have hgt : 4 < n := by omega
        have hhalf : (n + 1) / 2 ≤ 2 ^ k := by
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        rw [vggRank_of_gt_four hgt]
        have hrec := ih hk' ((n + 1) / 2) hhalf
        omega

/-- Closed-form bound: `n ≤ 3 · 2^(k-2)` (`k ≥ 2`) implies `vggRank n ≤ 2k - 1`. -/
theorem vggRank_le_two_mul_sub_one :
    ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, n ≤ 3 * 2 ^ (k - 2) → vggRank n ≤ 2 * k - 1 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk n hn
    by_cases hk1 : k = 1
    · subst hk1
      have hle : n ≤ 3 := by norm_num at hn; omega
      rw [vggRank_of_le_four (by omega)]
      omega
    · have hk' : 2 ≤ k := by omega
      by_cases hle : n ≤ 4
      · rw [vggRank_of_le_four hle]
        omega
      · have hgt : 4 < n := by omega
        have hpow : 3 * 2 ^ (k + 1 - 2) = 2 * (3 * 2 ^ (k - 2)) := by
          have hexp : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        have hhalf : (n + 1) / 2 ≤ 3 * 2 ^ (k - 2) := by omega
        rw [vggRank_of_gt_four hgt]
        have hrec := ih hk' ((n + 1) / 2) hhalf
        omega

/-- General power-of-two upper bound `n ≤ 2^k → rank₊(S_n) ≤ 2k` (`n ≥ 1, k ≥ 2`). -/
theorem nonnegRank_slackMatrix_le_two_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hle : n ≤ 2 ^ k) :
    nonnegRank (slackMatrix n) ≤ 2 * k :=
  le_trans (nonnegRank_slackMatrix_le_vgg hn) (vggRank_le_two_mul k hk n hle)

/-- General `3 · 2^(k-2)` upper bound `n ≤ 3 · 2^(k-2) → rank₊(S_n) ≤ 2k - 1` (`n ≥ 1, k ≥ 2`). -/
theorem nonnegRank_slackMatrix_le_two_mul_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hle : n ≤ 3 * 2 ^ (k - 2)) :
    nonnegRank (slackMatrix n) ≤ 2 * k - 1 :=
  le_trans (nonnegRank_slackMatrix_le_vgg hn) (vggRank_le_two_mul_sub_one k hk n hle)

/-- Positive control `S_16`: `rank₊(S_16) ≤ 8`. -/
theorem nonnegRank_slackMatrix_16_le : nonnegRank (slackMatrix 16) ≤ 8 :=
  nonnegRank_slackMatrix_le_two_mul (n := 16) (k := 4) (by omega) (by omega) (by norm_num)

/-- Positive control `S_24`: `rank₊(S_24) ≤ 9`. -/
theorem nonnegRank_slackMatrix_24_le : nonnegRank (slackMatrix 24) ≤ 9 :=
  nonnegRank_slackMatrix_le_two_mul_sub_one (n := 24) (k := 5) (by omega) (by omega) (by norm_num)

/-- Main upper-bound theorem of the manuscript: `rank₊(S_n) ≤ 10` for all `25 ≤ n ≤ 32`. -/
theorem nonnegRank_slackMatrix_le_ten {n : ℕ} (hn₁ : 25 ≤ n) (hn₂ : n ≤ 32) :
    nonnegRank (slackMatrix n) ≤ 10 :=
  nonnegRank_slackMatrix_le_two_mul (n := n) (k := 5) (by omega) (by omega) (by norm_num; omega)

/-- Constructive rank-10 nonnegative factorization for every `25 ≤ n ≤ 32`. -/
theorem hasNonnegFactorization_slackMatrix_ten {n : ℕ} (hn₁ : 25 ≤ n) (hn₂ : n ≤ 32) :
    HasNonnegFactorization (slackMatrix n) 10 :=
  hasNonnegFactorization_mono (hasNonnegFactorization_slackMatrix_vgg (by omega))
    (vggRank_le_two_mul 5 (by omega) n (by norm_num; omega))

theorem nonnegRank_slackMatrix_25_le : nonnegRank (slackMatrix 25) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_26_le : nonnegRank (slackMatrix 26) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_27_le : nonnegRank (slackMatrix 27) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_28_le : nonnegRank (slackMatrix 28) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_29_le : nonnegRank (slackMatrix 29) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_30_le : nonnegRank (slackMatrix 30) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_31_le : nonnegRank (slackMatrix 31) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

theorem nonnegRank_slackMatrix_32_le : nonnegRank (slackMatrix 32) ≤ 10 :=
  nonnegRank_slackMatrix_le_ten (by omega) (by omega)

end RegularPolygonRank
