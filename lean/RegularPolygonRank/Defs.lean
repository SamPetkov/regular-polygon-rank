/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Nonnegative Rank and Support Patterns

This file defines entrywise nonnegative matrices, nonnegative matrix factorizations
`M = W * H` of inner dimension `r`, the nonnegative rank `nonnegRank M`, and
support-respecting factorizations, together with their basic structural properties
(monotonicity, subadditivity, positive diagonal scaling invariance, and pullback /
reindexing invariance).
-/

namespace RegularPolygonRank

/-- A real `m × n` matrix is entrywise nonnegative. -/
def IsNonnegMatrix {m n : ℕ} (M : Fin m → Fin n → ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- A matrix `M` admits a nonnegative factorization of inner dimension `r` if there exist
entrywise nonnegative factors `W : Fin m → Fin r → ℝ` and `H : Fin r → Fin n → ℝ` such that
`∑ k : Fin r, W i k * H k j = M i j` for all `i, j`. -/
def HasNonnegFactorization {m n : ℕ} (M : Fin m → Fin n → ℝ) (r : ℕ) : Prop :=
  ∃ (W : Fin m → Fin r → ℝ) (H : Fin r → Fin n → ℝ),
    (∀ i k, 0 ≤ W i k) ∧
    (∀ k j, 0 ≤ H k j) ∧
    (∀ i j, (∑ k : Fin r, W i k * H k j) = M i j)

/-- The nonnegative rank `rank₊(M)` is the least inner dimension `r : ℕ` admitting a
nonnegative factorization of `M`. -/
noncomputable def nonnegRank {m n : ℕ} (M : Fin m → Fin n → ℝ) : ℕ :=
  sInf {r : ℕ | HasNonnegFactorization M r}

/-- A nonnegative factorization `(W, H)` of `M` respects a row/column support pattern `(A, B)`
if every strictly positive entry of `W` lies in `A` and every strictly positive entry of `H`
lies in `B`. -/
def FactorizationRespectsSupport {m n r : ℕ} (M : Fin m → Fin n → ℝ)
    (W : Fin m → Fin r → ℝ) (H : Fin r → Fin n → ℝ)
    (A : Fin m → Fin r → Prop) (B : Fin n → Fin r → Prop) : Prop :=
  (∀ i k, 0 ≤ W i k) ∧
  (∀ k j, 0 ≤ H k j) ∧
  (∀ i j, (∑ k : Fin r, W i k * H k j) = M i j) ∧
  (∀ i k, 0 < W i k → A i k) ∧
  (∀ k j, 0 < H k j → B j k)

/-- Every matrix admitting a nonnegative factorization is entrywise nonnegative. -/
theorem isNonnegMatrix_of_hasNonnegFactorization {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    (h : HasNonnegFactorization M r) : IsNonnegMatrix M := by
  rcases h with ⟨W, H, hW, hH, hWH⟩
  intro i j
  rw [← hWH i j]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hW i k) (hH k j))

/-- The zero matrix has a nonnegative factorization of inner dimension `0`. -/
theorem hasNonnegFactorization_zero (m n : ℕ) :
    HasNonnegFactorization (fun (_ : Fin m) (_ : Fin n) => (0 : ℝ)) 0 := by
  refine ⟨fun _ k => Fin.elim0 k, fun k _ => Fin.elim0 k, ?_, ?_, ?_⟩
  · intro _ k; exact Fin.elim0 k
  · intro k _; exact Fin.elim0 k
  · intro _ _; simp

/-- Any outer product `u ⊗ v` of nonnegative vectors has a rank-1 nonnegative factorization. -/
theorem hasNonnegFactorization_rank_one {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    HasNonnegFactorization (fun i j => u i * v j) 1 := by
  refine ⟨fun i _ => u i, fun _ j => v j, ?_, ?_, ?_⟩
  · intro i _; exact hu i
  · intro _ j; exact hv j
  · intro i j
    exact Finset.sum_eq_single (0 : Fin 1)
      (fun k _ hk => absurd (Subsingleton.elim k 0) hk)
      (fun h => absurd (Finset.mem_univ (0 : Fin 1)) h)

/-- Subadditivity of nonnegative factorizations: `rank₊(M₁ + M₂) ≤ r₁ + r₂`. -/
theorem hasNonnegFactorization_add {m n r₁ r₂ : ℕ} {M₁ M₂ : Fin m → Fin n → ℝ}
    (h₁ : HasNonnegFactorization M₁ r₁) (h₂ : HasNonnegFactorization M₂ r₂) :
    HasNonnegFactorization (fun i j => M₁ i j + M₂ i j) (r₁ + r₂) := by
  rcases h₁ with ⟨W₁, H₁, hW₁, hH₁, hWH₁⟩
  rcases h₂ with ⟨W₂, H₂, hW₂, hH₂, hWH₂⟩
  let W : Fin m → Fin (r₁ + r₂) → ℝ := fun i k =>
    if hk : k.val < r₁ then W₁ i ⟨k.val, hk⟩ else W₂ i ⟨k.val - r₁, by omega⟩
  let H : Fin (r₁ + r₂) → Fin n → ℝ := fun k j =>
    if hk : k.val < r₁ then H₁ ⟨k.val, hk⟩ j else H₂ ⟨k.val - r₁, by omega⟩ j
  refine ⟨W, H, ?_, ?_, ?_⟩
  · intro i k
    dsimp [W]
    split_ifs with hk
    · exact hW₁ i ⟨k.val, hk⟩
    · exact hW₂ i ⟨k.val - r₁, by omega⟩
  · intro k j
    dsimp [H]
    split_ifs with hk
    · exact hH₁ ⟨k.val, hk⟩ j
    · exact hH₂ ⟨k.val - r₁, by omega⟩ j
  · intro i j
    rw [Fin.sum_univ_add]
    have hsum1 :
        (∑ k : Fin r₁, W i (Fin.castAdd r₂ k) * H (Fin.castAdd r₂ k) j) = M₁ i j := by
      rw [← hWH₁ i j]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hk : (Fin.castAdd r₂ k).val < r₁ := k.isLt
      simp only [W, H, dif_pos hk]
      rfl
    have hsum2 :
        (∑ k : Fin r₂, W i (Fin.natAdd r₁ k) * H (Fin.natAdd r₁ k) j) = M₂ i j := by
      rw [← hWH₂ i j]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hval : (Fin.natAdd r₁ k).val = r₁ + k.val := rfl
      have hk : ¬ (Fin.natAdd r₁ k).val < r₁ := by omega
      simp only [W, H, dif_neg hk]
      have hidx : (⟨(Fin.natAdd r₁ k).val - r₁, by omega⟩ : Fin r₂) = k :=
        Fin.ext (by change (Fin.natAdd r₁ k).val - r₁ = k.val; omega)
      rw [hidx]
    rw [hsum1, hsum2]

/-- Padding a nonnegative factorization with zeros increases its inner dimension. -/
theorem hasNonnegFactorization_mono {m n r r' : ℕ} {M : Fin m → Fin n → ℝ}
    (h : HasNonnegFactorization M r) (hle : r ≤ r') :
    HasNonnegFactorization M r' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hzero : HasNonnegFactorization (fun (_ : Fin m) (_ : Fin n) => (0 : ℝ)) d := by
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_⟩
    intro _ _
    simp
  have hsum := hasNonnegFactorization_add h hzero
  simpa only [add_zero] using hsum

/-- Every entrywise nonnegative `m × n` matrix has a trivial rank-`m` factorization `I_m * M`. -/
theorem hasNonnegFactorization_rows {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) : HasNonnegFactorization M m := by
  refine ⟨fun i k => if i = k then (1 : ℝ) else 0, M, ?_, ?_, ?_⟩
  · intro i k
    dsimp only
    split_ifs <;> linarith
  · intro k j
    exact hM k j
  · intro i j
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Every entrywise nonnegative `m × n` matrix has a trivial rank-`n` factorization `M * I_n`. -/
theorem hasNonnegFactorization_cols {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) : HasNonnegFactorization M n := by
  refine ⟨M, fun k j => if k = j then (1 : ℝ) else 0, ?_, ?_, ?_⟩
  · intro i k
    exact hM i k
  · intro k j
    dsimp only
    split_ifs <;> linarith
  · intro i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Any rank-`r` nonnegative factorization yields `nonnegRank M ≤ r`. -/
theorem nonnegRank_le_of_hasNonnegFactorization {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    (h : HasNonnegFactorization M r) : nonnegRank M ≤ r :=
  Nat.sInf_le h

/-- Every entrywise nonnegative matrix achieves its nonnegative rank. -/
theorem hasNonnegFactorization_nonnegRank {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) : HasNonnegFactorization M (nonnegRank M) :=
  Nat.sInf_mem (s := {r : ℕ | HasNonnegFactorization M r}) ⟨m, hasNonnegFactorization_rows hM⟩

/-- Trivial row-count upper bound `nonnegRank M ≤ m`. -/
theorem nonnegRank_le_rows {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) : nonnegRank M ≤ m :=
  nonnegRank_le_of_hasNonnegFactorization (hasNonnegFactorization_rows hM)

/-- Trivial column-count upper bound `nonnegRank M ≤ n`. -/
theorem nonnegRank_le_cols {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) : nonnegRank M ≤ n :=
  nonnegRank_le_of_hasNonnegFactorization (hasNonnegFactorization_cols hM)

/-- Excluding all inner dimensions strictly below `k` proves `k ≤ nonnegRank M`. -/
theorem le_nonnegRank_of_forall_lt {m n k : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : IsNonnegMatrix M) (h : ∀ r < k, ¬ HasNonnegFactorization M r) :
    k ≤ nonnegRank M := by
  by_contra hlt
  have hlt' : nonnegRank M < k := Nat.lt_of_not_ge hlt
  exact h (nonnegRank M) hlt' (hasNonnegFactorization_nonnegRank hM)

/-- Exact nonnegative rank characterization from matching upper and lower bounds. -/
theorem nonnegRank_eq_of_bounds {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    (hup : HasNonnegFactorization M r) (hlo : ∀ r' < r, ¬ HasNonnegFactorization M r') :
    nonnegRank M = r :=
  le_antisymm
    (nonnegRank_le_of_hasNonnegFactorization hup)
    (le_nonnegRank_of_forall_lt (isNonnegMatrix_of_hasNonnegFactorization hup) hlo)

/-- Nonnegative diagonal row/column scaling preserves rank-`r` factorizations. -/
theorem hasNonnegFactorization_diag_scale {m n r : ℕ} {M : Fin m → Fin n → ℝ}
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : HasNonnegFactorization M r) :
    HasNonnegFactorization (fun i j => a i * M i j * b j) r := by
  rcases h with ⟨W, H, hW, hH, hWH⟩
  refine ⟨fun i k => a i * W i k, fun k j => H k j * b j, ?_, ?_, ?_⟩
  · intro i k; exact mul_nonneg (ha i) (hW i k)
  · intro k j; exact mul_nonneg (hH k j) (hb j)
  · intro i j
    calc
      (∑ k : Fin r, (a i * W i k) * (H k j * b j))
          = ∑ k : Fin r, a i * ((W i k * H k j) * b j) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            ring
      _ = a i * ∑ k : Fin r, (W i k * H k j) * b j := (Finset.mul_sum _ _ _).symm
      _ = a i * ((∑ k : Fin r, W i k * H k j) * b j) := by rw [Finset.sum_mul]
      _ = a i * (M i j * b j) := by rw [hWH i j]
      _ = a i * M i j * b j := by ring

/-- Positive diagonal row/column scaling preserves nonnegative rank exactly. -/
theorem nonnegRank_diag_scale {m n : ℕ} {M : Fin m → Fin n → ℝ}
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    nonnegRank (fun i j => a i * M i j * b j) = nonnegRank M := by
  have hset :
      {r : ℕ | HasNonnegFactorization (fun i j => a i * M i j * b j) r} =
        {r : ℕ | HasNonnegFactorization M r} := by
    ext r
    constructor
    · intro h
      have h' := hasNonnegFactorization_diag_scale
        (a := fun i => (a i)⁻¹) (b := fun j => (b j)⁻¹)
        (fun i => inv_nonneg.mpr (le_of_lt (ha i)))
        (fun j => inv_nonneg.mpr (le_of_lt (hb j))) h
      have heq : (fun i j => (a i)⁻¹ * (a i * M i j * b j) * (b j)⁻¹) = M := by
        funext i j
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        have hbj : b j ≠ 0 := ne_of_gt (hb j)
        calc
          (a i)⁻¹ * (a i * M i j * b j) * (b j)⁻¹
              = ((a i)⁻¹ * a i) * M i j * (b j * (b j)⁻¹) := by ring
          _ = 1 * M i j * 1 := by rw [inv_mul_cancel₀ hai, mul_inv_cancel₀ hbj]
          _ = M i j := by ring
      rwa [heq] at h'
    · intro h
      exact hasNonnegFactorization_diag_scale
        (fun i => le_of_lt (ha i)) (fun j => le_of_lt (hb j)) h
  simp only [nonnegRank, hset]

/-- Pulling back a matrix along arbitrary index maps preserves rank-`r` nonnegative factorizations. -/
theorem hasNonnegFactorization_pullback {m n m' n' r : ℕ} {M : Fin m → Fin n → ℝ}
    (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (h : HasNonnegFactorization M r) :
    HasNonnegFactorization (fun i j => M (f i) (g j)) r := by
  rcases h with ⟨W, H, hW, hH, hWH⟩
  exact ⟨fun i k => W (f i) k, fun k j => H k (g j),
    fun i k => hW (f i) k, fun k j => hH k (g j), fun i j => hWH (f i) (g j)⟩

/-- Reindexing rows and columns by equivalences preserves nonnegative rank exactly. -/
theorem nonnegRank_reindex {m n m' n' : ℕ} {M : Fin m → Fin n → ℝ}
    (e₁ : Fin m' ≃ Fin m) (e₂ : Fin n' ≃ Fin n) :
    nonnegRank (fun i j => M (e₁ i) (e₂ j)) = nonnegRank M := by
  have hset :
      {r : ℕ | HasNonnegFactorization (fun i j => M (e₁ i) (e₂ j)) r} =
        {r : ℕ | HasNonnegFactorization M r} := by
    ext r
    constructor
    · intro h
      have h' := hasNonnegFactorization_pullback e₁.symm e₂.symm h
      have heq : (fun i j => M (e₁ (e₁.symm i)) (e₂ (e₂.symm j))) = M := by
        funext i j
        simp only [Equiv.apply_symm_apply]
      rwa [heq] at h'
    · intro h
      exact hasNonnegFactorization_pullback e₁ e₂ h
  simp only [nonnegRank, hset]

end RegularPolygonRank
