/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RegularPolygonRank.ChebyshevCert
import RegularPolygonRank.Obstruction

/-!
# Exact Combinatorial Capacities, Positive Controls, and End-to-End Cycle Refutation

This file formalizes key exact finite witnesses bundled in `paper/anc/` and `repro_bundle/`:

1. **McMullen Dual Upper Bound Theorem capacities** `F(m, d)` (Pillar 4): all 8 capacity
   values used to constrain lift dimensions (`F(9,2)=9`, `F(9,3)=14`, `F(8,4)=20`,
   `F(9,4)=27`, `F(8,5)=20`, `F(9,5)=30`, `F(10,4)=35`, `F(10,5)=42`).
2. **Dimension-4 modular primitive roots** (`exact_rerun_log.txt`): all 7 primitive `n`-th
   roots modulo `p` used in the `S_16` positive control and two-pass dimension-4 certificates
   for `n = 25, 26, 27`.
3. **Sphere 146 positive control (`S_24`)** (`realizations_322_Q5.json`, `spheres_d5_v9.txt`,
   `check_polytope_catalog_alignment.py`):
   - exact positive-weight rational Gale nullspace identity `[1 | V]^T diag(w) G = 0`,
   - exact closed simplicial 4-pseudomanifold verification (28 5-bit facets, all 9 vertices
     used, every 4-bit ridge contained in exactly 2 facets),
   - exact embedding of the 24-cycle survivor into Sphere 146, exact `24 × 24` support match
     with `S_24`, and exact bijection with the symbolic VGG `S_24` support masks.
4. **End-to-end real-valued refutation of polytopal 29-cycle #0** (`exact_cycles_29.log`,
   line 1): connects the concrete 29-cycle witness, its `k = 0` 2-singleton pair
   `(0, 15)` and `(2, 17)`, an exact proof of `0 < Δ_29(14, 14, 12, 16)` over `ℝ`, and
   `no_slack_limiting_factorization_of_singleton_det_pos` to rule out both exact rank-9
   factorizations and all limiting degenerations with Cycle #0's support pattern.
5. **Conditional exact-rank assembly (`25 ≤ n ≤ 32`)**: combines the unconditional Lean
   upper bound `rank₊(S_n) ≤ 10` with an explicit lower-bound hypothesis
   `¬ HasNonnegFactorization (slackMatrix n) 9` (making the external C++/SAT trust boundary
   completely explicit).
-/

namespace RegularPolygonRank

/-! ### 1. McMullen Dual Upper Bound Theorem Capacities (Pillar 4) -/

/-- Maximum vertex count `F(m, d)` of a `d`-polytope with `m` facets (McMullen Dual UBT). -/
def dualUbtF (m d : ℕ) : ℕ :=
  let a := d / 2
  if d % 2 = 1 then 2 * Nat.choose (m - a - 1) a
  else Nat.choose (m - a) a + Nat.choose (m - a - 1) (a - 1)

theorem dualUbtF_9_2 : dualUbtF 9 2 = 9 := by decide
theorem dualUbtF_9_3 : dualUbtF 9 3 = 14 := by decide
theorem dualUbtF_8_4 : dualUbtF 8 4 = 20 := by decide
theorem dualUbtF_9_4 : dualUbtF 9 4 = 27 := by decide
theorem dualUbtF_8_5 : dualUbtF 8 5 = 20 := by decide
theorem dualUbtF_9_5 : dualUbtF 9 5 = 30 := by decide
theorem dualUbtF_10_4 : dualUbtF 10 4 = 35 := by decide
theorem dualUbtF_10_5 : dualUbtF 10 5 = 42 := by decide

/-! ### 2. Dimension-4 Modular Primitive Roots (`exact_rerun_log.txt`) -/

/-- Modular exponentiation computed in bounded arithmetic for fast kernel reduction. -/
def powMod (base exp mod : ℕ) : ℕ :=
  match exp with
  | 0 => 1 % mod
  | e + 1 => (base * powMod base e mod) % mod

lemma powMod_eq (base exp mod : ℕ) : powMod base exp mod = base ^ exp % mod := by
  induction exp with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih]
    rw [pow_succ, Nat.mul_comm (base ^ e) base, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Predicate asserting that `r` is a primitive `n`-th root of unity modulo `p`. -/
def IsPrimNthRootMod (n p r : ℕ) : Prop :=
  0 < n ∧ 1 < p ∧ r ^ n % p = 1 ∧ ∀ k : Fin n, 0 < k.val → r ^ k.val % p ≠ 1

lemma isPrimNthRootMod_of_powMod {n p r : ℕ}
    (hn : 0 < n) (hp : 1 < p)
    (h1 : powMod r n p = 1)
    (h2 : ∀ k : Fin n, 0 < k.val → powMod r k.val p ≠ 1) :
    IsPrimNthRootMod n p r := by
  refine ⟨hn, hp, ?_, ?_⟩
  · rwa [← powMod_eq]
  · intro k hk
    have h := h2 k hk
    rwa [← powMod_eq]

theorem primRoot_s16_97 : IsPrimNthRootMod 16 97 8 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n27_109 : IsPrimNthRootMod 27 109 81 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n27_163 : IsPrimNthRootMod 27 163 64 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n26_157 : IsPrimNthRootMod 26 157 64 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n26_313 : IsPrimNthRootMod 26 313 269 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n25_151 : IsPrimNthRootMod 25 151 125 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

theorem primRoot_n25_251 : IsPrimNthRootMod 25 251 64 :=
  isPrimNthRootMod_of_powMod (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Bitmask Helpers and Sphere 146 Positive Control (`S_24`) -/

/-- Test whether bit `k` is set in natural number mask `m`. -/
def bitAt (m k : ℕ) : Bool := (m / (2 ^ k)) % 2 == 1

/-- Number of set bits among the 9 low bits `0..8` of `m`. -/
def popcount9 (m : ℕ) : ℕ :=
  m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 + (m / 16) % 2 +
  (m / 32) % 2 + (m / 64) % 2 + (m / 128) % 2 + (m / 256) % 2

/-- Number of shared bits among `0..8` of `a` and `b`. -/
def interCount9 (a b : ℕ) : ℕ := popcount9 (a &&& b)

/-- Positive integer rescaling weights `w ∈ ℤ_{>0}^9` certifying the rational Gale transform
`[1 | V]^T diag(w) G = 0` for Sphere 146 (`realizations_322_Q5.json`, entry `"146"`). -/
def sphere146Weights : List ℤ :=
  [13022, 35011, 17997, 10, 10, 10000, 10, 10, 10]

/-- Exact integer matrix `diag(w) · [1 | V]` for Sphere 146 (`realizations_322_Q5.json`,
entry `"146"`), obtained by multiplying each row of `[1 | V]` by its positive weight `w_i`. -/
def sphere146WeightedA : List (List ℤ) :=
  [ [13022, -20, 38, 13000, -11, -10],
    [35011, 10, -24, 35000, 33, 22],
    [17997, -35, -15, 18000, 26, 34],
    [10, 10, 0, 0, 0, 0],
    [10, 0, 10, 0, 0, 0],
    [10000, 0, 0, 10000, 0, 0],
    [10, 0, 0, 0, 10, 0],
    [10, 0, 0, 0, 0, 10],
    [10, 0, 0, 0, 0, 0] ]

/-- Exact integer Gale matrix `G ∈ ℤ^{9 × 3}` for Sphere 146 (`realizations_322_Q5.json`). -/
def sphere146Gale : List (List ℤ) :=
  [ [10, 0, 0],
    [0, 10, 0],
    [0, 0, 10],
    [20, -10, 35],
    [-38, 24, 15],
    [-13, -35, -18],
    [11, -33, -26],
    [10, -22, -34],
    [-25, 30, 13] ]

private lemma sum_fin9_int (f : Fin 9 → ℤ) :
    (∑ i : Fin 9, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ +
      f ⟨6, by omega⟩ + f ⟨7, by omega⟩ + f ⟨8, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ +
    (f ⟨3, by omega⟩ + (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ +
    (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ + f ⟨8, by omega⟩))))))) = _
  ring

/-- Exact positive-weight Gale nullspace identity `[1 | V]^T diag(w) G = 0` for Sphere 146. -/
theorem sphere146_gale_nullspace :
    (∀ i : Fin 9, 0 < sphere146Weights.getD i.val 0) ∧
    (∀ (j : Fin 6) (c : Fin 3),
      (∑ i : Fin 9,
        (sphere146WeightedA.getD i.val []).getD j.val 0 *
          (sphere146Gale.getD i.val []).getD c.val 0) = 0) := by
  constructor
  · decide
  · intro j c
    rw [sum_fin9_int]
    revert j c
    decide

/-- The 28 5-vertex facets of Sphere 146 (`spheres_d5_v9.txt`, 0-indexed line 146). -/
def sphere146Facets : List ℕ :=
  [117, 118, 121, 122, 181, 182, 185, 186, 206, 214, 218, 334, 341, 345,
   357, 358, 361, 362, 398, 405, 409, 421, 422, 425, 426, 460, 468, 472]

/-- Sphere 146 is a closed simplicial 4-pseudomanifold on all 9 vertices with 28 distinct
5-vertex facets, where every 4-vertex ridge lies in exactly 2 facets. -/
theorem sphere146_closed_pseudomanifold :
    sphere146Facets.length = 28 ∧
    (∀ i : Fin 28,
      let f := sphere146Facets.getD i.val 0
      f < 512 ∧ popcount9 f = 5) ∧
    (∀ i j : Fin 28, i ≠ j →
      sphere146Facets.getD i.val 0 ≠ sphere146Facets.getD j.val 0) ∧
    (∀ v : Fin 9, ∃ i : Fin 28, bitAt (sphere146Facets.getD i.val 0) v.val = true) ∧
    (∀ (i : Fin 28) (v : Fin 9),
      let f := sphere146Facets.getD i.val 0
      bitAt f v.val = true →
      let ridge := f - 2 ^ v.val
      (sphere146Facets.countP (fun g => (ridge &&& g) == ridge)) = 2) := by
  decide

/-- Surviving 24-cycle on Sphere 146 for the `S_24` positive control (`exact_rerun_log.txt`). -/
def cycS146 : List ℕ :=
  [117, 341, 357, 358, 334, 362, 361, 345, 121, 122, 218, 186,
   185, 409, 425, 426, 398, 422, 421, 405, 181, 182, 214, 118]

/-- Symbolic VGG `S_24` row support bitmasks `A_24` (`check_polytope_catalog_alignment.py`). -/
def vggA24 : List ℕ :=
  [106, 170, 298, 282, 154, 90, 86, 150, 278, 294, 166, 102,
   101, 165, 293, 277, 149, 85, 89, 153, 281, 297, 169, 105]

/-- Symbolic VGG `S_24` column support bitmasks `B_24` (`check_polytope_catalog_alignment.py`). -/
def vggB24 : List ℕ :=
  [404, 277, 85, 197, 101, 293, 417, 297, 105, 201, 89, 281,
   408, 282, 90, 202, 106, 298, 418, 294, 102, 198, 86, 278]

/-- Explicit `S_9` factor permutation aligning VGG `S_24` with Sphere 146 (`shift = 4`). -/
def s146Perm : List ℕ := [2, 3, 7, 6, 4, 8, 1, 5, 0]

/-- Complete certification of the `S_24` Sphere-146 positive control:
1. All 24 cycle facets are distinct and belong to Sphere 146's 28 facets;
2. Every consecutive ridge has 4 vertices;
3. The induced `(A, B)` masks match the exact `S_24` zero-pattern on all 576 cells;
4. Under `s146Perm` and cyclic shift `4`, the masks agree bit-for-bit with `(vggA24, vggB24)`. -/
theorem cycS146_embedded_and_support_exact :
    cycS146.length = 24 ∧
    (∀ i : Fin 24, cycS146.getD i.val 0 ∈ sphere146Facets) ∧
    (∀ i j : Fin 24, i ≠ j → cycS146.getD i.val 0 ≠ cycS146.getD j.val 0) ∧
    (∀ i : Fin 24,
      interCount9 (cycS146.getD i.val 0) (cycS146.getD ((i.val + 1) % 24) 0) = 4) ∧
    (∀ i j : Fin 24,
      let edge := cycS146.getD i.val 0 &&& cycS146.getD ((i.val + 1) % 24) 0
      let vert := 511 - cycS146.getD j.val 0
      ((edge &&& vert) ≠ 0) ↔ (j.val ≠ i.val ∧ j.val ≠ (i.val + 1) % 24)) ∧
    (∀ (i : Fin 24) (k : Fin 9),
      let ii := (i.val + 4) % 24
      let pk := s146Perm.getD k.val 0
      (bitAt (cycS146.getD ii 0) pk && bitAt (cycS146.getD ((ii + 1) % 24) 0) pk) =
        bitAt (vggA24.getD i.val 0) k.val ∧
      (!bitAt (cycS146.getD ii 0) pk) = bitAt (vggB24.getD i.val 0) k.val) := by
  decide

/-! ### 4. End-to-End Real-Valued Refutation of Polytopal 29-Cycle #0 -/

/-- The 29 facets of polytopal 29-cycle #0 (`paper/anc/exact_cycles_29.log`, line 1,
embedded in certified 30-facet Sphere 11). -/
def cycle0Facets : List ℕ :=
  [241, 211, 403, 433, 309, 279, 55, 115, 227, 234, 171, 299, 425, 395, 410,
   218, 220, 468, 372, 364, 302, 110, 118, 94, 286, 412, 460, 488, 496]

/-- Induced row (ridge) support predicate `E[i] = T[i] ∩ T[i + 1]` for Cycle #0. -/
def cycle0RowSupport (i : Fin 29) (k : Fin 9) : Prop :=
  bitAt (cycle0Facets.getD i.val 0) k.val = true ∧
  bitAt (cycle0Facets.getD ((i.val + 1) % 29) 0) k.val = true

/-- Induced column (complement) support predicate `B[j] = ~T[j]` for Cycle #0. -/
def cycle0ColSupport (j : Fin 29) (k : Fin 9) : Prop :=
  bitAt (cycle0Facets.getD j.val 0) k.val = false

/-- Cycle #0 consists of 29 distinct 5-vertex facets whose consecutive intersections are
all 4-vertex ridges. -/
theorem cycle0_valid :
    cycle0Facets.length = 29 ∧
    (∀ i : Fin 29,
      let f := cycle0Facets.getD i.val 0
      f < 512 ∧ popcount9 f = 5) ∧
    (∀ i j : Fin 29, i ≠ j →
      cycle0Facets.getD i.val 0 ≠ cycle0Facets.getD j.val 0) ∧
    (∀ i : Fin 29,
      interCount9 (cycle0Facets.getD i.val 0) (cycle0Facets.getD ((i.val + 1) % 29) 0) = 4) := by
  decide

/-- Cell `(0, 15)` of Cycle #0 is a `k = 0` singleton. -/
lemma cycle0_singleton_1 :
    ∀ k : Fin 9,
      cycle0RowSupport ⟨0, by omega⟩ k ∧ cycle0ColSupport ⟨15, by omega⟩ k →
      k = ⟨0, by omega⟩ := by
  unfold cycle0RowSupport cycle0ColSupport
  decide

/-- Cell `(2, 17)` of Cycle #0 is a `k = 0` singleton. -/
lemma cycle0_singleton_2 :
    ∀ k : Fin 9,
      cycle0RowSupport ⟨2, by omega⟩ k ∧ cycle0ColSupport ⟨17, by omega⟩ k →
      k = ⟨0, by omega⟩ := by
  unfold cycle0RowSupport cycle0ColSupport
  decide

/-- Exact algebraic positivity over `ℝ` of Cycle #0's determinant witness:
`Δ_29(14, 14, 12, 16) = c_29(14)² - c_29(12)² > 0`. -/
theorem slackDet_29_14_14_12_16_pos : 0 < slackDet 29 14 14 12 16 := by
  unfold slackDet
  have hpal : slackProfile 29 16 = slackProfile 29 12 := by
    have h := slackProfile_palindromic 29 12
    have h16 : ((29 : ℕ) : ℤ) - 1 - 12 = 16 := by decide
    rw [h16] at h
    exact h
  have hpi : 0 < Real.pi := Real.pi_pos
  have h14 : slackProfile 29 14 = Real.cos (Real.pi / 29) + 1 := by
    unfold slackProfile
    push_cast
    have harg : (2 * (14 : ℝ) + 1) * Real.pi / 29 = Real.pi := by ring
    rw [harg, Real.cos_pi]
    ring
  have h12 : slackProfile 29 12 =
      Real.cos (Real.pi / 29) - Real.cos (25 * Real.pi / 29) := by
    unfold slackProfile
    push_cast
    have harg : (2 * (12 : ℝ) + 1) * Real.pi / 29 = 25 * Real.pi / 29 := by ring
    rw [harg]
  have hcos : Real.cos Real.pi < Real.cos (25 * Real.pi / 29) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
  rw [Real.cos_pi] at hcos
  have hlt : slackProfile 29 12 < slackProfile 29 14 := by linarith
  have hpos : 0 < slackProfile 29 12 :=
    slackProfile_pos_of_mem_Icc (n := 29) (by omega) (by omega) (by omega)
  rw [hpal]
  nlinarith

/-- End-to-end real-valued refutation of polytopal 29-cycle #0 (including all limiting
degenerations): no sequence of rank-9 nonnegative factorizations respecting Cycle #0's
support pattern can converge entrywise to `S_29`. -/
theorem cycle0_no_rank9_limiting_factorization :
    ¬ ∃ Mseq : ℕ → Fin 29 → Fin 29 → ℝ,
        (∀ s : ℕ, ∃ W H, FactorizationRespectsSupport (Mseq s) W H
          cycle0RowSupport cycle0ColSupport) ∧
        (∀ i j, SeqConverges (fun s => Mseq s i j) (slackMatrix 29 i j)) := by
  apply no_slack_limiting_factorization_of_singleton_det_pos
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨2, by omega⟩)
    (j₁ := ⟨15, by omega⟩) (j₂ := ⟨17, by omega⟩)
    (k := ⟨0, by omega⟩)
    cycle0_singleton_1 cycle0_singleton_2
  dsimp only
  have h1 : (((0 : ℕ) : ℤ) - ((15 : ℕ) : ℤ)) % ((29 : ℕ) : ℤ) = 14 := by decide
  have h2 : (((2 : ℕ) : ℤ) - ((17 : ℕ) : ℤ)) % ((29 : ℕ) : ℤ) = 14 := by decide
  have h3 : (((0 : ℕ) : ℤ) - ((17 : ℕ) : ℤ)) % ((29 : ℕ) : ℤ) = 12 := by decide
  have h4 : (((2 : ℕ) : ℤ) - ((15 : ℕ) : ℤ)) % ((29 : ℕ) : ℤ) = 16 := by decide
  rw [h1, h2, h3, h4]
  exact slackDet_29_14_14_12_16_pos

/-- Corollary: no exact rank-9 nonnegative factorization of `S_29` respects Cycle #0's
support pattern. -/
theorem cycle0_no_rank9_factorization :
    ¬ ∃ (W : Fin 29 → Fin 9 → ℝ) (H : Fin 9 → Fin 29 → ℝ),
        FactorizationRespectsSupport (slackMatrix 29) W H
          cycle0RowSupport cycle0ColSupport := by
  rintro ⟨W, H, hfac⟩
  apply cycle0_no_rank9_limiting_factorization
  refine ⟨fun _ => slackMatrix 29, fun _ => ⟨W, H, hfac⟩, ?_⟩
  intro i j ε hε
  exact ⟨0, fun _ _ => by simp [hε]⟩

/-! ### 5. Conditional Exact-Rank Assembly (`25 ≤ n ≤ 32`) -/

/-- Exact rank-10 assembly with explicit trust boundary: combining the unconditional Lean
upper bound `rank₊(S_n) ≤ 10` (`UpperBound.lean`) with an exclusion of rank-9 factorizations
(established for `25 ≤ n ≤ 32` by the manuscript's geometric reduction and external C++/SAT
exhaustive searches) yields `rank₊(S_n) = 10`. -/
theorem nonnegRank_slackMatrix_eq_ten_of_no_rank_nine {n : ℕ}
    (hn₁ : 25 ≤ n) (hn₂ : n ≤ 32)
    (h_no_nine : ¬ HasNonnegFactorization (slackMatrix n) 9) :
    nonnegRank (slackMatrix n) = 10 := by
  apply nonnegRank_eq_of_bounds (hasNonnegFactorization_slackMatrix_ten hn₁ hn₂)
  intro r hr hfac
  exact h_no_nine (hasNonnegFactorization_mono hfac (by omega))

end RegularPolygonRank
