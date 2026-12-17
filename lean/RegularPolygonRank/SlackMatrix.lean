/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RegularPolygonRank.Defs

/-!
# Slack Matrix of the Regular `n`-Gon

This file defines the circulant slack profile
`c_n(t) = cos(π / n) - cos((2t + 1)π / n)` and the `n × n` slack matrix `S_n` of the
unit regular `n`-gon, together with:
- geometric equality with Euclidean vertex-to-edge distances,
- the exact product-to-sum identity `c_n(t) = 2 sin(tπ/n) sin((t+1)π/n)`,
- `n`-periodicity and exact palindromic symmetry `c_n(n - 1 - t) = c_n(t)`,
- nonnegativity and exact zero-pattern characterization (`S_n(i, j) = 0` iff
  `j = i` or `j = (i + 1) mod n`),
- the `2 × 2` slack determinant `Δ_n(t₁, t₂, t₃, t₄) = c_n(t₁) c_n(t₂) - c_n(t₃) c_n(t₄)`,
  its even-`n` palindromic zero family, and positivity when an off-diagonal entry vanishes.
-/

namespace RegularPolygonRank

/-- Elementary shift identity `cos(x + π) = -cos x`. -/
lemma cos_add_pi (x : ℝ) : Real.cos (x + Real.pi) = -Real.cos x := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
  ring

/-- Elementary `2π`-periodicity of cosine. -/
lemma cos_add_two_pi (x : ℝ) : Real.cos (x + 2 * Real.pi) = Real.cos x := by
  have h : x + 2 * Real.pi = (x + Real.pi) + Real.pi := by ring
  rw [h, cos_add_pi, cos_add_pi]
  ring

/-- Elementary `-2π`-periodicity of cosine. -/
lemma cos_sub_two_pi (x : ℝ) : Real.cos (x - 2 * Real.pi) = Real.cos x := by
  have h := cos_add_two_pi (x - 2 * Real.pi)
  have h2 : x - 2 * Real.pi + 2 * Real.pi = x := by ring
  rw [h2] at h
  exact h.symm

/-- Natural-multiple `2π`-periodicity of cosine. -/
lemma cos_add_nat_mul_two_pi (x : ℝ) :
    ∀ m : ℕ, Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x
  | 0 => by simp
  | m + 1 => by
    push_cast
    have h : x + ((m : ℝ) + 1) * (2 * Real.pi) =
        (x + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h, cos_add_two_pi, cos_add_nat_mul_two_pi x m]

/-- Negative natural-multiple `2π`-periodicity of cosine. -/
lemma cos_sub_nat_mul_two_pi (x : ℝ) :
    ∀ m : ℕ, Real.cos (x - (m : ℝ) * (2 * Real.pi)) = Real.cos x
  | 0 => by simp
  | m + 1 => by
    push_cast
    have h : x - ((m : ℝ) + 1) * (2 * Real.pi) =
        (x - (m : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by ring
    rw [h, cos_sub_two_pi, cos_sub_nat_mul_two_pi x m]

/-- Integer-multiple `2π`-periodicity of cosine. -/
lemma cos_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact cos_add_nat_mul_two_pi x m
  | negSucc m =>
    have h : x + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi) =
        x - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [h]
    exact cos_sub_nat_mul_two_pi x (m + 1)

/-- The regular `n`-gon circulant slack profile `c_n(t) = cos(π / n) - cos((2t + 1)π / n)`. -/
noncomputable def slackProfile (n : ℕ) (t : ℤ) : ℝ :=
  Real.cos (Real.pi / (n : ℝ)) - Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (n : ℝ))

/-- The `n × n` slack matrix `S_n` of the regular `n`-gon, with rows indexed by edges
and columns indexed by vertices: `S_n(i, j) = c_n(i - j)`. -/
noncomputable def slackMatrix (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => slackProfile n ((i.val : ℤ) - (j.val : ℤ))

/-- The `j`-th vertex of the unit regular `n`-gon on the unit circle. -/
noncomputable def regVertex (n : ℕ) (j : Fin n) : ℝ × ℝ :=
  (Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)),
   Real.sin (2 * (j.val : ℝ) * Real.pi / (n : ℝ)))

/-- The unit outward normal of the `i`-th edge of the unit regular `n`-gon
(connecting vertices `i` and `(i + 1) mod n`). -/
noncomputable def regEdgeNormal (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  (Real.cos ((2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ)),
   Real.sin ((2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ)))

/-- The `2 × 2` slack determinant `Δ_n(t₁, t₂, t₃, t₄) = c_n(t₁) c_n(t₂) - c_n(t₃) c_n(t₄)`. -/
noncomputable def slackDet (n : ℕ) (t₁ t₂ t₃ t₄ : ℤ) : ℝ :=
  slackProfile n t₁ * slackProfile n t₂ - slackProfile n t₃ * slackProfile n t₄

/-- `S_n(i, j)` equals the Euclidean slack `cos(π/n) - u_i · v_j` of vertex `v_j` with respect
to the supporting line of edge `i` of the unit regular `n`-gon. -/
theorem slackMatrix_eq_geom_distance (n : ℕ) (i j : Fin n) :
    slackMatrix n i j =
      Real.cos (Real.pi / (n : ℝ)) -
        ((regEdgeNormal n i).1 * (regVertex n j).1 +
         (regEdgeNormal n i).2 * (regVertex n j).2) := by
  unfold slackMatrix slackProfile regEdgeNormal regVertex
  have hsub := Real.cos_sub
    ((2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ))
    (2 * (j.val : ℝ) * Real.pi / (n : ℝ))
  have harg :
      (2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ) -
        2 * (j.val : ℝ) * Real.pi / (n : ℝ) =
      (2 * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) := by
    push_cast
    ring
  rw [← harg, hsub]

/-- Exact product-to-sum identity `c_n(t) = 2 sin(tπ / n) sin((t + 1)π / n)`. -/
theorem slackProfile_eq_two_mul_sin_mul_sin (n : ℕ) (t : ℤ) :
    slackProfile n t =
      2 * Real.sin ((t : ℝ) * Real.pi / (n : ℝ)) *
        Real.sin (((t : ℝ) + 1) * Real.pi / (n : ℝ)) := by
  let a : ℝ := ((t : ℝ) + 1) * Real.pi / (n : ℝ)
  let b : ℝ := (t : ℝ) * Real.pi / (n : ℝ)
  have h1 : Real.pi / (n : ℝ) = a - b := by dsimp [a, b]; ring
  have h2 : (2 * (t : ℝ) + 1) * Real.pi / (n : ℝ) = a + b := by dsimp [a, b]; ring
  unfold slackProfile
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- Exact `n`-periodicity of the slack profile: `c_n(t + k n) = c_n(t)`. -/
theorem slackProfile_add_mul_n (n : ℕ) (t k : ℤ) :
    slackProfile n (t + k * (n : ℤ)) = slackProfile n t := by
  by_cases hn : n = 0
  · subst hn
    simp [slackProfile]
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    unfold slackProfile
    have harg :
        (2 * ((t + k * (n : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) =
          (2 * (t : ℝ) + 1) * Real.pi / (n : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp [hnr]
      ring
    rw [harg, cos_add_int_mul_two_pi]

/-- Modular reduction invariance of the slack profile: `c_n(t mod n) = c_n(t)`. -/
theorem slackProfile_mod {n : ℕ} (t : ℤ) :
    slackProfile n (t % (n : ℤ)) = slackProfile n t := by
  have hsplit : t = t % (n : ℤ) + (t / (n : ℤ)) * (n : ℤ) := by
    calc
      t = (n : ℤ) * (t / (n : ℤ)) + t % (n : ℤ) := (Int.mul_ediv_add_emod t (n : ℤ)).symm
      _ = t % (n : ℤ) + (t / (n : ℤ)) * (n : ℤ) := by ring
  conv_rhs => rw [hsplit]
  exact (slackProfile_add_mul_n n (t % (n : ℤ)) (t / (n : ℤ))).symm

/-- Exact circulant form matching the repository's verifiers:
`S_n(i, j) = c_n((i - j) mod n)`. -/
theorem slackMatrix_circulant (n : ℕ) (i j : Fin n) :
    slackMatrix n i j = slackProfile n (((i.val : ℤ) - (j.val : ℤ)) % (n : ℤ)) :=
  (slackProfile_mod ((i.val : ℤ) - (j.val : ℤ))).symm

/-- Exact palindromic symmetry: `c_n(n - 1 - t) = c_n(t)` (Pillar 3). -/
theorem slackProfile_palindromic (n : ℕ) (t : ℤ) :
    slackProfile n ((n : ℤ) - 1 - t) = slackProfile n t := by
  by_cases hn : n = 0
  · subst hn
    simp [slackProfile]
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    unfold slackProfile
    have harg :
        (2 * (((n : ℤ) - 1 - t : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) =
          -((2 * (t : ℝ) + 1) * Real.pi / (n : ℝ)) + 2 * Real.pi := by
      push_cast
      field_simp [hnr]
      ring
    rw [harg, cos_add_two_pi, Real.cos_neg]

/-- `c_n(0) = 0`. -/
theorem slackProfile_zero (n : ℕ) : slackProfile n 0 = 0 := by
  unfold slackProfile
  simp

/-- `c_n(-1) = 0`. -/
theorem slackProfile_neg_one (n : ℕ) : slackProfile n (-1) = 0 := by
  unfold slackProfile
  have h : (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) = -(Real.pi / (n : ℝ)) := by
    push_cast
    ring
  rw [h, Real.cos_neg, sub_self]

/-- `c_n(n - 1) = 0`. -/
theorem slackProfile_pred (n : ℕ) : slackProfile n ((n : ℤ) - 1) = 0 := by
  have h := slackProfile_palindromic n 0
  have h0 : (n : ℤ) - 1 - 0 = (n : ℤ) - 1 := by omega
  rw [h0, slackProfile_zero] at h
  exact h

/-- The slack profile is nonnegative for every integer offset `t` whenever `n > 0`. -/
theorem slackProfile_nonneg {n : ℕ} (hn : 0 < n) (t : ℤ) : 0 ≤ slackProfile n t := by
  rw [← slackProfile_mod t]
  set r : ℤ := t % (n : ℤ)
  have hnz : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg t (ne_of_gt hnz)
  have hrn : r < (n : ℤ) := Int.emod_lt_of_pos t hnz
  have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr1' : (r : ℝ) + 1 ≤ (n : ℝ) := by
    have : r + 1 ≤ (n : ℤ) := by omega
    exact_mod_cast this
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 ≤ (r : ℝ) * Real.pi / (n : ℝ) := by positivity
  have ha1 : (r : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
    have hm : (r : ℝ) * Real.pi / (n : ℝ) * (n : ℝ) = (r : ℝ) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hb0 : 0 ≤ ((r : ℝ) + 1) * Real.pi / (n : ℝ) := by positivity
  have hb1 : ((r : ℝ) + 1) * Real.pi / (n : ℝ) ≤ Real.pi := by
    have hm : ((r : ℝ) + 1) * Real.pi / (n : ℝ) * (n : ℝ) = ((r : ℝ) + 1) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  rw [slackProfile_eq_two_mul_sin_mul_sin]
  have hs1 : 0 ≤ Real.sin ((r : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 ha1
  have hs2 : 0 ≤ Real.sin (((r : ℝ) + 1) * Real.pi / (n : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb0 hb1
  positivity

/-- The slack profile `c_n(t)` is strictly positive for every `1 ≤ t ≤ n - 2` (`n ≥ 3`). -/
theorem slackProfile_pos_of_mem_Icc {n : ℕ} (hn : 3 ≤ n) {t : ℤ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ (n : ℤ) - 2) : 0 < slackProfile n t := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht2r : (t : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast ht2
  have ha0 : 0 < (t : ℝ) * Real.pi / (n : ℝ) := by
    have hm : (t : ℝ) * Real.pi / (n : ℝ) * (n : ℝ) = (t : ℝ) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have ha1 : (t : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
    have hm : (t : ℝ) * Real.pi / (n : ℝ) * (n : ℝ) = (t : ℝ) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hb0 : 0 < ((t : ℝ) + 1) * Real.pi / (n : ℝ) := by
    have hm : ((t : ℝ) + 1) * Real.pi / (n : ℝ) * (n : ℝ) = ((t : ℝ) + 1) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hb1 : ((t : ℝ) + 1) * Real.pi / (n : ℝ) < Real.pi := by
    have hm : ((t : ℝ) + 1) * Real.pi / (n : ℝ) * (n : ℝ) = ((t : ℝ) + 1) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  rw [slackProfile_eq_two_mul_sin_mul_sin]
  have hs1 : 0 < Real.sin ((t : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi ha0 ha1
  have hs2 : 0 < Real.sin (((t : ℝ) + 1) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hb0 hb1
  positivity

/-- The regular `n`-gon slack matrix `S_n` is entrywise nonnegative for every `n > 0`. -/
theorem slackMatrix_nonneg {n : ℕ} (hn : 0 < n) : IsNonnegMatrix (slackMatrix n) :=
  fun i j => slackProfile_nonneg hn ((i.val : ℤ) - (j.val : ℤ))

/-- Exact zero-pattern characterization of `S_n` (`n ≥ 3`): `S_n(i, j) = 0` iff vertex `j`
is one of the two endpoints `i` or `(i + 1) mod n` of edge `i`. -/
theorem slackMatrix_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    slackMatrix n i j = 0 ↔ j.val = i.val ∨ j.val = (i.val + 1) % n := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  unfold slackMatrix
  by_cases hji : j.val ≤ i.val
  · set t : ℤ := (i.val : ℤ) - (j.val : ℤ)
    have ht0 : 0 ≤ t := by omega
    have htn : t ≤ (n : ℤ) - 1 := by omega
    by_cases ht_eq0 : t = 0
    · have hjeq : j.val = i.val := by omega
      rw [ht_eq0, slackProfile_zero]
      simp [hjeq]
    · by_cases ht_eq_last : t = (n : ℤ) - 1
      · have hi_last : i.val + 1 = n := by omega
        have hj0 : j.val = 0 := by omega
        have hmod : (i.val + 1) % n = 0 := by rw [hi_last, Nat.mod_self]
        rw [ht_eq_last, slackProfile_pred]
        simp [hj0, hmod]
      · have hpos : 0 < slackProfile n t :=
          slackProfile_pos_of_mem_Icc hn (by omega) (by omega)
        have hne_i : j.val ≠ i.val := by omega
        have hne_next : j.val ≠ (i.val + 1) % n := by
          by_cases hil : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hil]
            omega
          · have hi_eq : i.val + 1 = n := by omega
            rw [hi_eq, Nat.mod_self]
            omega
        constructor
        · intro h0; linarith
        · rintro (h | h)
          · exact absurd h hne_i
          · exact absurd h hne_next
  · have hij : i.val < j.val := by omega
    set t' : ℤ := (i.val : ℤ) - (j.val : ℤ) + (n : ℤ)
    have hshift : slackProfile n ((i.val : ℤ) - (j.val : ℤ)) = slackProfile n t' := by
      have h := slackProfile_add_mul_n n ((i.val : ℤ) - (j.val : ℤ)) 1
      simpa [t'] using h.symm
    rw [hshift]
    have hnext_lt : i.val + 1 < n := by omega
    have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hnext_lt
    by_cases ht_last : t' = (n : ℤ) - 1
    · have hjeq : j.val = i.val + 1 := by omega
      rw [ht_last, slackProfile_pred]
      simp [hmod, hjeq]
    · have hpos : 0 < slackProfile n t' :=
        slackProfile_pos_of_mem_Icc hn (by omega) (by omega)
      have hne_i : j.val ≠ i.val := by omega
      have hne_next : j.val ≠ (i.val + 1) % n := by rw [hmod]; omega
      constructor
      · intro h0; linarith
      · rintro (h | h)
        · exact absurd h hne_i
        · exact absurd h hne_next

/-- Exact strict-positivity support characterization of `S_n` (`n ≥ 3`). -/
theorem slackMatrix_pos_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    0 < slackMatrix n i j ↔ j.val ≠ i.val ∧ j.val ≠ (i.val + 1) % n := by
  have hnn : 0 ≤ slackMatrix n i j := slackMatrix_nonneg (by omega) i j
  constructor
  · intro hpos
    have hne : slackMatrix n i j ≠ 0 := ne_of_gt hpos
    rw [ne_eq, slackMatrix_eq_zero_iff hn] at hne
    push Not at hne
    exact hne
  · rintro ⟨h1, h2⟩
    have hne : slackMatrix n i j ≠ 0 := by
      rw [ne_eq, slackMatrix_eq_zero_iff hn]
      rintro (h | h)
      · exact h1 h
      · exact h2 h
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- Exact palindromic zero family of `Δ_{2m}`: for any even `n = 2m`,
`Δ_{2m}(t₁, t₂, 2m - 1 - t₁, 2m - 1 - t₂) = 0`. -/
theorem slackDet_even_palindromic_zero (m : ℕ) (t₁ t₂ : ℤ) :
    slackDet (2 * m) t₁ t₂ (2 * (m : ℤ) - 1 - t₁) (2 * (m : ℤ) - 1 - t₂) = 0 := by
  unfold slackDet
  have h1 := slackProfile_palindromic (2 * m) t₁
  have h2 := slackProfile_palindromic (2 * m) t₂
  push_cast at h1 h2
  rw [h1, h2, sub_self]

/-- Whenever both diagonal slack entries are strictly positive (`1 ≤ t₁, t₂ ≤ n - 2`) and at least
one off-diagonal offset hits a canonical zero (`t₃ ∈ {0, n - 1}` or `t₄ ∈ {0, n - 1}`),
the `2 × 2` slack determinant `Δ_n(t₁, t₂, t₃, t₄)` is strictly positive. In particular, this
certifies the minimal-gap witness `(1, 1, 0, 2)` for `n = 24, 25, 26, 27`. -/
theorem slackDet_pos_of_zero_offdiag {n : ℕ} (hn : 3 ≤ n) {t₁ t₂ t₃ t₄ : ℤ}
    (ht₁_lo : 1 ≤ t₁) (ht₁_hi : t₁ ≤ (n : ℤ) - 2)
    (ht₂_lo : 1 ≤ t₂) (ht₂_hi : t₂ ≤ (n : ℤ) - 2)
    (hoff : t₃ = 0 ∨ t₃ = (n : ℤ) - 1 ∨ t₄ = 0 ∨ t₄ = (n : ℤ) - 1) :
    0 < slackDet n t₁ t₂ t₃ t₄ := by
  unfold slackDet
  have hp1 : 0 < slackProfile n t₁ := slackProfile_pos_of_mem_Icc hn ht₁_lo ht₁_hi
  have hp2 : 0 < slackProfile n t₂ := slackProfile_pos_of_mem_Icc hn ht₂_lo ht₂_hi
  have hzero : slackProfile n t₃ * slackProfile n t₄ = 0 := by
    rcases hoff with rfl | rfl | rfl | rfl
    · rw [slackProfile_zero, zero_mul]
    · rw [slackProfile_pred, zero_mul]
    · rw [slackProfile_zero, mul_zero]
    · rw [slackProfile_pred, mul_zero]
  rw [hzero, sub_zero]
  exact mul_pos hp1 hp2

end RegularPolygonRank
