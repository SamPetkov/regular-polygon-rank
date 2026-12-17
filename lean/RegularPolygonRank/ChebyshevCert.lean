/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RegularPolygonRank.SlackMatrix

/-!
# Certified Chebyshev Root Isolation and Exact Slack-Determinant Enclosures

This file formalizes the exact zero-float Chebyshev interval arithmetic underlying
Pillar 3 of the paper verifier (`gen_exact_signs.py` and `verify_nr01_certificates.py`),
directly over `ℝ` with zero floating-point arithmetic and pure kernel reduction:

1. Exact Chebyshev identities `Q_k(2 cos θ) sin θ = sin((k + 1) θ)` and
   `C_k(2 cos θ) = 2 cos(k θ)`, together with Pillar 3's reflected slack formula
   `2 c_n(t) = C_1(2 cos(π/n)) - C_{min(2t+1, 2n-(2t+1))}(2 cos(π/n))`.
2. Root isolation of `2 cos(π/n)` via Jordan's inequality (`Real.mul_le_sin`) and the sign
   change of `Q_{n-1}` on `(2 - 16/n², 2)` — needing no Sturm theorem and no decimal
   approximation of `π`.
3. Linear-time homogenized integer evaluation `chebH` and outward-rounded scaled integer
   interval arithmetic (`ivSub`, `ivMulScaled`, `ivHalf`, `ivChebC`, `ivSlackProfile`,
   `ivSlackDet`), all proved sound over `ℝ`.
4. Kernel-checked real-valued certifications of the paper's hardest minimal-gap positive
   determinant witnesses:
   - `34165 / 10^7 < Δ_27(2, 4, 8, 25) < 34166 / 10^7` (Pillar 3 benchmark B-15),
   - `18884426 / 10^10 < Δ_28(2, 4, 8, 26)` (order-28 minimum positive determinant),
   - `7875488 / 10^10 < Δ_29(2, 4, 8, 27)` (global positive determinant gap floor).
-/

namespace RegularPolygonRank

/-! ### 1. Real Chebyshev Polynomials `Q_k` and `C_k` -/

/-- Chebyshev polynomial of the second kind scaled as `Q_k(x) = U_k(x / 2)`. -/
def chebQ : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => x * chebQ (k + 1) x - chebQ k x

/-- Rescaled Chebyshev cosine polynomial `C_k(x) = 2 T_k(x / 2)`. -/
def chebC : ℕ → ℝ → ℝ
  | 0, _ => 2
  | 1, x => x
  | k + 2, x => x * chebC (k + 1) x - chebC k x

/-- Auxiliary pair induction for `Q_k(2 cos θ) sin θ = sin((k + 1) θ)`. -/
private lemma chebQ_two_cos_pair (θ : ℝ) :
    ∀ k : ℕ,
      chebQ k (2 * Real.cos θ) * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) ∧
      chebQ (k + 1) (2 * Real.cos θ) * Real.sin θ = Real.sin (((k + 2 : ℕ) : ℝ) * θ)
  | 0 => by
    constructor
    · simp [chebQ]
    · rw [chebQ]
      have h2 : ((2 : ℕ) : ℝ) * θ = θ + θ := by push_cast; ring
      rw [h2, Real.sin_add]
      ring
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := chebQ_two_cos_pair θ k
    refine ⟨ih2, ?_⟩
    rw [chebQ]
    have hstep :
        (2 * Real.cos θ * chebQ (k + 1) (2 * Real.cos θ) - chebQ k (2 * Real.cos θ)) *
            Real.sin θ =
          2 * Real.cos θ * (chebQ (k + 1) (2 * Real.cos θ) * Real.sin θ) -
            chebQ k (2 * Real.cos θ) * Real.sin θ := by ring
    rw [hstep, ih1, ih2]
    have hplus : (((k + 3 : ℕ) : ℝ) * θ) = (((k + 2 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
    have hminus : (((k + 1 : ℕ) : ℝ) * θ) = (((k + 2 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
    rw [hplus, hminus, Real.sin_add, Real.sin_sub]
    ring

/-- Exact trigonometric identity `Q_k(2 cos θ) sin θ = sin((k + 1) θ)`. -/
theorem chebQ_two_cos (k : ℕ) (θ : ℝ) :
    chebQ k (2 * Real.cos θ) * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) :=
  (chebQ_two_cos_pair θ k).1

/-- Auxiliary pair induction for `C_k(2 cos θ) = 2 cos(k θ)`. -/
private lemma chebC_two_cos_pair (θ : ℝ) :
    ∀ k : ℕ,
      chebC k (2 * Real.cos θ) = 2 * Real.cos ((k : ℝ) * θ) ∧
      chebC (k + 1) (2 * Real.cos θ) = 2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ)
  | 0 => by
    constructor <;> simp [chebC]
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := chebC_two_cos_pair θ k
    refine ⟨ih2, ?_⟩
    rw [chebC, ih1, ih2]
    have hplus : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
    have hminus : ((k : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
    rw [hplus, hminus, Real.cos_add, Real.cos_sub]
    ring

/-- Exact trigonometric identity `C_k(2 cos θ) = 2 cos(k θ)`. -/
theorem chebC_two_cos (k : ℕ) (θ : ℝ) :
    chebC k (2 * Real.cos θ) = 2 * Real.cos ((k : ℝ) * θ) :=
  (chebC_two_cos_pair θ k).1

/-- Reflected Chebyshev index `min(2t + 1, 2n - (2t + 1))` used in `gen_exact_signs.py`. -/
def refIdx (n t : ℕ) : ℕ :=
  if 2 * t + 1 ≤ n then 2 * t + 1 else 2 * n - (2 * t + 1)

/-- Exact Pillar-3 Chebyshev representation of the slack profile:
`2 c_n(t) = C_1(2 cos(π/n)) - C_{refIdx n t}(2 cos(π/n))` for `t < n`. -/
theorem slackProfile_eq_half_chebC_reflected {n t : ℕ} (hn : 0 < n) (ht : t < n) :
    2 * slackProfile n (t : ℤ) =
      chebC 1 (2 * Real.cos (Real.pi / (n : ℝ))) -
        chebC (refIdx n t) (2 * Real.cos (Real.pi / (n : ℝ))) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebC, chebC_two_cos]
  unfold slackProfile refIdx
  split_ifs with hle
  · have harg :
        ((2 * t + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)) =
          (2 * ((t : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ) := by
      push_cast
      ring
    rw [harg]
    ring
  · have hle2 : 2 * t + 1 ≤ 2 * n := by omega
    have hcast : ((2 * n - (2 * t + 1) : ℕ) : ℝ) = 2 * (n : ℝ) - (2 * (t : ℝ) + 1) := by
      rw [Nat.cast_sub hle2]
      push_cast
      ring
    have harg :
        ((2 * n - (2 * t + 1) : ℕ) : ℝ) * (Real.pi / (n : ℝ)) =
          -((2 * ((t : ℤ) : ℝ) + 1) * Real.pi / (n : ℝ)) + 2 * Real.pi := by
      rw [hcast]
      push_cast
      field_simp [hnr]
      ring
    rw [harg, cos_add_two_pi, Real.cos_neg]
    ring

/-! ### 2. Certified Root Isolation of `2 cos(π / n)` via `Q_{n-1}` -/

/-- By Jordan's inequality `sin(π / n) ≥ 2 / n`, we have `2 cos(2π / n) ≤ 2 - 16 / n²`. -/
theorem two_cos_two_pi_div_le {n : ℕ} (hn : 4 ≤ n) :
    2 * Real.cos (2 * Real.pi / (n : ℝ)) ≤ 2 - 16 / (n : ℝ) ^ 2 := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ0 : 0 ≤ Real.pi / (n : ℝ) := by positivity
  have hθ1 : Real.pi / (n : ℝ) ≤ Real.pi / 2 := by
    have hm : Real.pi / (n : ℝ) * (n : ℝ) = Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hjordan : 2 / Real.pi * (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi / (n : ℝ)) :=
    Real.mul_le_sin hθ0 hθ1
  have hsimp : 2 / Real.pi * (Real.pi / (n : ℝ)) = 2 / (n : ℝ) := by
    field_simp [ne_of_gt hpi, ne_of_gt hnr]
  rw [hsimp] at hjordan
  have h2n_nn : 0 ≤ 2 / (n : ℝ) := by positivity
  have hsq : (2 / (n : ℝ)) ^ 2 ≤ (Real.sin (Real.pi / (n : ℝ))) ^ 2 := by nlinarith
  have hcos2 : Real.cos (2 * Real.pi / (n : ℝ)) = 1 - 2 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 := by
    have hadd : 2 * Real.pi / (n : ℝ) = Real.pi / (n : ℝ) + Real.pi / (n : ℝ) := by ring
    rw [hadd, Real.cos_add]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
    nlinarith
  have hpow : 4 * (2 / (n : ℝ)) ^ 2 = 16 / (n : ℝ) ^ 2 := by ring
  rw [hcos2]
  linarith

/-- Any `x ∈ (2 - 16 / n², 2)` with `Q_{n-1}(x) < 0` lies strictly below `2 cos(π / n)`. -/
theorem chebQ_root_lower_bound {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx_lo : 2 - 16 / (n : ℝ) ^ 2 < x) (hx_hi : x < 2)
    (hQ : chebQ (n - 1) x < 0) :
    x < 2 * Real.cos (Real.pi / (n : ℝ)) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have h16 : 16 / (n : ℝ) ^ 2 ≤ 1 := by
    have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hm : 16 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 16 := div_mul_cancel₀ _ (ne_of_gt hnsq)
    nlinarith
  have hx_ge : -1 ≤ x / 2 := by linarith
  have hx_le : x / 2 ≤ 1 := by linarith
  set θ : ℝ := Real.arccos (x / 2)
  have hcosθ : Real.cos θ = x / 2 := Real.cos_arccos hx_ge hx_le
  have h2cosθ : 2 * Real.cos θ = x := by linarith
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg (x / 2)
  have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi (x / 2)
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne hθ_nn ?_
    intro h0
    rw [← h0, Real.cos_zero] at hcosθ
    linarith
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos θ := by
    have h2c := two_cos_two_pi_div_le hn
    linarith
  have hθ_lt_2pi_n : θ < 2 * Real.pi / (n : ℝ) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hcos_lt
      exact lt_irrefl _ hcos_lt
    · have h0 : 0 ≤ 2 * Real.pi / (n : ℝ) := by positivity
      have hanti := Real.cos_lt_cos_of_nonneg_of_le_pi h0 hθ_pi hlt
      linarith
  have h2pi_n_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hm : 2 * Real.pi / (n : ℝ) * (n : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt_2pi_n h2pi_n_lt_pi)
  have hcheb : chebQ (n - 1) x * Real.sin θ = Real.sin ((n : ℝ) * θ) := by
    rw [← h2cosθ, chebQ_two_cos (n - 1) θ]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
  have hsin_neg : Real.sin ((n : ℝ) * θ) < 0 := by
    rw [← hcheb]
    exact mul_neg_of_neg_of_pos hQ hsinθ
  have hpi_lt_nθ : Real.pi < (n : ℝ) * θ := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ Real.sin ((n : ℝ) * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle
    linarith
  have hpi_n_lt_θ : Real.pi / (n : ℝ) < θ := by
    have hm : Real.pi / (n : ℝ) * (n : ℝ) = Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hcos_final : Real.cos θ < Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ_pi hpi_n_lt_θ
  linarith

/-- Any `x ∈ (2 - 16 / n², 2)` with `Q_{n-1}(x) > 0` lies strictly above `2 cos(π / n)`. -/
theorem chebQ_root_upper_bound {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx_lo : 2 - 16 / (n : ℝ) ^ 2 < x) (hx_hi : x < 2)
    (hQ : 0 < chebQ (n - 1) x) :
    2 * Real.cos (Real.pi / (n : ℝ)) < x := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have h16 : 16 / (n : ℝ) ^ 2 ≤ 1 := by
    have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hm : 16 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 16 := div_mul_cancel₀ _ (ne_of_gt hnsq)
    nlinarith
  have hx_ge : -1 ≤ x / 2 := by linarith
  have hx_le : x / 2 ≤ 1 := by linarith
  set θ : ℝ := Real.arccos (x / 2)
  have hcosθ : Real.cos θ = x / 2 := Real.cos_arccos hx_ge hx_le
  have h2cosθ : 2 * Real.cos θ = x := by linarith
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg (x / 2)
  have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi (x / 2)
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne hθ_nn ?_
    intro h0
    rw [← h0, Real.cos_zero] at hcosθ
    linarith
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos θ := by
    have h2c := two_cos_two_pi_div_le hn
    linarith
  have hθ_lt_2pi_n : θ < 2 * Real.pi / (n : ℝ) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hcos_lt
      exact lt_irrefl _ hcos_lt
    · have h0 : 0 ≤ 2 * Real.pi / (n : ℝ) := by positivity
      have hanti := Real.cos_lt_cos_of_nonneg_of_le_pi h0 hθ_pi hlt
      linarith
  have h2pi_n_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hm : 2 * Real.pi / (n : ℝ) * (n : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt_2pi_n h2pi_n_lt_pi)
  have hcheb : chebQ (n - 1) x * Real.sin θ = Real.sin ((n : ℝ) * θ) := by
    rw [← h2cosθ, chebQ_two_cos (n - 1) θ]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
  have hsin_pos : 0 < Real.sin ((n : ℝ) * θ) := by
    rw [← hcheb]
    exact mul_pos hQ hsinθ
  have hnθ_lt_2pi : (n : ℝ) * θ < 2 * Real.pi := by
    have hm : 2 * Real.pi / (n : ℝ) * (n : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hnθ_lt_pi : (n : ℝ) * θ < Real.pi := by
    by_contra hge
    push Not at hge
    set u : ℝ := (n : ℝ) * θ - Real.pi
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hupi : u ≤ Real.pi := by dsimp [u]; linarith
    have hsinu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 hupi
    have hshift : Real.sin ((n : ℝ) * θ) = -Real.sin u := by
      have heq : (n : ℝ) * θ = u + Real.pi := by dsimp [u]; ring
      rw [heq, Real.sin_add, Real.cos_pi, Real.sin_pi]
      ring
    linarith
  have hθ_lt_pi_n : θ < Real.pi / (n : ℝ) := by
    have hm : Real.pi / (n : ℝ) * (n : ℝ) = Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hpi_n_le_pi : Real.pi / (n : ℝ) ≤ Real.pi := by
    have hm : Real.pi / (n : ℝ) * (n : ℝ) = Real.pi := div_mul_cancel₀ _ (ne_of_gt hnr)
    nlinarith
  have hcos_final : Real.cos (Real.pi / (n : ℝ)) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ_nn hpi_n_le_pi hθ_lt_pi_n
  linarith

/-! ### 3. Linear-Time Homogenized Integer Evaluation `chebH` -/

/-- Linear-time pair recurrence for homogenized Chebyshev values `q^k Q_k(p / q)`. -/
def chebHPair (p q2 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, p)
  | k + 1 =>
    let prev := chebHPair p q2 k
    (prev.2, p * prev.2 - q2 * prev.1)

/-- Homogenized integer evaluation `chebH k p q = q^k Q_k(p / q)` in `O(k)` integer ops. -/
def chebH (k : ℕ) (p q : ℤ) : ℤ := (chebHPair p (q * q) k).1

private lemma chebHPair_spec (p q : ℤ) (hq : (q : ℝ) ≠ 0) :
    ∀ k : ℕ,
      ((chebHPair p (q * q) k).1 : ℝ) = (q : ℝ) ^ k * chebQ k ((p : ℝ) / (q : ℝ)) ∧
      ((chebHPair p (q * q) k).2 : ℝ) = (q : ℝ) ^ (k + 1) * chebQ (k + 1) ((p : ℝ) / (q : ℝ))
  | 0 => by
    constructor
    · simp [chebHPair, chebQ]
    · simp only [chebHPair, chebQ, zero_add, pow_one]
      field_simp [hq]
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := chebHPair_spec p q hq k
    refine ⟨ih2, ?_⟩
    simp only [chebHPair, chebQ]
    push_cast
    rw [ih1, ih2]
    field_simp [hq]
    ring

/-- Exact correspondence `chebH k p q = q^k Q_k(p / q)`. -/
theorem chebH_spec (k : ℕ) (p q : ℤ) (hq : (q : ℝ) ≠ 0) :
    (chebH k p q : ℝ) = (q : ℝ) ^ k * chebQ k ((p : ℝ) / (q : ℝ)) :=
  (chebHPair_spec p q hq k).1

/-! ### 4. Outward-Rounded Scaled Integer Interval Arithmetic -/

/-- Interval enclosure predicate at positive integer scale `q`: `iv.1 / q ≤ x ≤ iv.2 / q`. -/
def IvContains (q : ℤ) (iv : ℤ × ℤ) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ (q : ℝ) * x ∧ (q : ℝ) * x ≤ (iv.2 : ℝ)

/-- Outward-rounded subtraction of scaled intervals. -/
def ivSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)

/-- Outward-rounded scaled multiplication `[a/q] * [b/q]` rounded outward to scale `q`. -/
def ivMulScaled (q : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo / q, (hi + q - 1) / q)

/-- Outward-rounded halving `[a / 2]` of a scaled interval. -/
def ivHalf (a : ℤ × ℤ) : ℤ × ℤ := (a.1 / 2, (a.2 + 1) / 2)

/-- Linear-time pair recurrence for outward-rounded Chebyshev cosine intervals `C_k`. -/
def ivChebCPair (q : ℤ) (x : ℤ × ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((2 * q, 2 * q), x)
  | k + 1 =>
    let prev := ivChebCPair q x k
    (prev.2, ivSub (ivMulScaled q x prev.2) prev.1)

/-- Outward-rounded interval enclosure of `C_k(x)` at scale `q`. -/
def ivChebC (q : ℤ) (x : ℤ × ℤ) (k : ℕ) : ℤ × ℤ := (ivChebCPair q x k).1

/-- Outward-rounded interval enclosure of `c_n(t)` at scale `q`. -/
def ivSlackProfile (n : ℕ) (q : ℤ) (x : ℤ × ℤ) (t : ℕ) : ℤ × ℤ :=
  ivHalf (ivSub x (ivChebC q x (refIdx n t)))

/-- Outward-rounded interval enclosure of `Δ_n(t₁, t₂, t₃, t₄)` at scale `q`. -/
def ivSlackDet (n : ℕ) (q : ℤ) (x : ℤ × ℤ) (t₁ t₂ t₃ t₄ : ℕ) : ℤ × ℤ :=
  ivSub
    (ivMulScaled q (ivSlackProfile n q x t₁) (ivSlackProfile n q x t₂))
    (ivMulScaled q (ivSlackProfile n q x t₃) (ivSlackProfile n q x t₄))

private lemma int_mul_ediv_le (a q : ℤ) (hq : 0 < q) : q * (a / q) ≤ a := by
  have h1 := Int.mul_ediv_add_emod a q
  have h2 := Int.emod_nonneg a (ne_of_gt hq)
  linarith

private lemma int_le_mul_ceil_ediv (a q : ℤ) (hq : 0 < q) : a ≤ q * ((a + q - 1) / q) := by
  have h1 := Int.mul_ediv_add_emod (a + q - 1) q
  have h2 := Int.emod_lt_of_pos (a + q - 1) hq
  have h2' : (a + q - 1) % q ≤ q - 1 := by omega
  linarith

private lemma mul_ge_of_corners {L a₁ a₂ b₁ b₂ X Y : ℝ}
    (ha₁ : a₁ ≤ X) (ha₂ : X ≤ a₂) (hb₁ : b₁ ≤ Y) (hb₂ : Y ≤ b₂)
    (h11 : L ≤ a₁ * b₁) (h12 : L ≤ a₁ * b₂) (h21 : L ≤ a₂ * b₁) (h22 : L ≤ a₂ * b₂) :
    L ≤ X * Y := by
  by_cases hY : 0 ≤ Y
  · have hXY : a₁ * Y ≤ X * Y := by nlinarith
    by_cases ha : 0 ≤ a₁
    · have : a₁ * b₁ ≤ a₁ * Y := by nlinarith
      linarith
    · have : a₁ * b₂ ≤ a₁ * Y := by nlinarith
      linarith
  · have hXY : a₂ * Y ≤ X * Y := by nlinarith
    by_cases ha : 0 ≤ a₂
    · have : a₂ * b₁ ≤ a₂ * Y := by nlinarith
      linarith
    · have : a₂ * b₂ ≤ a₂ * Y := by nlinarith
      linarith

private lemma mul_le_of_corners {U a₁ a₂ b₁ b₂ X Y : ℝ}
    (ha₁ : a₁ ≤ X) (ha₂ : X ≤ a₂) (hb₁ : b₁ ≤ Y) (hb₂ : Y ≤ b₂)
    (h11 : a₁ * b₁ ≤ U) (h12 : a₁ * b₂ ≤ U) (h21 : a₂ * b₁ ≤ U) (h22 : a₂ * b₂ ≤ U) :
    X * Y ≤ U := by
  by_cases hY : 0 ≤ Y
  · have hXY : X * Y ≤ a₂ * Y := by nlinarith
    by_cases ha : 0 ≤ a₂
    · have : a₂ * Y ≤ a₂ * b₂ := by nlinarith
      linarith
    · have : a₂ * Y ≤ a₂ * b₁ := by nlinarith
      linarith
  · have hXY : X * Y ≤ a₁ * Y := by nlinarith
    by_cases ha : 0 ≤ a₁
    · have : a₁ * Y ≤ a₁ * b₂ := by nlinarith
      linarith
    · have : a₁ * Y ≤ a₁ * b₁ := by nlinarith
      linarith

lemma ivSub_sound {q : ℤ} {a b : ℤ × ℤ} {x y : ℝ}
    (ha : IvContains q a x) (hb : IvContains q b y) :
    IvContains q (ivSub a b) (x - y) := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  constructor <;> dsimp [ivSub] <;> push_cast <;> linarith

lemma ivMulScaled_sound {q : ℤ} (hq : 0 < q) {a b : ℤ × ℤ} {x y : ℝ}
    (ha : IvContains q a x) (hb : IvContains q b y) :
    IvContains q (ivMulScaled q a b) (x * y) := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set p1 : ℤ := a.1 * b.1
  set p2 : ℤ := a.1 * b.2
  set p3 : ℤ := a.2 * b.1
  set p4 : ℤ := a.2 * b.2
  set lo : ℤ := min (min p1 p2) (min p3 p4)
  set hi : ℤ := max (max p1 p2) (max p3 p4)
  have hlo1 : (lo : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by
    have : lo ≤ p1 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact_mod_cast this
  have hlo2 : (lo : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by
    have : lo ≤ p2 := le_trans (min_le_left _ _) (min_le_right _ _)
    exact_mod_cast this
  have hlo3 : (lo : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by
    have : lo ≤ p3 := le_trans (min_le_right _ _) (min_le_left _ _)
    exact_mod_cast this
  have hlo4 : (lo : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
    have : lo ≤ p4 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast this
  have hhi1 : (a.1 : ℝ) * (b.1 : ℝ) ≤ (hi : ℝ) := by
    have : p1 ≤ hi := le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast this
  have hhi2 : (a.1 : ℝ) * (b.2 : ℝ) ≤ (hi : ℝ) := by
    have : p2 ≤ hi := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hhi3 : (a.2 : ℝ) * (b.1 : ℝ) ≤ (hi : ℝ) := by
    have : p3 ≤ hi := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast this
  have hhi4 : (a.2 : ℝ) * (b.2 : ℝ) ≤ (hi : ℝ) := by
    have : p4 ≤ hi := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast this
  have hprod_lo : (lo : ℝ) ≤ ((q : ℝ) * x) * ((q : ℝ) * y) :=
    mul_ge_of_corners ha1 ha2 hb1 hb2 hlo1 hlo2 hlo3 hlo4
  have hprod_hi : ((q : ℝ) * x) * ((q : ℝ) * y) ≤ (hi : ℝ) :=
    mul_le_of_corners ha1 ha2 hb1 hb2 hhi1 hhi2 hhi3 hhi4
  have hdiv_lo : (q : ℝ) * ((lo / q : ℤ) : ℝ) ≤ (lo : ℝ) := by
    exact_mod_cast int_mul_ediv_le lo q hq
  have hdiv_hi : (hi : ℝ) ≤ (q : ℝ) * (((hi + q - 1) / q : ℤ) : ℝ) := by
    exact_mod_cast int_le_mul_ceil_ediv hi q hq
  have hqxy : ((q : ℝ) * x) * ((q : ℝ) * y) = (q : ℝ) * ((q : ℝ) * (x * y)) := by ring
  constructor
  · change ((lo / q : ℤ) : ℝ) ≤ (q : ℝ) * (x * y)
    nlinarith
  · change (q : ℝ) * (x * y) ≤ (((hi + q - 1) / q : ℤ) : ℝ)
    nlinarith

lemma ivHalf_sound {q : ℤ} {a : ℤ × ℤ} {y : ℝ}
    (ha : IvContains q a (2 * y)) :
    IvContains q (ivHalf a) y := by
  rcases ha with ⟨ha1, ha2⟩
  have hlo : (2 : ℝ) * ((a.1 / 2 : ℤ) : ℝ) ≤ (a.1 : ℝ) := by
    exact_mod_cast int_mul_ediv_le a.1 2 (by omega)
  have hhi : (a.2 : ℝ) ≤ (2 : ℝ) * (((a.2 + 1) / 2 : ℤ) : ℝ) := by
    have h := int_le_mul_ceil_ediv a.2 2 (by omega)
    have heq : a.2 + 2 - 1 = a.2 + 1 := by omega
    rw [heq] at h
    exact_mod_cast h
  constructor <;> dsimp [ivHalf] <;> linarith

private lemma ivChebCPair_sound {q : ℤ} (hq : 0 < q) {x : ℤ × ℤ} {r : ℝ}
    (hx : IvContains q x r) :
    ∀ k : ℕ,
      IvContains q (ivChebCPair q x k).1 (chebC k r) ∧
      IvContains q (ivChebCPair q x k).2 (chebC (k + 1) r)
  | 0 => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [ivChebCPair, chebC]; push_cast; linarith
    · dsimp [ivChebCPair, chebC]; push_cast; linarith
    · simpa only [ivChebCPair, chebC] using hx
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := ivChebCPair_sound hq hx k
    refine ⟨ih2, ?_⟩
    exact ivSub_sound (ivMulScaled_sound hq hx ih2) ih1

lemma ivChebC_sound {q : ℤ} (hq : 0 < q) {x : ℤ × ℤ} {r : ℝ}
    (hx : IvContains q x r) (k : ℕ) :
    IvContains q (ivChebC q x k) (chebC k r) :=
  (ivChebCPair_sound hq hx k).1

lemma ivSlackProfile_sound {n t : ℕ} (hn : 0 < n) (ht : t < n)
    {q : ℤ} (hq : 0 < q) {x : ℤ × ℤ}
    (hx : IvContains q x (2 * Real.cos (Real.pi / (n : ℝ)))) :
    IvContains q (ivSlackProfile n q x t) (slackProfile n (t : ℤ)) := by
  apply ivHalf_sound
  rw [slackProfile_eq_half_chebC_reflected hn ht, chebC]
  exact ivSub_sound hx (ivChebC_sound hq hx (refIdx n t))

lemma ivSlackDet_sound {n t₁ t₂ t₃ t₄ : ℕ} (hn : 0 < n)
    (ht₁ : t₁ < n) (ht₂ : t₂ < n) (ht₃ : t₃ < n) (ht₄ : t₄ < n)
    {q : ℤ} (hq : 0 < q) {x : ℤ × ℤ}
    (hx : IvContains q x (2 * Real.cos (Real.pi / (n : ℝ)))) :
    IvContains q (ivSlackDet n q x t₁ t₂ t₃ t₄)
      (slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ)) := by
  unfold ivSlackDet slackDet
  exact ivSub_sound
    (ivMulScaled_sound hq (ivSlackProfile_sound hn ht₁ hq hx) (ivSlackProfile_sound hn ht₂ hq hx))
    (ivMulScaled_sound hq (ivSlackProfile_sound hn ht₃ hq hx) (ivSlackProfile_sound hn ht₄ hq hx))

/-! ### 5. Master Soundness Bridge and Certified Pillar-3 Gap Witnesses -/

/-- Master certification theorem: pure integer checks on `(lo, hi, q)` soundly certify
`IvContains q (lo, hi) (2 cos(π / n))` over `ℝ`. -/
theorem cheb_root_enclosure_of_int {n : ℕ} (hn : 4 ≤ n)
    (lo hi q : ℤ) (hq : 0 < q)
    (hlo_lb : (2 * (n : ℤ) * (n : ℤ) - 16) * q < (n : ℤ) * (n : ℤ) * lo)
    (hlo_hi : lo < hi) (hhi_ub : hi < 2 * q)
    (hQ_lo : chebH (n - 1) lo q < 0) (hQ_hi : 0 < chebH (n - 1) hi q) :
    IvContains q (lo, hi) (2 * Real.cos (Real.pi / (n : ℝ))) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo_lb_r : (2 * (n : ℝ) * (n : ℝ) - 16) * (q : ℝ) < (n : ℝ) * (n : ℝ) * (lo : ℝ) := by
    exact_mod_cast hlo_lb
  have hlo_hi_r : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlo_hi
  have hhi_ub_r : (hi : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hhi_ub
  have hlo_gt : 2 - 16 / (n : ℝ) ^ 2 < (lo : ℝ) / (q : ℝ) := by
    have hL : (2 - 16 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (q : ℝ)) =
        (2 * (n : ℝ) * (n : ℝ) - 16) * (q : ℝ) := by
      field_simp [ne_of_gt hnr]
    have hR : ((lo : ℝ) / (q : ℝ)) * ((n : ℝ) ^ 2 * (q : ℝ)) =
        (n : ℝ) * (n : ℝ) * (lo : ℝ) := by
      field_simp [ne_of_gt hqr]
    have hpos : 0 < (n : ℝ) ^ 2 * (q : ℝ) := by positivity
    nlinarith
  have hhi_lt : (hi : ℝ) / (q : ℝ) < 2 := by
    have hm : (hi : ℝ) / (q : ℝ) * (q : ℝ) = (hi : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqr)
    nlinarith
  have hlo_lt_hi : (lo : ℝ) / (q : ℝ) < (hi : ℝ) / (q : ℝ) := by
    have hm1 : (lo : ℝ) / (q : ℝ) * (q : ℝ) = (lo : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqr)
    have hm2 : (hi : ℝ) / (q : ℝ) * (q : ℝ) = (hi : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqr)
    nlinarith
  have hQ_lo_r : chebQ (n - 1) ((lo : ℝ) / (q : ℝ)) < 0 := by
    have hsp := chebH_spec (n - 1) lo q (ne_of_gt hqr)
    have hneg : (chebH (n - 1) lo q : ℝ) < 0 := by exact_mod_cast hQ_lo
    have hpow : 0 < (q : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hQ_hi_r : 0 < chebQ (n - 1) ((hi : ℝ) / (q : ℝ)) := by
    have hsp := chebH_spec (n - 1) hi q (ne_of_gt hqr)
    have hpos : (0 : ℝ) < (chebH (n - 1) hi q : ℝ) := by exact_mod_cast hQ_hi
    have hpow : 0 < (q : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hroot_lo := chebQ_root_lower_bound hn hlo_gt (lt_trans hlo_lt_hi hhi_lt) hQ_lo_r
  have hroot_hi := chebQ_root_upper_bound hn (lt_trans hlo_gt hlo_lt_hi) hhi_lt hQ_hi_r
  have hm1 : (lo : ℝ) / (q : ℝ) * (q : ℝ) = (lo : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqr)
  have hm2 : (hi : ℝ) / (q : ℝ) * (q : ℝ) = (hi : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqr)
  constructor <;> nlinarith

/-- Certifies a strict rational lower bound `num / den < Δ_n(t₁, t₂, t₃, t₄)` over `ℝ`
purely from integer Chebyshev and interval checks. -/
theorem slackDet_gt_rat_of_chebCert {n : ℕ} (hn : 4 ≤ n)
    (lo hi q : ℤ) (hq : 0 < q)
    (hlo_lb : (2 * (n : ℤ) * (n : ℤ) - 16) * q < (n : ℤ) * (n : ℤ) * lo)
    (hlo_hi : lo < hi) (hhi_ub : hi < 2 * q)
    (hQ_lo : chebH (n - 1) lo q < 0) (hQ_hi : 0 < chebH (n - 1) hi q)
    (t₁ t₂ t₃ t₄ : ℕ) (ht₁ : t₁ < n) (ht₂ : t₂ < n) (ht₃ : t₃ < n) (ht₄ : t₄ < n)
    (num den : ℤ) (hden : 0 < den)
    (hcheck : num * q < den * (ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).1) :
    (num : ℝ) / (den : ℝ) < slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ) := by
  have hx := cheb_root_enclosure_of_int hn lo hi q hq hlo_lb hlo_hi hhi_ub hQ_lo hQ_hi
  have hiv := ivSlackDet_sound (by omega) ht₁ ht₂ ht₃ ht₄ hq hx
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hchk : (num : ℝ) * (q : ℝ) < (den : ℝ) * ((ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).1 : ℝ) := by
    exact_mod_cast hcheck
  have hden_iv :
      (den : ℝ) * ((ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).1 : ℝ) ≤
        (den : ℝ) * ((q : ℝ) * slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ)) :=
    mul_le_mul_of_nonneg_left hiv.1 (le_of_lt hdenr)
  have hnum_lt : (num : ℝ) < (den : ℝ) * slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ) := by
    nlinarith
  have hm : (num : ℝ) / (den : ℝ) * (den : ℝ) = (num : ℝ) := div_mul_cancel₀ _ (ne_of_gt hdenr)
  nlinarith

/-- Certifies a strict rational upper bound `Δ_n(t₁, t₂, t₃, t₄) < num / den` over `ℝ`
purely from integer Chebyshev and interval checks. -/
theorem slackDet_lt_rat_of_chebCert {n : ℕ} (hn : 4 ≤ n)
    (lo hi q : ℤ) (hq : 0 < q)
    (hlo_lb : (2 * (n : ℤ) * (n : ℤ) - 16) * q < (n : ℤ) * (n : ℤ) * lo)
    (hlo_hi : lo < hi) (hhi_ub : hi < 2 * q)
    (hQ_lo : chebH (n - 1) lo q < 0) (hQ_hi : 0 < chebH (n - 1) hi q)
    (t₁ t₂ t₃ t₄ : ℕ) (ht₁ : t₁ < n) (ht₂ : t₂ < n) (ht₃ : t₃ < n) (ht₄ : t₄ < n)
    (num den : ℤ) (hden : 0 < den)
    (hcheck : den * (ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).2 < num * q) :
    slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ) < (num : ℝ) / (den : ℝ) := by
  have hx := cheb_root_enclosure_of_int hn lo hi q hq hlo_lb hlo_hi hhi_ub hQ_lo hQ_hi
  have hiv := ivSlackDet_sound (by omega) ht₁ ht₂ ht₃ ht₄ hq hx
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hchk : (den : ℝ) * ((ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).2 : ℝ) < (num : ℝ) * (q : ℝ) := by
    exact_mod_cast hcheck
  have hden_iv :
      (den : ℝ) * ((q : ℝ) * slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ)) ≤
        (den : ℝ) * ((ivSlackDet n q (lo, hi) t₁ t₂ t₃ t₄).2 : ℝ) :=
    mul_le_mul_of_nonneg_left hiv.2 (le_of_lt hdenr)
  have hlt_num : (den : ℝ) * slackDet n (t₁ : ℤ) (t₂ : ℤ) (t₃ : ℤ) (t₄ : ℤ) < (num : ℝ) := by
    nlinarith
  have hm : (num : ℝ) / (den : ℝ) * (den : ℝ) = (num : ℝ) := div_mul_cancel₀ _ (ne_of_gt hdenr)
  nlinarith

/-- Scale `2^52` used for kernel-checked exact Chebyshev interval certifications. -/
private def q52 : ℤ := 4503599627370496

/-- Accumulator form of `chebHPair` for linear-time `norm_num` evaluation without thunk duplication. -/
private def chebHLoop (p q2 : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | k + 1, a, b => chebHLoop p q2 k b (p * b - q2 * a)

private lemma chebHLoop_zero (p q2 a b : ℤ) : chebHLoop p q2 0 a b = a := rfl

private lemma chebHLoop_step (p q2 : ℤ) {k : ℕ} (hk : k ≠ 0) (a b : ℤ) :
    chebHLoop p q2 k a b = chebHLoop p q2 (k - 1) b (p * b - q2 * a) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m => rfl

private lemma chebHLoop_spec (p q2 : ℤ) :
    ∀ (k i : ℕ), chebHLoop p q2 k (chebHPair p q2 i).1 (chebHPair p q2 i).2 =
      (chebHPair p q2 (i + k)).1
  | 0, i => by simp [chebHLoop]
  | k + 1, i => by
    have hstep : chebHPair p q2 (i + 1) =
        ((chebHPair p q2 i).2, p * (chebHPair p q2 i).2 - q2 * (chebHPair p q2 i).1) := rfl
    rw [chebHLoop]
    have hrec := chebHLoop_spec p q2 k (i + 1)
    rw [hstep] at hrec
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rwa [hidx] at hrec

private lemma chebH_eq_loop (k : ℕ) (p q : ℤ) :
    chebH k p q = chebHLoop p (q * q) k 1 p := by
  have h := chebHLoop_spec p (q * q) k 0
  simpa only [chebHPair, chebH, Nat.zero_add] using h.symm

/-- Accumulator form of `ivChebCPair` for linear-time `norm_num` evaluation without thunk duplication. -/
private def ivChebCLoop (q : ℤ) (x : ℤ × ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, a, _ => a
  | k + 1, a, b => ivChebCLoop q x k b (ivSub (ivMulScaled q x b) a)

private lemma ivChebCLoop_zero (q : ℤ) (x a b : ℤ × ℤ) :
    ivChebCLoop q x 0 a b = a := rfl

private lemma ivChebCLoop_step (q : ℤ) (x : ℤ × ℤ) {k : ℕ} (hk : k ≠ 0) (a b : ℤ × ℤ) :
    ivChebCLoop q x k a b =
      ivChebCLoop q x (k - 1) b
        (min (min (x.1 * b.1) (x.1 * b.2)) (min (x.2 * b.1) (x.2 * b.2)) / q - a.2,
         (max (max (x.1 * b.1) (x.1 * b.2)) (max (x.2 * b.1) (x.2 * b.2)) + q - 1) / q - a.1) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m => rfl

private lemma ivChebCLoop_spec (q : ℤ) (x : ℤ × ℤ) :
    ∀ (k i : ℕ), ivChebCLoop q x k (ivChebCPair q x i).1 (ivChebCPair q x i).2 =
      (ivChebCPair q x (i + k)).1
  | 0, i => by simp [ivChebCLoop]
  | k + 1, i => by
    have hstep : ivChebCPair q x (i + 1) =
        ((ivChebCPair q x i).2,
          ivSub (ivMulScaled q x (ivChebCPair q x i).2) (ivChebCPair q x i).1) := rfl
    rw [ivChebCLoop]
    have hrec := ivChebCLoop_spec q x k (i + 1)
    rw [hstep] at hrec
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rwa [hidx] at hrec

private lemma ivChebC_eq_loop (q : ℤ) (x : ℤ × ℤ) (k : ℕ) :
    ivChebC q x k = ivChebCLoop q x k (2 * q, 2 * q) x := by
  have h := ivChebCLoop_spec q x k 0
  simpa only [ivChebCPair, ivChebC, Nat.zero_add] using h.symm

/-- Pillar 3 benchmark B-15 certified directly over `ℝ` (zero float, pure kernel reduction):
`3.4165 × 10⁻³ < Δ_27(2, 4, 8, 25) < 3.4166 × 10⁻³`. -/
theorem slackDet_27_2_4_8_25_bounds :
    (34165 : ℝ) / 10000000 < slackDet 27 2 4 8 25 ∧
    slackDet 27 2 4 8 25 < (34166 : ℝ) / 10000000 := by
  have hQ_lo : chebH (27 - 1) 8946295795633395 q52 < 0 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hQ_hi : 0 < chebH (27 - 1) 8946295795633397 q52 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hdet : ivSlackDet 27 q52 (8946295795633395, 8946295795633397) 2 4 8 25 =
      (15386807454983, 15386807613327) := by
    unfold ivSlackDet ivSlackProfile
    simp only [refIdx, ivChebC_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [ivChebCLoop_step _ _ (by decide)]; dsimp only; norm_num [min_def, max_def]; try rw [ivChebCLoop_zero])
    dsimp only [ivHalf, ivSub, ivMulScaled]
    norm_num [min_def, max_def]
  constructor
  · simpa using slackDet_gt_rat_of_chebCert (n := 27) (by omega)
      8946295795633395 8946295795633397 q52 (by decide)
      (by decide) (by decide) (by decide) hQ_lo hQ_hi
      2 4 8 25 (by omega) (by omega) (by omega) (by omega)
      34165 10000000 (by decide) (by rw [hdet]; decide)
  · simpa using slackDet_lt_rat_of_chebCert (n := 27) (by omega)
      8946295795633395 8946295795633397 q52 (by decide)
      (by decide) (by decide) (by decide) hQ_lo hQ_hi
      2 4 8 25 (by omega) (by omega) (by omega) (by omega)
      34166 10000000 (by decide) (by rw [hdet]; decide)

/-- Pillar 3 order-28 minimum positive slack determinant certified directly over `ℝ`:
`1.8884426 × 10⁻³ < Δ_28(2, 4, 8, 26)`. -/
theorem slackDet_28_2_4_8_26_gt :
    (18884426 : ℝ) / 10000000000 < slackDet 28 2 4 8 26 := by
  have hQ_lo : chebH (28 - 1) 8950563876377438 q52 < 0 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hQ_hi : 0 < chebH (28 - 1) 8950563876377440 q52 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hdet : ivSlackDet 28 q52 (8950563876377438, 8950563876377440) 2 4 8 26 =
      (8504789822778, 8504789968892) := by
    unfold ivSlackDet ivSlackProfile
    simp only [refIdx, ivChebC_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [ivChebCLoop_step _ _ (by decide)]; dsimp only; norm_num [min_def, max_def]; try rw [ivChebCLoop_zero])
    dsimp only [ivHalf, ivSub, ivMulScaled]
    norm_num [min_def, max_def]
  simpa using slackDet_gt_rat_of_chebCert (n := 28) (by omega)
    8950563876377438 8950563876377440 q52 (by decide)
    (by decide) (by decide) (by decide) hQ_lo hQ_hi
    2 4 8 26 (by omega) (by omega) (by omega) (by omega)
    18884426 10000000000 (by decide) (by rw [hdet]; decide)

/-- Pillar 3 global positive slack-determinant gap floor (`n = 29`) certified directly over `ℝ`:
`7.875488 × 10⁻⁴ < Δ_29(2, 4, 8, 27)`. -/
theorem slackDet_29_2_4_8_27_gt :
    (7875488 : ℝ) / 10000000000 < slackDet 29 2 4 8 27 := by
  have hQ_lo : chebH (29 - 1) 8954398666790480 q52 < 0 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hQ_hi : 0 < chebH (29 - 1) 8954398666790481 q52 := by
    rw [chebH_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [chebHLoop_step _ _ (by decide)]; norm_num)
    rw [chebHLoop_zero]
    norm_num
  have hdet : ivSlackDet 29 q52 (8954398666790480, 8954398666790481) 2 4 8 27 =
      (3546804585965, 3546804664378) := by
    unfold ivSlackDet ivSlackProfile
    simp only [refIdx, ivChebC_eq_loop]
    dsimp only [q52]
    norm_num
    repeat (rw [ivChebCLoop_step _ _ (by decide)]; dsimp only; norm_num [min_def, max_def]; try rw [ivChebCLoop_zero])
    dsimp only [ivHalf, ivSub, ivMulScaled]
    norm_num [min_def, max_def]
  simpa using slackDet_gt_rat_of_chebCert (n := 29) (by omega)
    8954398666790480 8954398666790481 q52 (by decide)
    (by decide) (by decide) (by decide) hQ_lo hQ_hi
    2 4 8 27 (by omega) (by omega) (by omega) (by omega)
    7875488 10000000000 (by decide) (by rw [hdet]; decide)

end RegularPolygonRank
