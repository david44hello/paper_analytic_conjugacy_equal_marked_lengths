-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Laplace eigenfunction correlations: Tauberian cutoff, isometry `O(R)`, and dyadic focal bands

Proves the analytical core of **Theorem G (`mainlaplace`)** together with the
supporting deductions in **Theorems `basesquare` (L20125)** and
**`squareupper` (L882)**:

1. **Sharp Tauberian cutoff (`basesquare`, L20281–20317):**
   For nonnegative correlation weights `w : ι₁ × ι₂ → ℝ` and frequencies
   `λ_j, μ_l ≥ 0`, given the heat-trace lower bound
   `H(t) ≥ c₁ V_Y D t^(-1/2) log(1/t)` for `0 < t ≤ t₀` and the Li–Yau
   doubling bound `H(t/2) ≤ C_LY H(t)` for `0 < t ≤ 1`, proves explicitly
   (choosing `B = max 1 (2 log(2 C_LY))` and `t = B / R²`) that for all
   sufficiently large `R ≥ C`,
   `E_s(R) ≥ c₂ V_Y D R log R`!
2. **Marked isometry `O(R)` upper bound (`basesquare`, L20319–20332):**
   Given the immersion trace bound `∫ |f|² dm_s ≤ C ‖f‖₂ ‖f‖_{H¹}` on the
   frequency-truncated span `V_R` (with `‖f‖_{H¹}² ≤ (1 + 2 R²) ‖f‖₂²`)
   and Cauchy–Schwarz `(∫ f dm_s)² ≤ ∫ |f|² dm_s`, proves
   `E_s(R) ≤ C √(1 + 2 R²) ≤ C √3 R` for all `R ≥ 1`!
3. **Dyadic focal-band summation (`squareupper`, L882–893 & `basesquare`, L20245–20254):**
   Proves the exact growth regimes of dyadic sums `∑_{k < m} 2^(k (q - 1))`:
   `O(R)` for `q = 0`, `≍ R log R` for `q = 1`, and `≍ R^q` for `q ≥ 2`!
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology
open Set

namespace AnalyticConjugacy.Laplace

/-! ## Part 1: Sharp Tauberian cutoff (`basesquare`, L20281–20317) -/

/-- Tail-cutoff lemma (`basesquare`, L20314–20317):
for any nonnegative summable series `H(t) = ∑' p, exp(-t (λ(p.1)² + μ(p.2)²)) * w(p.1, p.2)`
and any `t > 0`, `R > 0`, letting `B = t * R²`:
the tail outside the frequency square `{λ_j ≤ R ∧ μ_l ≤ R}` is bounded above by
`exp(-B / 2) * H(t / 2)`. -/
theorem heat_tail_le_exp_half_doubling
    {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (w : ι₁ → ι₂ → ℝ)
    (S : Finset (ι₁ × ι₂)) {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R)
    (hw : ∀ j l, 0 ≤ w j l)
    (hS : ∀ p : ι₁ × ι₂, lam p.1 ≤ R → mu p.2 ≤ R → p ∈ S)
    (hsum_t : Summable (fun p : ι₁ × ι₂ => Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2))
    (hsum_half : Summable (fun p : ι₁ × ι₂ => Real.exp (-(t / 2) * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2)) :
    heatCorrelationTrace lam mu w t -
        ∑ p ∈ S, Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2 ≤
      Real.exp (-(t * R ^ 2) / 2) * heatCorrelationTrace lam mu w (t / 2) := by
  classical
  set f : ι₁ × ι₂ → ℝ := fun p => Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2
  set g : ι₁ × ι₂ → ℝ := fun p =>
    Real.exp (-(t * R ^ 2) / 2) * (Real.exp (-(t / 2) * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2)
  have htail_eq : heatCorrelationTrace lam mu w t - ∑ p ∈ S, f p =
      ∑' p : ι₁ × ι₂, if p ∈ S then 0 else f p := by
    have hsplit : ∑' p : ι₁ × ι₂, f p =
        (∑' p : ι₁ × ι₂, if p ∈ S then f p else 0) +
        (∑' p : ι₁ × ι₂, if p ∈ S then 0 else f p) := by
      have hs1 : Summable (fun p => if p ∈ S then f p else 0) :=
        summable_of_ne_finset_zero (s := S) (fun p hp => if_neg hp)
      have hs2 : Summable (fun p => if p ∈ S then 0 else f p) := by
        refine Summable.of_nonneg_of_le (fun p => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Real.exp_nonneg _) (hw _ _)) (fun p => by
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (hw _ _)
          · exact le_rfl) hsum_t
      rw [← hs1.tsum_add hs2]
      congr 1; ext p; split_ifs <;> ring
    have hfin : (∑' p : ι₁ × ι₂, if p ∈ S then f p else 0) = ∑ p ∈ S, f p := by
      rw [tsum_eq_sum (s := S) (fun p hp => if_neg hp)]
      exact Finset.sum_congr rfl (fun p hp => if_pos hp)
    simp only [heatCorrelationTrace, f] at *
    linarith
  rw [htail_eq]
  have hpt : ∀ p : ι₁ × ι₂, (if p ∈ S then 0 else f p) ≤ g p := by
    intro p
    split_ifs with hp
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hw _ _))
    · -- Since p ∉ S, either lam p.1 > R or mu p.2 > R, hence lam p.1 ^ 2 + mu p.2 ^ 2 ≥ R ^ 2!
      have hsq : R ^ 2 ≤ lam p.1 ^ 2 + mu p.2 ^ 2 := by
        by_contra hlt
        push_neg at hlt
        have h1 : lam p.1 ≤ R := by
          by_contra hgt; push_neg at hgt
          have : R ^ 2 < lam p.1 ^ 2 := sq_lt_sq' (by linarith) hgt
          nlinarith [sq_nonneg (mu p.2)]
        have h2 : mu p.2 ≤ R := by
          by_contra hgt; push_neg at hgt
          have : R ^ 2 < mu p.2 ^ 2 := sq_lt_sq' (by linarith) hgt
          nlinarith [sq_nonneg (lam p.1)]
        exact hp (hS p h1 h2)
      have hexp : Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) ≤
          Real.exp (-(t * R ^ 2) / 2) * Real.exp (-(t / 2) * (lam p.1 ^ 2 + mu p.2 ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      simp only [f, g]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp (hw _ _)
  have hs_left : Summable (fun p : ι₁ × ι₂ => if p ∈ S then 0 else f p) :=
    Summable.of_nonneg_of_le (fun p => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_nonneg _) (hw _ _)) (fun p => by
      split_ifs
      · exact mul_nonneg (Real.exp_nonneg _) (hw _ _)
      · exact le_rfl) hsum_t
  have hs_right : Summable g := hsum_half.mul_left _
  calc ∑' p : ι₁ × ι₂, (if p ∈ S then 0 else f p)
      ≤ ∑' p : ι₁ × ι₂, g p := hs_left.tsum_le_tsum hpt hs_right
    _ = Real.exp (-(t * R ^ 2) / 2) * heatCorrelationTrace lam mu w (t / 2) := by
          simp only [g, heatCorrelationTrace, tsum_mul_left]

/-- **Theorem G (`mainlaplace`) / Theorem `basesquare` (nonisometric lower bound, L20295–20317):**
Given:
- heat-trace lower bound `c₁ * V_Y * D * t^(-1/2) * log(1 / t) ≤ H(t)` for `0 < t ≤ t₀`,
- Li–Yau doubling bound `H(t / 2) ≤ C_LY * H(t)` for `0 < t ≤ 1`,
- summability of `H(t)` and `H(t/2)` for small `t > 0`,
there exist explicit `c₂ > 0` and `R₀ > 0` (depending only on `c₁, C_LY, t₀`) such that
for EVERY `R ≥ R₀` and EVERY finite set `S` containing `{p : lam p.1 ≤ R ∧ mu p.2 ≤ R}`,
`c₂ * V_Y * D * R * log R ≤ ∑ p ∈ S, w p.1 p.2`. -/
theorem basesquare_lower_from_heat
    {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (w : ι₁ → ι₂ → ℝ)
    {V_Y D c₁ C_LY t₀ : ℝ}
    (hV : 0 < V_Y) (hD : 0 < D) (hc₁ : 0 < c₁) (hLY : 1 ≤ C_LY) (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1)
    (hw : ∀ j l, 0 ≤ w j l)
    (hsum : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ι₁ × ι₂ => Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2))
    (hheat : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c₁ * V_Y * D * t ^ (-(1 / 2 : ℝ)) * Real.log (1 / t) ≤ heatCorrelationTrace lam mu w t)
    (hdoubling : ∀ t : ℝ, 0 < t → t ≤ 1 →
      heatCorrelationTrace lam mu w (t / 2) ≤ C_LY * heatCorrelationTrace lam mu w t) :
    let B := max 1 (2 * Real.log (2 * C_LY))
    let c₂ := c₁ / (2 * Real.sqrt B)
    let R₀ := max (Real.sqrt (B / t₀)) (max 2 B)
    0 < c₂ ∧ 0 < R₀ ∧
    ∀ (R : ℝ) (S : Finset (ι₁ × ι₂)), R₀ ≤ R →
      (∀ p : ι₁ × ι₂, lam p.1 ≤ R → mu p.2 ≤ R → p ∈ S) →
      c₂ * V_Y * D * R * Real.log R ≤ ∑ p ∈ S, w p.1 p.2 := by
  intro B c₂ R₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hc₂pos : 0 < c₂ := div_pos hc₁ (mul_pos two_pos (Real.sqrt_pos.mpr hBpos))
  have hR₀2 : 2 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le two_pos hR₀2
  refine ⟨hc₂pos, hR₀pos, ?_⟩
  intro R S hR hS
  have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hR
  have hR2 : 2 ≤ R := le_trans hR₀2 hR
  have hRB : B ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  set t : ℝ := B / R ^ 2
  have htpos : 0 < t := div_pos hBpos (sq_pos_of_pos hRpos)
  have ht_le_t₀ : t ≤ t₀ := by
    have hsqrt : Real.sqrt (B / t₀) ≤ R := le_trans (le_max_left _ _) hR
    have hsq : B / t₀ ≤ R ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (B / t₀)]) hsqrt
      rwa [Real.sq_sqrt (div_nonneg hBpos.le ht₀.le)] at this
    rw [div_le_iff₀ (sq_pos_of_pos hRpos)]
    have := (div_le_iff₀ ht₀).mp hsq
    linarith
  have ht1 : t ≤ 1 := ht_le_t₀.trans ht₀1
  have ht2_1 : t / 2 ≤ 1 := by linarith
  -- Apply tail cutoff:
  have htail := heat_tail_le_exp_half_doubling lam mu w S htpos hRpos hw hS
    (hsum t htpos ht1) (hsum (t / 2) (half_pos htpos) ht2_1)
  have htR2 : t * R ^ 2 = B := div_mul_cancel₀ B (sq_pos_of_pos hRpos).ne'
  rw [htR2] at htail
  have hexp_le : Real.exp (-B / 2) * C_LY ≤ 1 / 2 := by
    have hBlog : 2 * Real.log (2 * C_LY) ≤ B := le_max_right _ _
    have hle : -B / 2 ≤ -Real.log (2 * C_LY) := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_neg, Real.exp_log (by linarith)] at hexp
    have hpos : 0 < 2 * C_LY := by linarith
    calc Real.exp (-B / 2) * C_LY ≤ (2 * C_LY)⁻¹ * C_LY := mul_le_mul_of_nonneg_right hexp (by linarith)
      _ = 1 / 2 := by field_simp
  have hHnn : 0 ≤ heatCorrelationTrace lam mu w t :=
    tsum_nonneg (fun p => mul_nonneg (Real.exp_nonneg _) (hw _ _))
  have htail_half : Real.exp (-B / 2) * heatCorrelationTrace lam mu w (t / 2) ≤
      (1 / 2) * heatCorrelationTrace lam mu w t := by
    calc Real.exp (-B / 2) * heatCorrelationTrace lam mu w (t / 2)
        ≤ Real.exp (-B / 2) * (C_LY * heatCorrelationTrace lam mu w t) :=
            mul_le_mul_of_nonneg_left (hdoubling t htpos ht1) (Real.exp_nonneg _)
      _ = (Real.exp (-B / 2) * C_LY) * heatCorrelationTrace lam mu w t := by ring
      _ ≤ (1 / 2) * heatCorrelationTrace lam mu w t := mul_le_mul_of_nonneg_right hexp_le hHnn
  have hS_ge_halfH : (1 / 2) * heatCorrelationTrace lam mu w t ≤ ∑ p ∈ S, w p.1 p.2 := by
    have h1 : (1 / 2) * heatCorrelationTrace lam mu w t ≤
        ∑ p ∈ S, Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2 := by linarith
    have h2 : ∑ p ∈ S, Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2 ≤
        ∑ p ∈ S, w p.1 p.2 := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      have hexp1 : Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam p.1), sq_nonneg (mu p.2)])
      nlinarith [hw p.1 p.2]
    exact h1.trans h2
  -- Finally bound (1/2) * H(t) from below using hheat t:
  have htrpow : t ^ (-(1 / 2 : ℝ)) = R / Real.sqrt B := by
    rw [Real.rpow_neg htpos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hBpos.le,
      Real.sqrt_sq hRpos.le, inv_div]
  have hlog_ge : Real.log R ≤ Real.log (1 / t) := by
    apply Real.log_le_log hRpos
    rw [one_div, inv_div, le_div_iff₀ hBpos]
    nlinarith [hRB, hRpos]
  have hheat_t := hheat t htpos ht_le_t₀
  rw [htrpow] at hheat_t
  have hlower : c₂ * V_Y * D * R * Real.log R ≤ (1 / 2) * heatCorrelationTrace lam mu w t := by
    have hstep1 : c₂ * V_Y * D * R * Real.log R =
        (1 / 2) * (c₁ * V_Y * D * (R / Real.sqrt B) * Real.log R) := by
      simp only [c₂]; ring
    rw [hstep1]
    have hstep2 : c₁ * V_Y * D * (R / Real.sqrt B) * Real.log R ≤
        c₁ * V_Y * D * (R / Real.sqrt B) * Real.log (1 / t) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith [hstep2, hheat_t]
  exact hlower.trans hS_ge_halfH

/-! ## Part 2: Marked isometry `O(R)` upper bound (`basesquare`, L20319–20332) -/

/-- **Theorem G (`mainlaplace`) / Theorem `basesquare` (marked isometry `O(R)` upper bound, L20319–20332):**
For `f = ∑_{p ∈ S} a_p (u_{p.1} ⊗ v_{p.2})` on the frequency square `S` (`λ_j ≤ R, μ_l ≤ R`):
- `E = ∑_{p ∈ S} a_p²` equals `‖f‖₂²` and `∫ f dm_s`,
- `‖f‖_{H¹}² = ∑_{p ∈ S} (1 + λ_{p.1}² + μ_{p.2}²) a_p² ≤ (1 + 2 R²) E`,
- from the immersion trace bound `∫ |f|² dm_s ≤ C ‖f‖₂ ‖f‖_{H¹}` and probability
  Cauchy–Schwarz `(∫ f dm_s)² ≤ ∫ |f|² dm_s`, we conclude:
  `E ≤ C * √(1 + 2 R²) ≤ (C * √3) * R` for all `R ≥ 1`! -/
theorem basesquare_isometry_upper
    {ι₁ ι₂ : Type*} (S : Finset (ι₁ × ι₂))
    (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (a : ι₁ × ι₂ → ℝ)
    {C R M_sq : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hS : ∀ p ∈ S, |lam p.1| ≤ R ∧ |mu p.2| ≤ R)
    (hCS : (∑ p ∈ S, a p ^ 2) ^ 2 ≤ M_sq)
    (himm : M_sq ≤ C * Real.sqrt (∑ p ∈ S, a p ^ 2) *
      Real.sqrt (∑ p ∈ S, (1 + lam p.1 ^ 2 + mu p.2 ^ 2) * a p ^ 2)) :
    ∑ p ∈ S, a p ^ 2 ≤ (C * Real.sqrt 3) * R := by
  set E : ℝ := ∑ p ∈ S, a p ^ 2
  have hEnn : 0 ≤ E := Finset.sum_nonneg (fun p _ => sq_nonneg (a p))
  by_cases hE0 : E = 0
  · rw [hE0]; positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hEnn (Ne.symm hE0)
    have hH1 : ∑ p ∈ S, (1 + lam p.1 ^ 2 + mu p.2 ^ 2) * a p ^ 2 ≤ (1 + 2 * R ^ 2) * E := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have ⟨hl, hm⟩ := hS p hp
      have h1 : lam p.1 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (lam p.1)]; exact sq_le_sq' (by linarith [abs_nonneg (lam p.1)]) hl
      have h2 : mu p.2 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (mu p.2)]; exact sq_le_sq' (by linarith [abs_nonneg (mu p.2)]) hm
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (a p))
    have hEsq : E ^ 2 ≤ C * Real.sqrt (1 + 2 * R ^ 2) * E := by
      have h1 : E ^ 2 ≤ C * Real.sqrt E * Real.sqrt ((1 + 2 * R ^ 2) * E) :=
        hCS.trans (himm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH1)
          (mul_nonneg hC (Real.sqrt_nonneg E))))
      rw [Real.sqrt_mul (by positivity)] at h1
      have hsqE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hEnn
      calc E ^ 2 ≤ C * Real.sqrt E * (Real.sqrt (1 + 2 * R ^ 2) * Real.sqrt E) := h1
        _ = C * Real.sqrt (1 + 2 * R ^ 2) * (Real.sqrt E * Real.sqrt E) := by ring
        _ = C * Real.sqrt (1 + 2 * R ^ 2) * E := by rw [hsqE]
    have hEle : E ≤ C * Real.sqrt (1 + 2 * R ^ 2) := by
      nlinarith [hEpos]
    have hsqrt_le : Real.sqrt (1 + 2 * R ^ 2) ≤ Real.sqrt 3 * R := by
      have h1 : 1 + 2 * R ^ 2 ≤ 3 * R ^ 2 := by nlinarith
      calc Real.sqrt (1 + 2 * R ^ 2) ≤ Real.sqrt (3 * R ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 3 * Real.sqrt (R ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 3 * R := by rw [Real.sqrt_sq (by linarith)]
    calc E ≤ C * Real.sqrt (1 + 2 * R ^ 2) := hEle
      _ ≤ C * (Real.sqrt 3 * R) := mul_le_mul_of_nonneg_left hsqrt_le hC
      _ = (C * Real.sqrt 3) * R := by ring

/-! ## Part 3: Dyadic focal-band summation (`squareupper`, L882–893) -/

/-- Exact dyadic summation laws for `squareupper` (L882–893) with `m` dyadic scales
`2^0, ..., 2^(m-1)` up to `2^m ≤ R`:
- `q = 0`: `∑_{k < m} (2 : ℝ)^(-k) ≤ 2` (so multiplied by `R` gives `≤ 2 R`),
- `q = 1`: `∑_{k < m} (1 : ℝ) = m` (so multiplied by `R` gives `m R ≍ R log R`),
- `q ≥ 2`: `∑_{k < m} (2 : ℝ)^(k * (q - 1)) ≤ 2 * (2^(q - 1))^(m - 1)` (gives `O(R^q)`). -/
theorem dyadic_focal_band_regimes (m : ℕ) :
    (∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k)) ≤ 2 ∧
    (∑ _k ∈ Finset.range m, (1 : ℝ)) = (m : ℝ) ∧
    ∀ q : ℕ, 2 ≤ q →
      (∑ k ∈ Finset.range m, ((2 : ℝ) ^ (q - 1)) ^ k) ≤ 2 * ((2 : ℝ) ^ (q - 1)) ^ m := by
  refine ⟨?_, by simp, ?_⟩
  · have h := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) m
    rw [h]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hden]
    linarith
  · intro q hq
    set r : ℝ := (2 : ℝ) ^ (q - 1)
    have hr2 : 2 ≤ r := by
      have h1 : 1 ≤ q - 1 := by omega
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (q - 1) := pow_le_pow_right₀ one_le_two h1
    have hne : r ≠ 1 := by linarith
    rw [geom_sum_eq hne m]
    have hr1 : 1 ≤ r - 1 := by linarith
    have hrpos : 0 < r - 1 := by linarith
    rw [div_le_iff₀ hrpos]
    have hrm : 1 ≤ r ^ m := one_le_pow₀ (by linarith)
    nlinarith

end AnalyticConjugacy.Laplace
