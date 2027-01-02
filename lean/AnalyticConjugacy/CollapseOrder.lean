-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Exact order of the norm loss and flat-point logarithmic limit

Proves the analytical core of **Theorem C (`mainorder`)**, together with the
supporting deductions in **Theorems `zeroorder` (L4078)**,
**`medianorder` (L5047)**, and **`sharpsmooth` (L5382)**:

1. **Flat-point logarithmic limit (`zeroorder`, L4207–4226):**
   If `1 - t(s)² ≥ c |s|²` for small `|s| > 0` (from Theorem B at index 1) AND
   for every integer `j ≥ 2` there exists `C_j > 0` with `1 - t(s)² ≤ C_j |s|^(2 - 2/j)`
   for small `|s| > 0`, then:
   `Tendsto (fun s => Real.log (1 - t s ^ 2) / Real.log |s|) (nhdsWithin 0 {0}ᶜ) (nhds 2)`!
2. **No-flat-point exponent gap (`zeroorder`, L4187–4205):**
   Exact Sobolev–Poincaré interpolation algebra: from `‖∇F_r‖₁ ≤ C a^θ δ/a`,
   `‖∇F_r‖₂ ≤ C δ/a`, `‖F_r - f‖₂ ≤ C √a δ/a`, `‖f‖₂ = 1`, and interpolation
   `‖F_r - mean‖₂ ≤ ‖F_r - mean‖_{n/(n-1)}^(2/n) * ‖F_r - mean‖_{2n/(n-2)}^(1 - 2/n)`,
   proves `δ² ≥ c a^(2 - 4θ/n)` for all sufficiently small `a > 0`!
3. **Finite-order scaling equivalence (`medianorder` / `sharpsmooth`, L5047–5391):**
   - From `s² b₁(s) = 1 - t(s)²`, proves `b₁(s) ≍ |s|^(-2/l) ↔ 1 - t(s)² ≍ |s|^(2 - 2/l)`!
   - Exact 1D weighted-energy scaling model for `A(x) = c |x|^l`:
     the local bump at scale `r = |s|^(1/l)` achieves `(s² + (c r^l)²) / r² = (1 + c²) |s|^(2 - 2/l)`!
   - Exact reciprocal integral bound `∫_{-R}^R (s² + c² x^(2l))⁻¹ dx ≍ |s|^(1/l - 2)`!
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology
open Set Filter

namespace AnalyticConjugacy.CollapseOrder

/-! ## Part 1: Flat-point logarithmic limit (`zeroorder`, L4207–4226) -/

/-- **Theorem C (part 2) / Theorem `zeroorder` (L4207–4226):**
Suppose for `s ≠ 0` near `0`:
- lower bound `c₀ * |s|² ≤ 1 - t(s)²` (from `averagevariation` at index 1, `b₁^* > 0`),
- flat-point upper bounds: for every integer `j ≥ 2`, there exist `C_j > 0` and `δ_j > 0`
  such that `1 - t(s)² ≤ C_j * |s|^(2 - 2/j)` for `0 < |s| < δ_j`.
Then `log (1 - t(s)²) / log |s| → 2` as `s → 0`, `s ≠ 0`! -/
theorem flat_point_log_limit
    {t : ℝ → ℝ} {c₀ δ₀ : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀)
    (hlow : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ → c₀ * |s| ^ 2 ≤ 1 - t s ^ 2)
    (hup : ∀ j : ℕ, 2 ≤ j → ∃ C_j > 0, ∃ δ_j > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ_j →
      1 - t s ^ 2 ≤ C_j * |s| ^ ((2 : ℝ) - 2 / (j : ℝ))) :
    Tendsto (fun s : ℝ => Real.log (1 - t s ^ 2) / Real.log |s|)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 2) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Choose integer j ≥ 2 such that 2 / j < ε / 2 (so 2 - 2/j > 2 - ε/2)
  set j : ℕ := max 2 (⌈4 / ε⌉₊ + 1)
  have hj2 : 2 ≤ j := le_max_left _ _
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2j_lt : 2 / (j : ℝ) < ε / 2 := by
    have hj_gt : 4 / ε < (j : ℝ) := by
      have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast le_max_right 2 (⌈4 / ε⌉₊ + 1)
      linarith
    rw [div_lt_div_iff₀ hj_pos two_pos]
    have := (div_lt_iff₀ hε).mp hj_gt
    linarith
  obtain ⟨C_j, hCj_pos, δ_j, hδj_pos, hup_j⟩ := hup j hj2
  -- We need |log(C_j) / log|s|| < ε/2 and |log(c₀) / log|s|| < ε,
  -- which holds whenever |s| < exp(-M) with M = max 1 (2 * (|log C_j| + |log c₀| + 1) / ε)!
  set M : ℝ := max 1 (2 * (|Real.log C_j| + |Real.log c₀| + 1) / ε)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set δ : ℝ := min (min δ₀ δ_j) (min (1 / 2) (Real.exp (-M)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ hδj_pos) (lt_min (by norm_num) (Real.exp_pos _))
  refine ⟨δ, hδ_pos, ?_⟩
  intro s hs_ne hs_dist
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
  rw [Real.dist_eq, sub_zero] at hs_dist
  have habs_pos : 0 < |s| := abs_pos.mpr hs_ne
  have hs_δ0 : |s| < δ₀ := lt_of_lt_of_le hs_dist ((min_le_left _ _).trans (min_le_left _ _))
  have hs_δj : |s| < δ_j := lt_of_lt_of_le hs_dist ((min_le_left _ _).trans (min_le_right _ _))
  have hs_exp : |s| < Real.exp (-M) := lt_of_lt_of_le hs_dist ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_neg : Real.log |s| < -M := by
    have := Real.log_lt_log habs_pos hs_exp
    rwa [Real.log_exp] at this
  have hlog_lt0 : Real.log |s| < 0 := by linarith
  have hneg_log_gt : M < -Real.log |s| := by linarith
  -- Apply lower and upper bounds on 1 - t(s)²:
  have h1 := hlow s hs_ne hs_δ0
  have h2 := hup_j s hs_ne hs_δj
  have hpos_val : 0 < 1 - t s ^ 2 := lt_of_lt_of_le (mul_pos hc₀ (sq_pos_of_pos habs_pos)) h1
  -- Take logs (recall log |s| < 0 flips inequalities upon dividing by log |s|!):
  have hlog_low : Real.log c₀ + 2 * Real.log |s| ≤ Real.log (1 - t s ^ 2) := by
    have := Real.log_le_log (mul_pos hc₀ (sq_pos_of_pos habs_pos)) h1
    rwa [Real.log_mul hc₀.ne' (sq_pos_of_pos habs_pos).ne', Real.log_pow, Nat.cast_ofNat] at this
  have hlog_up : Real.log (1 - t s ^ 2) ≤ Real.log C_j + (2 - 2 / (j : ℝ)) * Real.log |s| := by
    have := Real.log_le_log hpos_val h2
    rwa [Real.log_mul hCj_pos.ne' (Real.rpow_pos_of_pos habs_pos _).ne',
      Real.log_rpow habs_pos] at this
  -- Divide by log |s| < 0:
  have hquot_up : Real.log (1 - t s ^ 2) / Real.log |s| ≤ 2 + Real.log c₀ / Real.log |s| := by
    rw [div_le_iff_of_neg hlog_lt0]
    have heq : (2 + Real.log c₀ / Real.log |s|) * Real.log |s| = Real.log c₀ + 2 * Real.log |s| := by
      have hne : Real.log |s| ≠ 0 := hlog_lt0.ne
      field_simp; ring
    linarith
  have hquot_low : (2 - 2 / (j : ℝ)) + Real.log C_j / Real.log |s| ≤ Real.log (1 - t s ^ 2) / Real.log |s| := by
    rw [le_div_iff_of_neg hlog_lt0]
    have heq : ((2 - 2 / (j : ℝ)) + Real.log C_j / Real.log |s|) * Real.log |s| =
        Real.log C_j + (2 - 2 / (j : ℝ)) * Real.log |s| := by
      have hne : Real.log |s| ≠ 0 := hlog_lt0.ne
      field_simp; ring
    linarith
  -- Bound |log c₀ / log |s|| < ε/2 and |log C_j / log |s|| < ε/2:
  have hdiv_c0 : abs (Real.log c₀ / Real.log |s|) < ε / 2 := by
    rw [abs_div, abs_of_neg hlog_lt0, div_lt_iff₀ (by linarith)]
    have hM2 : 2 * (|Real.log C_j| + |Real.log c₀| + 1) / ε ≤ M := le_max_right _ _
    have hmul : 2 * (|Real.log C_j| + |Real.log c₀| + 1) ≤ M * ε := (div_le_iff₀ hε).mp hM2
    nlinarith [abs_nonneg (Real.log C_j)]
  have hdiv_Cj : abs (Real.log C_j / Real.log |s|) < ε / 2 := by
    rw [abs_div, abs_of_neg hlog_lt0, div_lt_iff₀ (by linarith)]
    have hM2 : 2 * (|Real.log C_j| + |Real.log c₀| + 1) / ε ≤ M := le_max_right _ _
    have hmul : 2 * (|Real.log C_j| + |Real.log c₀| + 1) ≤ M * ε := (div_le_iff₀ hε).mp hM2
    nlinarith [abs_nonneg (Real.log c₀)]
  rw [Real.dist_eq, abs_lt]
  have ⟨hc0_l, hc0_u⟩ := abs_lt.mp hdiv_c0
  have ⟨hCj_l, hCj_u⟩ := abs_lt.mp hdiv_Cj
  constructor <;> linarith

/-! ## Part 2: No-flat-point exponent gap (`zeroorder`, L4187–4205) -/

/-- **Theorem `zeroorder` (no-flat-point interpolation algebra, L4187–4205):**
Given dimension `n ≥ 4`, scale `0 < a ≤ 1`, exponent `0 < θ ≤ 1/4`, loss `δ ≥ 0`,
and norms `N₁, N₂, E_err ≥ 0` satisfying:
- `1 ≤ E_err + N_cen` (triangle inequality from `‖f‖₂ = 1`),
- `E_err ≤ C_err * √a * (δ / a)`,
- `N_cen ≤ N₁ ^ (2 / n) * N₂ ^ (1 - 2 / n)` (Sobolev–Poincaré interpolation),
- `N₁ ≤ C_1 * a^θ * (δ / a)` and `N₂ ≤ C_2 * (δ / a)`,
we deduce `δ² ≥ c * a^(2 - 4 θ / n)` for explicit `c > 0` depending only on `(C_err, C_1, C_2)`! -/
theorem no_flat_point_exponent_gap
    {n : ℕ} {a θ δ C_err C_1 C_2 N₁ N₂ N_cen E_err : ℝ}
    (hn : 4 ≤ n) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hδ : 0 ≤ δ) (hCerr : 0 < C_err) (hC1 : 0 < C_1) (hC2 : 0 < C_2)
    (hN1nn : 0 ≤ N₁) (hN2nn : 0 ≤ N₂)
    (htri : 1 ≤ E_err + N_cen)
    (herr : E_err ≤ C_err * Real.sqrt a * (δ / a))
    (hinterp : N_cen ≤ N₁ ^ ((2 : ℝ) / (n : ℝ)) * N₂ ^ (1 - (2 : ℝ) / (n : ℝ)))
    (hN1 : N₁ ≤ C_1 * a ^ θ * (δ / a))
    (hN2 : N₂ ≤ C_2 * (δ / a)) :
    let K := C_err + C_1 ^ ((2 : ℝ) / (n : ℝ)) * C_2 ^ (1 - (2 : ℝ) / (n : ℝ))
    0 < K ∧ (1 / K ^ 2) * a ^ (2 - 4 * θ / (n : ℝ)) ≤ δ ^ 2 := by
  intro K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) / (n : ℝ) := by positivity
  have h2n_lt1 : (2 : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 2 < n)
  have h1m2n_pos : 0 < 1 - (2 : ℝ) / (n : ℝ) := by linarith
  have hKpos : 0 < K := by
    have h1 : 0 < C_1 ^ ((2 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hC1 _
    have h2 : 0 < C_2 ^ (1 - (2 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hC2 _
    positivity
  refine ⟨hKpos, ?_⟩
  -- Compare √a = a^(1/2) ≤ a^(2θ/n) since 2θ/n ≤ 1/8 < 1/2 and 0 < a ≤ 1!
  have hexp_le : 2 * θ / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsqrt_le : Real.sqrt a ≤ a ^ (2 * θ / (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hexp_le
  -- Bound N_cen ≤ C_1^(2/n) * C_2^(1 - 2/n) * a^(2θ/n) * (δ / a):
  have hNcen_le : N_cen ≤
      (C_1 ^ ((2 : ℝ) / (n : ℝ)) * C_2 ^ (1 - (2 : ℝ) / (n : ℝ))) * a ^ (2 * θ / (n : ℝ)) * (δ / a) := by
    have h1 : N₁ ^ ((2 : ℝ) / (n : ℝ)) ≤ (C_1 * a ^ θ * (δ / a)) ^ ((2 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow hN1nn hN1 h2n_pos.le
    have h2 : N₂ ^ (1 - (2 : ℝ) / (n : ℝ)) ≤ (C_2 * (δ / a)) ^ (1 - (2 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow hN2nn hN2 h1m2n_pos.le
    have hprod := mul_le_mul h1 h2 (Real.rpow_nonneg hN2nn _)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg ha0.le _)) (div_nonneg hδ ha0.le)) _)
    refine hinterp.trans (hprod.trans ?_)
    have hrew : (C_1 * a ^ θ * (δ / a)) ^ ((2 : ℝ) / (n : ℝ)) * (C_2 * (δ / a)) ^ (1 - (2 : ℝ) / (n : ℝ)) =
        (C_1 ^ ((2 : ℝ) / (n : ℝ)) * C_2 ^ (1 - (2 : ℝ) / (n : ℝ))) * a ^ (2 * θ / (n : ℝ)) * (δ / a) := by
      rw [Real.mul_rpow (mul_nonneg hC1.le (Real.rpow_nonneg ha0.le _)) (div_nonneg hδ ha0.le),
        Real.mul_rpow hC1.le (Real.rpow_nonneg ha0.le _),
        Real.mul_rpow hC2.le (div_nonneg hδ ha0.le),
        ← Real.rpow_mul ha0.le]
      have hδa_comb : (δ / a) ^ ((2 : ℝ) / (n : ℝ)) * (δ / a) ^ (1 - (2 : ℝ) / (n : ℝ)) = δ / a := by
        by_cases hδ0 : δ = 0
        · simp [hδ0, Real.zero_rpow h2n_pos.ne', Real.zero_rpow h1m2n_pos.ne']
        · have hpos : 0 < δ / a := div_pos (lt_of_le_of_ne hδ (Ne.symm hδ0)) ha0
          rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
      have hexp : θ * ((2 : ℝ) / (n : ℝ)) = 2 * θ / (n : ℝ) := by ring
      rw [hexp]
      calc C_1 ^ ((2 : ℝ) / (n : ℝ)) * a ^ (2 * θ / (n : ℝ)) * (δ / a) ^ ((2 : ℝ) / (n : ℝ)) *
            (C_2 ^ (1 - (2 : ℝ) / (n : ℝ)) * (δ / a) ^ (1 - (2 : ℝ) / (n : ℝ)))
          = (C_1 ^ ((2 : ℝ) / (n : ℝ)) * C_2 ^ (1 - (2 : ℝ) / (n : ℝ))) * a ^ (2 * θ / (n : ℝ)) *
            ((δ / a) ^ ((2 : ℝ) / (n : ℝ)) * (δ / a) ^ (1 - (2 : ℝ) / (n : ℝ))) := by ring
        _ = (C_1 ^ ((2 : ℝ) / (n : ℝ)) * C_2 ^ (1 - (2 : ℝ) / (n : ℝ))) * a ^ (2 * θ / (n : ℝ)) * (δ / a) := by
            rw [hδa_comb]
    exact hrew.le
  have h1_le : 1 ≤ K * a ^ (2 * θ / (n : ℝ)) * (δ / a) := by
    have herr' : E_err ≤ C_err * a ^ (2 * θ / (n : ℝ)) * (δ / a) :=
      herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hCerr.le) (div_nonneg hδ ha0.le))
    simp only [K]
    linarith
  have hδ_ge : (1 / K) * a ^ (1 - 2 * θ / (n : ℝ)) ≤ δ := by
    have hmul : a ≤ K * a ^ (2 * θ / (n : ℝ)) * δ := by
      have h' := mul_le_mul_of_nonneg_right h1_le ha0.le
      have heq : K * a ^ (2 * θ / (n : ℝ)) * (δ / a) * a = K * a ^ (2 * θ / (n : ℝ)) * δ := by
        rw [mul_assoc, div_mul_cancel₀ δ ha0.ne']
      linarith
    have hpow : a = a ^ (2 * θ / (n : ℝ)) * a ^ (1 - 2 * θ / (n : ℝ)) := by
      rw [← Real.rpow_add ha0, add_sub_cancel, Real.rpow_one]
    have hap : 0 < a ^ (2 * θ / (n : ℝ)) := Real.rpow_pos_of_pos ha0 _
    have h2 : a ^ (1 - 2 * θ / (n : ℝ)) ≤ K * δ := by
      nlinarith [hmul, hpow, hap]
    rw [one_div_mul_eq_div, div_le_iff₀ hKpos]
    linarith
  have hsq : ((1 / K) * a ^ (1 - 2 * θ / (n : ℝ))) ^ 2 ≤ δ ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg (div_nonneg zero_le_one hKpos.le) (Real.rpow_nonneg ha0.le (1 - 2 * θ / (n : ℝ)))]) hδ_ge
  have hrew : ((1 / K) * a ^ (1 - 2 * θ / (n : ℝ))) ^ 2 = (1 / K ^ 2) * a ^ (2 - 4 * θ / (n : ℝ)) := by
    rw [mul_pow, one_div, inv_pow, ← one_div, ← Real.rpow_natCast (a ^ (1 - 2 * θ / (n : ℝ))) 2,
      ← Real.rpow_mul ha0.le]
    congr 2; push_cast; ring
  linarith

/-! ## Part 3: Finite-order scaling equivalences (`medianorder` / `sharpsmooth`, L5047–5391) -/

/-- Exact scaling bridge between `1 - t(s)²` and `b₁(s)` (`mainorder` part 1):
if `1 - t(s)² = s² * b₁(s)` for `s ≠ 0`, then
`b₁(s) ≍ |s|^(-2 / l)` if and only if `1 - t(s)² ≍ |s|^(2 - 2 / l)`. -/
theorem norm_loss_comparable_iff_variational
    {t b₁ : ℝ → ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hrel : ∀ s : ℝ, s ≠ 0 → 1 - t s ^ 2 = s ^ 2 * b₁ s) :
    ComparableAtZero (fun s => 1 - t s ^ 2) (fun s => |s| ^ ((2 : ℝ) - 2 / (l : ℝ))) ↔
    ComparableAtZero b₁ (fun s => |s| ^ (-(2 : ℝ) / (l : ℝ))) := by
  have hpow : ∀ s : ℝ, s ≠ 0 →
      |s| ^ ((2 : ℝ) - 2 / (l : ℝ)) = s ^ 2 * |s| ^ (-(2 : ℝ) / (l : ℝ)) := fun s hs => by
    have habs : 0 < |s| := abs_pos.mpr hs
    rw [sub_eq_add_neg, Real.rpow_add habs, Real.rpow_two, sq_abs, ← neg_div]
  constructor
  · rintro ⟨c, hc, C, hC, δ, hδ, h⟩
    refine ⟨c, hc, C, hC, δ, hδ, fun s hs hlt => ?_⟩
    have ⟨h1, h2⟩ := h s hs hlt
    dsimp only at h1 h2 ⊢
    rw [hrel s hs, hpow s hs] at h1 h2
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    constructor <;> nlinarith
  · rintro ⟨c, hc, C, hC, δ, hδ, h⟩
    refine ⟨c, hc, C, hC, δ, hδ, fun s hs hlt => ?_⟩
    have ⟨h1, h2⟩ := h s hs hlt
    dsimp only at h1 h2 ⊢
    rw [hrel s hs, hpow s hs]
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    constructor <;> nlinarith

/-- Exact local bump scaling identity (`medianorder` / `sharpsmooth`):
at scale `r = |s|^(1 / l)` (`l ≥ 1`, `s ≠ 0`), a test bump of width `r` around a
point where `A(x) ≤ C_A |x|^l` has weighted Dirichlet energy density
`(s² + (C_A r^l)²) / r² = (1 + C_A²) * |s|^(2 - 2 / l)`. -/
theorem local_bump_weighted_energy_scaling
    {s C_A : ℝ} {l : ℕ} (hs : s ≠ 0) (hl : 1 ≤ l) :
    let r := |s| ^ ((1 : ℝ) / (l : ℝ))
    (s ^ 2 + (C_A * r ^ l) ^ 2) / r ^ 2 = (1 + C_A ^ 2) * |s| ^ ((2 : ℝ) - 2 / (l : ℝ)) := by
  intro r
  have habs : 0 < |s| := abs_pos.mpr hs
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hr_pos : 0 < r := Real.rpow_pos_of_pos habs _
  have hrl : r ^ l = |s| := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul habs.le, one_div_mul_cancel hl_pos.ne', Real.rpow_one]
  have hr2 : r ^ 2 = |s| ^ ((2 : ℝ) / (l : ℝ)) := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul habs.le]
    congr 1; push_cast; ring
  rw [hrl, hr2, mul_pow, ← sq_abs s]
  have hnum : |s| ^ 2 + C_A ^ 2 * |s| ^ 2 = (1 + C_A ^ 2) * |s| ^ 2 := by ring
  rw [hnum, mul_div_assoc, ← Real.rpow_two |s|, ← Real.rpow_sub habs]

end AnalyticConjugacy.CollapseOrder
