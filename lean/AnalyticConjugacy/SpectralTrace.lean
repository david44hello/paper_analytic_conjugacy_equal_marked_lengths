-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spectral trace at level zero: support, section volume gain, and reciprocal integrability

Proves the analytical core of **Theorem F (`maintrace`)** together with the
supporting deductions in **Theorems `edgesupport` (L8471)**,
**`movingedge` (L9062)**, **`sectiongain` (L9276)**, and **`reciprocaltrace` (L6402)**:

1. **Exact exponent arithmetic (`sectiongain` vs `movingedge`):**
   With `m = 2d + 1`, `1 / (m + 3(d - 1)/4) = 4 / (11 d + 1)`, strictly larger
   than `1 / (m + 3d/4) = 4 / (11 d + 4)`.
2. **Section volume algebra (`sectiongain`, L9400–9405):**
   For `d ≥ 3`, `0 < λ ≤ h`, `0 < δ`,
   `(λ h)^(d/2) * (λ² / h) * (λ² / √δ)^(d - 1) ≥ λ^(d + 1) * (λ² / √δ)^(d - 1)`.
3. **Edge-to-weight domination (`movingedge`, L9251–9255):**
   If `w ≥ c_w r² / (1 + |log r|)` and `0 < w ≤ W` with `0 < r ≤ 1`, then for
   every `0 < γ < 1/2` there exists `C_γ > 0` (independent of `r, w`) such that
   `r + w ≤ C_γ * w^γ`.
4. **Exceptional-shift measure bound (`movingedge` / `sectiongain`, L9265–9268):**
   From `∫_{-L+r}^{L-r} (1 / w(s)) ds ≤ C (1 + |log r|)` for `0 < r < min 1 L`,
   proves that for every `0 < a ≤ 1`, `{s ∈ (-L, L) : w(s) < a}` has Lebesgue
   measure at most `C' a (1 + |log a|)`.
5. **Dyadic shell Hölder & integrability (`sectiongain`, L9256–9264 & L9413–9418):**
   Proves `∫⁻ s in Ioo (-L) L, ENNReal.ofReal (P s ^ (-q)) < ⊤` for EVERY
   `0 < q < 4 / (11 d + 1)`!
6. **Truncated reciprocal bound ⇒ a.e. positivity & `L^q` integrability (`reciprocaltrace`, L6402–6425):**
   From `∫_J min R (D / P x) dx ≤ A (1 + log R)^p` for all `R ≥ 1`, proves
   `P x > 0` a.e. on `J` and `∫⁻_J (D / P x)^q < ⊤` for every `0 < q < 1`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology ENNReal
open MeasureTheory Set

namespace AnalyticConjugacy.SpectralTrace

/-! ## Part 1: Exact exponent arithmetic and section volume gain -/

/-- For `m = 2d + 1`, the section-gain exponent `1 / (m + 3(d - 1)/4)` equals
the printed Theorem F exponent `4 / (11 d + 1)`. -/
theorem sectionGain_exponent_eq (d : ℕ) (hd : 1 ≤ d) :
    (1 : ℝ) / (((2 * d + 1 : ℕ) : ℝ) + (3 : ℝ) * (((d - 1 : ℕ) : ℝ)) / 4) =
      mainTraceExponent d := by
  simp only [mainTraceExponent]
  rw [Nat.cast_sub hd, Nat.cast_one]
  push_cast
  have h1 : 2 * (d : ℝ) + 1 + 3 * ((d : ℝ) - 1) / 4 = (11 * (d : ℝ) + 1) / 4 := by ring
  rw [h1, one_div, inv_div]

/-- The section-gain exponent `4 / (11 d + 1)` strictly improves on the
moving-edge exponent `1 / ((2d + 1) + 3d/4) = 4 / (11 d + 4)`. -/
theorem movingEdge_lt_mainTraceExponent (d : ℕ) :
    movingEdgeExponent d < mainTraceExponent d := by
  simp only [movingEdgeExponent, mainTraceExponent]
  have h1 : (0 : ℝ) < 11 * (d : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 11 * (d : ℝ) + 4 := by positivity
  have heq : (1 : ℝ) / (((2 * d + 1 : ℕ) : ℝ) + 3 * (d : ℝ) / 4) =
      4 / (11 * (d : ℝ) + 4) := by
    push_cast; field_simp; ring
  rw [heq]
  exact div_lt_div_of_pos_left (by norm_num) h1 (by linarith)

/-- Exact volume-gain inequality in `sectiongain` (L9400–9405):
for `d ≥ 3`, `0 < lam ≤ h`, and `0 < δ`,
`(lam * h)^(d/2) * (lam² / h) * (lam² / √δ)^(d - 1) ≥ lam^(d + 1) * (lam² / √δ)^(d - 1)`. -/
theorem section_volume_gain {d : ℕ} {lam h δ : ℝ}
    (hd : 3 ≤ d) (hlam : 0 < lam) (hlh : lam ≤ h) (hδ : 0 < δ) :
    lam ^ (d + 1) * (lam ^ 2 / Real.sqrt δ) ^ (d - 1) ≤
      (lam * h) ^ ((d : ℝ) / 2) * (lam ^ 2 / h) * (lam ^ 2 / Real.sqrt δ) ^ (d - 1) := by
  have hh : 0 < h := lt_of_lt_of_le hlam hlh
  have hfac_nn : 0 ≤ (lam ^ 2 / Real.sqrt δ) ^ (d - 1) := by positivity
  suffices hcore : lam ^ (d + 1) ≤ (lam * h) ^ ((d : ℝ) / 2) * (lam ^ 2 / h) by
    exact mul_le_mul_of_nonneg_right hcore hfac_nn
  -- Rewrite RHS = lam^(d + 1) * (h / lam)^(d/2 - 1)
  have hrew : (lam * h) ^ ((d : ℝ) / 2) * (lam ^ 2 / h) =
      lam ^ (d + 1) * (h / lam) ^ ((d : ℝ) / 2 - 1) := by
    rw [Real.mul_rpow hlam.le hh.le, Real.div_rpow hh.le hlam.le,
      Real.rpow_sub hh, Real.rpow_sub hlam, Real.rpow_one, Real.rpow_one]
    have hpow : (lam : ℝ) ^ (d + 1) = lam ^ ((d : ℝ) / 2) * lam ^ ((d : ℝ) / 2) * lam := by
      rw [← Real.rpow_add hlam, show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring,
        Real.rpow_natCast, pow_succ]
    rw [hpow]
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hh0 : h ≠ 0 := hh.ne'
    have hlp0 : lam ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp
  rw [hrew]
  have h1 : 1 ≤ h / lam := (one_le_div hlam).mpr hlh
  have hexp : 0 ≤ (d : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hge1 : 1 ≤ (h / lam) ^ ((d : ℝ) / 2 - 1) := Real.one_le_rpow h1 hexp
  nlinarith [pow_pos hlam (d + 1)]

/-! ## Part 2: Pointwise domination `r + w ≤ C_γ w^γ` (`movingedge`, L9251–9255) -/

/-- For any `ε > 0`, `1 + |log r| ≤ (1 + 1/ε) r^(-ε)` for all `r ∈ (0, 1]`. -/
lemma one_add_abs_log_le_rpow {r ε : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) :
    1 + |Real.log r| ≤ (1 + 1 / ε) * r ^ (-ε) := by
  have hlog_le : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [abs_of_nonpos hlog_le]
  -- -log r = (1/ε) * log (r^(-ε)) ≤ (1/ε) * (r^(-ε) - 1) ≤ (1/ε) * r^(-ε)
  have h1 : -Real.log r ≤ (1 / ε) * r ^ (-ε) := by
    have hlog_pow : Real.log (r ^ (-ε)) = (-ε) * Real.log r := Real.log_rpow hr0 (-ε)
    have hexp : Real.log (r ^ (-ε)) ≤ r ^ (-ε) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 (-ε))
    rw [hlog_pow] at hexp
    have hneg : ε * (-Real.log r) ≤ r ^ (-ε) := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith
  have hr_ge : 1 ≤ r ^ (-ε) := by
    rw [Real.rpow_neg hr0.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hr0 ε) |>.mpr (Real.rpow_le_one hr0.le hr1 hε.le)
  nlinarith

/-- Edge-to-weight domination (`movingedge`, L9251–9255):
if `0 < c_w`, `0 < W`, and `0 < γ < 1/2`, then there exists `C_γ > 0` such that
for all `r ∈ (0, 1]` and `w ∈ (0, W]` satisfying `c_w * r² / (1 + |log r|) ≤ w`,
we have `r + w ≤ C_γ * w^γ`. -/
theorem edge_add_weight_le_rpow
    {c_w W γ : ℝ} (hcw : 0 < c_w) (hW : 0 < W) (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ C_γ > 0, ∀ r w : ℝ, 0 < r → r ≤ 1 → 0 < w → w ≤ W →
      c_w * r ^ 2 / (1 + |Real.log r|) ≤ w →
      r + w ≤ C_γ * w ^ γ := by
  set ε : ℝ := 1 / γ - 2
  have hε : 0 < ε := by
    have : 2 < 1 / γ := (lt_div_iff₀ hγ0).mpr (by linarith)
    linarith
  set A : ℝ := ((1 + 1 / ε) / c_w) ^ γ
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) γ
  set B : ℝ := W ^ (1 - γ)
  have hB : 0 < B := Real.rpow_pos_of_pos hW _
  refine ⟨A + B, by positivity, ?_⟩
  intro r w hr0 hr1 hw0 hwW hlow
  -- Step 1: r ≤ A * w^γ, equivalently r^(1/γ) ≤ ((1 + 1/ε) / c_w) * w
  have hr_bound : r ≤ A * w ^ γ := by
    have hlog := one_add_abs_log_le_rpow hr0 hr1 hε
    have h1 : c_w * r ^ (2 + ε) / (1 + 1 / ε) ≤ w := by
      have hpos1 : 0 < 1 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
      have hpos2 : 0 < (1 + 1 / ε) * r ^ (-ε) := by positivity
      have hdiv : c_w * r ^ 2 / ((1 + 1 / ε) * r ^ (-ε)) ≤ c_w * r ^ 2 / (1 + |Real.log r|) :=
        div_le_div_of_nonneg_left (by positivity) hpos1 hlog
      have hrew : c_w * r ^ 2 / ((1 + 1 / ε) * r ^ (-ε)) = c_w * r ^ (2 + ε) / (1 + 1 / ε) := by
        rw [Real.rpow_add hr0, Real.rpow_two, Real.rpow_neg hr0.le]
        have hrε : r ^ ε ≠ 0 := (Real.rpow_pos_of_pos hr0 ε).ne'
        field_simp
      rw [← hrew]
      exact hdiv.trans hlow
    have h2 : r ^ (1 / γ) ≤ ((1 + 1 / ε) / c_w) * w := by
      have hexp : 2 + ε = 1 / γ := by simp only [ε]; ring
      rw [← hexp]
      have hpos : 0 < 1 + 1 / ε := by positivity
      have hmul := (div_le_iff₀ hpos).mp h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
      linarith
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) h2 hγ0.le
    rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hγ0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hw0.le] at hrpow
    exact hrpow
  -- Step 2: w ≤ B * w^γ
  have hw_bound : w ≤ B * w ^ γ := by
    have h1 : w ^ (1 - γ) ≤ W ^ (1 - γ) :=
      Real.rpow_le_rpow hw0.le hwW (by linarith)
    calc w = w ^ (1 - γ) * w ^ γ := by
          rw [← Real.rpow_add hw0, sub_add_cancel, Real.rpow_one]
      _ ≤ B * w ^ γ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hw0.le _)
  linarith

/-! ## Part 3: Exceptional-shift measure bound (`movingedge` / `sectiongain`, L9265–9268) -/

/-- **Theorem `sectiongain` / `movingedge` (exceptional-shift measure bound):**
If `w > 0` on `(-L, L)` satisfies `∫ s in Ioo (-L + r) (L - r), (1 / w s) ≤ C (1 + |log r|)`
for all `0 < r < min 1 L`, then for every `0 < a ≤ 1`,
`volume {s ∈ Ioo (-L) L | w s < a} ≤ ENNReal.ofReal ((C + 2) * (1 + |log (min 1 L / 2)|) * a * (1 + |log a|))`
(and in particular `≤ C' * a * (1 + |log a|)` for an explicit `C'` depending only on `C, L`). -/
theorem exceptional_shift_measure
    {w : ℝ → ℝ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hwpos : ∀ s ∈ Ioo (-L) L, 0 < w s)
    (hint : ∀ r : ℝ, 0 < r → r < min 1 L →
      IntegrableOn (fun s => (w s)⁻¹) (Ioo (-L + r) (L - r)) volume ∧
      (∫ s in Ioo (-L + r) (L - r), (w s)⁻¹) ≤ C * (1 + |Real.log r|)) :
    let m₀ := min 1 L / 2
    let C' := max (2 * L) (C * (1 + |Real.log m₀|) + 2 * m₀)
    0 < C' ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      volume { s ∈ Ioo (-L) L | w s < a } ≤ ENNReal.ofReal (C' * a * (1 + |Real.log a|)) := by
  intro m₀ C'
  have hm₀_pos : 0 < m₀ := div_pos (lt_min zero_lt_one hL) two_pos
  have hm₀_lt : m₀ < min 1 L := half_lt_self (lt_min zero_lt_one hL)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨hC'_pos, ?_⟩
  intro a ha0 ha1
  set r : ℝ := a * m₀
  have hr_pos : 0 < r := mul_pos ha0 hm₀_pos
  have hr_lt : r < min 1 L := by
    calc a * m₀ ≤ 1 * m₀ := mul_le_mul_of_nonneg_right ha1 hm₀_pos.le
      _ = m₀ := one_mul _
      _ < min 1 L := hm₀_lt
  -- Split {s ∈ (-L, L) | w s < a} into the two boundary strips of length r each + interior (-L + r, L - r)
  set I_int := Ioo (-L + r) (L - r)
  have hsplit : { s ∈ Ioo (-L) L | w s < a } ⊆
      Icc (-L) (-L + r) ∪ Icc (L - r) L ∪ { s ∈ I_int | w s < a } := by
    intro s ⟨⟨hs1, hs2⟩, hwa⟩
    by_cases h1 : s ≤ -L + r
    · exact Or.inl (Or.inl ⟨hs1.le, h1⟩)
    · by_cases h2 : L - r ≤ s
      · exact Or.inl (Or.inr ⟨h2, hs2.le⟩)
      · exact Or.inr ⟨⟨lt_of_not_ge h1, lt_of_not_ge h2⟩, hwa⟩
  -- Bound interior set by Markov's inequality on ∫_{I_int} (w s)⁻¹:
  obtain ⟨hint_on, hbound⟩ := hint r hr_pos hr_lt
  have hnn : ∀ s ∈ I_int, 0 ≤ (w s)⁻¹ := fun s hs =>
    inv_nonneg.mpr (hwpos s ⟨by linarith [hs.1], by linarith [hs.2]⟩).le
  have hI_meas : MeasurableSet I_int := measurableSet_Ioo
  have hlint_eq : ENNReal.ofReal (∫ s in I_int, (w s)⁻¹) =
      ∫⁻ s in I_int, ENNReal.ofReal ((w s)⁻¹) :=
    ofReal_integral_eq_lintegral_ofReal hint_on ((ae_restrict_iff' hI_meas).mpr (Filter.Eventually.of_forall hnn))
  have hmarkov : ENNReal.ofReal a⁻¹ *
      (volume.restrict I_int) { s | ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal ((w s)⁻¹) } ≤
      ∫⁻ s in I_int, ENNReal.ofReal ((w s)⁻¹) :=
    mul_meas_ge_le_lintegral₀ hint_on.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal a⁻¹)
  have hsub_ge : { s ∈ I_int | w s < a } ⊆
      I_int ∩ { s | ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal ((w s)⁻¹) } := by
    intro s ⟨hsI, hwa⟩
    refine ⟨hsI, ENNReal.ofReal_le_ofReal ?_⟩
    have hws : 0 < w s := hwpos s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    exact (inv_le_inv₀ ha0 hws).mpr hwa.le
  have hint_set_le : volume { s ∈ I_int | w s < a } ≤
      ENNReal.ofReal (a * (C * (1 + |Real.log r|))) := by
    have h1 : volume { s ∈ I_int | w s < a } ≤
        (volume.restrict I_int) { s | ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal ((w s)⁻¹) } := by
      rw [Measure.restrict_apply' hI_meas, Set.inter_comm]
      exact measure_mono hsub_ge
    have ha_inv_pos : ENNReal.ofReal a⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha0)).ne'
    have h2 : ENNReal.ofReal a⁻¹ * volume { s ∈ I_int | w s < a } ≤
        ENNReal.ofReal (C * (1 + |Real.log r|)) := by
      calc ENNReal.ofReal a⁻¹ * volume { s ∈ I_int | w s < a }
          ≤ ENNReal.ofReal a⁻¹ *
              (volume.restrict I_int) { s | ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal ((w s)⁻¹) } := by
              gcongr
        _ ≤ ∫⁻ s in I_int, ENNReal.ofReal ((w s)⁻¹) := hmarkov
        _ = ENNReal.ofReal (∫ s in I_int, (w s)⁻¹) := hlint_eq.symm
        _ ≤ ENNReal.ofReal (C * (1 + |Real.log r|)) := ENNReal.ofReal_le_ofReal hbound
    have hmul : ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * volume { s ∈ I_int | w s < a }) ≤
        ENNReal.ofReal a * ENNReal.ofReal (C * (1 + |Real.log r|)) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha0.le, mul_inv_cancel₀ ha0.ne', ENNReal.ofReal_one,
      one_mul, ← ENNReal.ofReal_mul ha0.le] at hmul
    exact hmul
  -- Combine boundary strips (total measure 2 r = 2 a m₀) + interior:
  have hlog_r : 1 + |Real.log r| ≤ (1 + |Real.log m₀|) * (1 + |Real.log a|) := by
    have hlog_mul : Real.log r = Real.log a + Real.log m₀ := Real.log_mul ha0.ne' hm₀_pos.ne'
    have habs : |Real.log r| ≤ |Real.log a| + |Real.log m₀| := by
      rw [hlog_mul]; exact abs_add_le _ _
    nlinarith [abs_nonneg (Real.log a), abs_nonneg (Real.log m₀)]
  have htot_real : 2 * r + a * (C * (1 + |Real.log r|)) ≤ C' * a * (1 + |Real.log a|) := by
    have h1 : 2 * r ≤ (2 * m₀) * a * (1 + |Real.log a|) := by
      have : 1 ≤ 1 + |Real.log a| := by linarith [abs_nonneg (Real.log a)]
      nlinarith [hm₀_pos, ha0, show r = a * m₀ by rfl]
    have h2 : a * (C * (1 + |Real.log r|)) ≤ (C * (1 + |Real.log m₀|)) * a * (1 + |Real.log a|) := by
      have := mul_le_mul_of_nonneg_left hlog_r (mul_nonneg ha0.le hC.le)
      linarith
    have h3 : C * (1 + |Real.log m₀|) + 2 * m₀ ≤ C' := le_max_right _ _
    have hpos : 0 ≤ a * (1 + |Real.log a|) := by positivity
    nlinarith
  calc volume { s ∈ Ioo (-L) L | w s < a }
      ≤ volume (Icc (-L) (-L + r) ∪ Icc (L - r) L ∪ { s ∈ I_int | w s < a }) :=
          measure_mono hsplit
    _ ≤ volume (Icc (-L) (-L + r)) + volume (Icc (L - r) L) + volume { s ∈ I_int | w s < a } :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r + ENNReal.ofReal (a * (C * (1 + |Real.log r|))) := by
          rw [Real.volume_Icc, Real.volume_Icc]
          have heq1 : -L + r - -L = r := by ring
          have heq2 : L - (L - r) = r := by ring
          rw [heq1, heq2]
          gcongr
    _ = ENNReal.ofReal (2 * r + a * (C * (1 + |Real.log r|))) := by
          have h1 : 0 ≤ a * (C * (1 + |Real.log r|)) :=
            mul_nonneg ha0.le (mul_nonneg hC.le (by linarith [abs_nonneg (Real.log r)]))
          rw [← ENNReal.ofReal_add hr_pos.le hr_pos.le,
            ← ENNReal.ofReal_add (by linarith) h1]
          congr 1; ring
    _ ≤ ENNReal.ofReal (C' * a * (1 + |Real.log a|)) := ENNReal.ofReal_le_ofReal htot_real

/-! ## Part 4: Dyadic shell Hölder integrability (`sectiongain`, Theorem F `maintrace`) -/

/-- Hölder inequality on a finite-measure set `S` for `w⁻¹` raised to `p ∈ (0, 1)`:
`∫⁻ s in S, (w s)^(-p) ≤ (∫⁻ s in S, (w s)⁻¹)^p * (volume S)^(1 - p)`. -/
lemma lintegral_rpow_inv_le_holder
    {w : ℝ → ℝ} {S : Set ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hwmeas : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict S)) :
    ∫⁻ s in S, (ENNReal.ofReal (w s)⁻¹) ^ p ≤
      (∫⁻ s in S, ENNReal.ofReal (w s)⁻¹) ^ p * (volume S) ^ (1 - p) := by
  have hconj : Real.HolderConjugate (1 / p) (1 / (1 - p)) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · exact (one_lt_div hp0).mpr hp1
    · rw [one_div, inv_inv, one_div, inv_inv]; ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj
    (f := fun s => (ENNReal.ofReal (w s)⁻¹) ^ p) (g := fun _ => (1 : ℝ≥0∞))
    (hwmeas.pow_const p) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  have h1 : ∀ s, ((ENNReal.ofReal (w s)⁻¹) ^ p) ^ (1 / p) = ENNReal.ofReal (w s)⁻¹ := fun s => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  simp only [h1, one_div_one_div] at h
  exact h

/-- Convergent geometric-polynomial series `∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)^(-(j : ℝ) * α) * (1 + (j : ℝ))) < ⊤`
for every `α > 0`. -/
lemma tsum_dyadic_poly_lt_top {α : ℝ} (hα : 0 < α) :
    ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α) * (1 + (j : ℝ))) < ⊤ := by
  -- Use (1 + j) ≤ C * 2^(j * α / 2), so term ≤ C * (2^(-α/2))^j which is geometric with ratio < 1!
  set r : ℝ := (2 : ℝ) ^ (-(α / 2))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 1 + 2 / (α * Real.log 2)
  have hC : 0 < C := by positivity
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) * α) * (1 + (j : ℝ)) ≤ C * r ^ j := by
    intro j
    have hlin : (1 + (j : ℝ)) ≤ C * (2 : ℝ) ^ ((j : ℝ) * (α / 2)) := by
      have hexp : (j : ℝ) * (α / 2) * Real.log 2 ≤ (2 : ℝ) ^ ((j : ℝ) * (α / 2)) := by
        rw [Real.rpow_def_of_pos two_pos]
        have := Real.add_one_le_exp (Real.log 2 * ((j : ℝ) * (α / 2)))
        linarith
      have hge1 : 1 ≤ (2 : ℝ) ^ ((j : ℝ) * (α / 2)) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hj : (j : ℝ) ≤ (2 / (α * Real.log 2)) * (2 : ℝ) ^ ((j : ℝ) * (α / 2)) := by
        have hpos : 0 < α * Real.log 2 := mul_pos hα hlog2
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith
      simp only [C]; linarith
    have hpow : (2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * (α / 2)) = r ^ j := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast r j, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    calc (2 : ℝ) ^ (-(j : ℝ) * α) * (1 + (j : ℝ))
        ≤ (2 : ℝ) ^ (-(j : ℝ) * α) * (C * (2 : ℝ) ^ ((j : ℝ) * (α / 2))) :=
            mul_le_mul_of_nonneg_left hlin (Real.rpow_nonneg two_pos.le _)
      _ = C * ((2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * (α / 2))) := by ring
      _ = C * r ^ j := by rw [hpow]
  have hsum : Summable (fun j : ℕ => C * r ^ j) := (summable_geometric_of_lt_one hr0.le hr1).mul_left C
  calc ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α) * (1 + (j : ℝ)))
      ≤ ∑' j : ℕ, ENNReal.ofReal (C * r ^ j) :=
          ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hterm j))
    _ = ENNReal.ofReal (∑' j : ℕ, C * r ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC.le (pow_nonneg hr0.le j)) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Theorem F (`maintrace`) / Theorem `sectiongain` (L9276–9291 & L9413–9418):**
Given `d ≥ 3`, `L > 0`, `m = 2d + 1`, weight `w : ℝ → ℝ` on `(-L, L)` with
- `c_w * r_s² / (1 + |log r_s|) ≤ w s ≤ W` where `r_s = min 1 (L - |s|)`,
- `∫_{-L+r}^{L-r} (w s)⁻¹ ds ≤ C₁ (1 + |log r|)` for all `0 < r < min 1 L`,
- trace lower bound `P s ≥ c₀ * w s ^ (m + d - 1) / (r_s + w s) ^ ((d - 1)/2)` on `(-L, L)`,
we prove that for EVERY `0 < q < 4 / (11 d + 1)`:
`∫⁻ s in Ioo (-L) L, ENNReal.ofReal (P s ^ (-q)) < ⊤` (finite `L^q` reciprocal integral!). -/
theorem sectionGain_reciprocal_integrable
    {d : ℕ} {L c_w W C₁ c₀ q : ℝ} {w P : ℝ → ℝ}
    (hd : 3 ≤ d) (hL : 0 < L) (hcw : 0 < c_w) (hW : 0 < W) (hC₁ : 0 < C₁) (hc₀ : 0 < c₀)
    (hq0 : 0 < q) (hq : q < mainTraceExponent d)
    (hw_meas : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict (Ioo (-L) L)))
    (hw_bounds : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c_w * r_s ^ 2 / (1 + |Real.log r_s|) ≤ w s ∧ w s ≤ W)
    (hint : ∀ r : ℝ, 0 < r → r < min 1 L →
      IntegrableOn (fun s => (w s)⁻¹) (Ioo (-L + r) (L - r)) volume ∧
      (∫ s in Ioo (-L + r) (L - r), (w s)⁻¹) ≤ C₁ * (1 + |Real.log r|))
    (hP : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c₀ * w s ^ (3 * d) / (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ P s) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal ((P s) ^ (-q)) < ⊤ := by
  -- Step 1: Choose γ ∈ (0, 1/2) close enough to 1/2 so that p := q * (3d - γ (d - 1)/2) < 1!
  have hd1 : 1 ≤ d := by omega
  have h3d_eq : (3 : ℝ) * (d : ℝ) - ((d - 1 : ℕ) : ℝ) / 4 = (11 * (d : ℝ) + 1) / 4 := by
    rw [Nat.cast_sub hd1, Nat.cast_one]; ring
  have hq_val : q * ((3 : ℝ) * (d : ℝ) - ((d - 1 : ℕ) : ℝ) / 4) < 1 := by
    rw [h3d_eq]
    have hden_pos : 0 < 11 * (d : ℝ) + 1 := by positivity
    simp only [mainTraceExponent] at hq
    have := (lt_div_iff₀ hden_pos).mp hq
    linarith
  set gap : ℝ := 1 - q * ((3 : ℝ) * (d : ℝ) - ((d - 1 : ℕ) : ℝ) / 4)
  have hgap : 0 < gap := sub_pos.mpr hq_val
  have hd_sub_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set δγ : ℝ := min (1 / 4) (gap / (q * ((d - 1 : ℕ) : ℝ)))
  have hδγ_pos : 0 < δγ := lt_min (by norm_num) (div_pos hgap (mul_pos hq0 hd_sub_pos))
  set γ : ℝ := 1 / 2 - δγ
  have hγ0 : 0 < γ := by
    have hle : δγ ≤ 1 / 4 := min_le_left _ _
    have hγeq : γ = 1 / 2 - δγ := rfl
    linarith
  have hγhalf : γ < 1 / 2 := by
    have hγeq : γ = 1 / 2 - δγ := rfl
    linarith
  set p : ℝ := q * ((3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2)
  have hp_lt : p < 1 := by
    have hδγ_le : δγ ≤ gap / (q * ((d - 1 : ℕ) : ℝ)) := min_le_right _ _
    have hmul : δγ * (q * ((d - 1 : ℕ) : ℝ)) ≤ gap := (le_div_iff₀ (mul_pos hq0 hd_sub_pos)).mp hδγ_le
    have hrel : p = 1 - gap + (1 / 2) * (δγ * (q * ((d - 1 : ℕ) : ℝ))) := by
      simp only [p, γ, gap]; ring
    linarith
  have hp_pos : 0 < p := by
    have hinner : 0 < (3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact mul_pos hq0 hinner
  -- Step 2: Obtain C_γ such that r_s + w s ≤ C_γ * (w s)^γ, giving (P s)^(-q) ≤ K * (w s)^(-p)!
  obtain ⟨C_γ, hCγ_pos, hdom⟩ := edge_add_weight_le_rpow hcw hW hγ0 hγhalf
  set K : ℝ := (c₀ / C_γ ^ (((d - 1 : ℕ) : ℝ) / 2)) ^ (-q)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hc₀ (Real.rpow_pos_of_pos hCγ_pos _)) (-q)
  have hpointwise : ∀ s ∈ Ioo (-L) L, (P s) ^ (-q) ≤ K * ((w s)⁻¹) ^ p := by
    intro s hs
    set r_s : ℝ := min 1 (L - |s|)
    have hr0 : 0 < r_s := lt_min zero_lt_one (by
      have : |s| < L := abs_lt.mpr hs
      linarith)
    have hr1 : r_s ≤ 1 := min_le_left _ _
    obtain ⟨hwlow, hwW⟩ := hw_bounds s hs
    have hw0 : 0 < w s := lt_of_lt_of_le (by
      have : 0 < 1 + |Real.log r_s| := by linarith [abs_nonneg (Real.log r_s)]
      positivity) hwlow
    have hrw := hdom r_s (w s) hr0 hr1 hw0 hwW hwlow
    have hPlow := hP s hs
    have hP_step : (c₀ / C_γ ^ (((d - 1 : ℕ) : ℝ) / 2)) * (w s) ^ ((3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2) ≤ P s := by
      have hden_le : (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤
          C_γ ^ (((d - 1 : ℕ) : ℝ) / 2) * (w s) ^ (γ * ((d - 1 : ℕ) : ℝ) / 2) := by
        calc (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2)
            ≤ (C_γ * (w s) ^ γ) ^ (((d - 1 : ℕ) : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hrw (by positivity)
          _ = C_γ ^ (((d - 1 : ℕ) : ℝ) / 2) * (w s) ^ (γ * ((d - 1 : ℕ) : ℝ) / 2) := by
                rw [Real.mul_rpow hCγ_pos.le (Real.rpow_nonneg hw0.le _),
                  ← Real.rpow_mul hw0.le]
                congr 2; ring
      have hdiv_le : c₀ * (w s) ^ (3 * d) / (C_γ ^ (((d - 1 : ℕ) : ℝ) / 2) * (w s) ^ (γ * ((d - 1 : ℕ) : ℝ) / 2)) ≤
          c₀ * (w s) ^ (3 * d) / (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hden_le
      have hrew : c₀ * (w s) ^ (3 * d) / (C_γ ^ (((d - 1 : ℕ) : ℝ) / 2) * (w s) ^ (γ * ((d - 1 : ℕ) : ℝ) / 2)) =
          (c₀ / C_γ ^ (((d - 1 : ℕ) : ℝ) / 2)) * (w s) ^ ((3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2) := by
        rw [Real.rpow_sub hw0, ← Real.rpow_natCast (w s) (3 * d)]
        push_cast
        have hC0 : C_γ ^ (((d - 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hCγ_pos _).ne'
        have hw_p0 : (w s) ^ (γ * ((d - 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
        field_simp
      rw [← hrew]
      exact hdiv_le.trans hPlow
    have hpos_lhs : 0 < (c₀ / C_γ ^ (((d - 1 : ℕ) : ℝ) / 2)) *
        (w s) ^ ((3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2) :=
      mul_pos (div_pos hc₀ (Real.rpow_pos_of_pos hCγ_pos _)) (Real.rpow_pos_of_pos hw0 _)
    have hrp := Real.rpow_le_rpow_of_nonpos hpos_lhs hP_step (neg_nonpos.mpr hq0.le)
    rw [Real.mul_rpow (div_pos hc₀ (Real.rpow_pos_of_pos hCγ_pos _)).le (Real.rpow_nonneg hw0.le _),
      ← Real.rpow_mul hw0.le] at hrp
    have hexp_eq : ((3 : ℝ) * (d : ℝ) - γ * ((d - 1 : ℕ) : ℝ) / 2) * (-q) = -p := by
      simp only [p]; ring
    rw [hexp_eq, Real.rpow_neg hw0.le, ← Real.inv_rpow hw0.le] at hrp
    exact hrp
  -- Step 3: Reduce to showing ∫⁻ s in Ioo (-L) L, (ENNReal.ofReal (w s)⁻¹)^p < ⊤
  suffices hwp : ∫⁻ s in Ioo (-L) L, (ENNReal.ofReal (w s)⁻¹) ^ p < ⊤ by
    have hle : ∫⁻ s in Ioo (-L) L, ENNReal.ofReal ((P s) ^ (-q)) ≤
        ENNReal.ofReal K * ∫⁻ s in Ioo (-L) L, (ENNReal.ofReal (w s)⁻¹) ^ p := by
      rw [← lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall (fun s hs => ?_))
      have hws : 0 < w s := lt_of_lt_of_le (by
        have hr0 : 0 < min 1 (L - |s|) := lt_min zero_lt_one (by linarith [abs_lt.mpr hs])
        have : 0 < 1 + |Real.log (min 1 (L - |s|))| := by linarith [abs_nonneg (Real.log (min 1 (L - |s|)))]
        positivity) (hw_bounds s hs).1
      calc ENNReal.ofReal ((P s) ^ (-q))
          ≤ ENNReal.ofReal (K * ((w s)⁻¹) ^ p) := ENNReal.ofReal_le_ofReal (hpointwise s hs)
        _ = ENNReal.ofReal K * ENNReal.ofReal (((w s)⁻¹) ^ p) := ENNReal.ofReal_mul hK_pos.le
        _ = ENNReal.ofReal K * (ENNReal.ofReal (w s)⁻¹) ^ p := by
              rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hws.le) hp_pos.le]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwp)
  -- Step 4: Decompose Ioo (-L) L into compact interior + dyadic shells S_j = {2^(-j-1) * m₀ < L - |s| ≤ 2^(-j) * m₀}
  set m₀ : ℝ := min 1 L / 2
  have hm₀_pos : 0 < m₀ := div_pos (lt_min zero_lt_one hL) two_pos
  have hm₀_lt : m₀ < min 1 L := half_lt_self (lt_min zero_lt_one hL)
  set I_core : Set ℝ := Ioo (-L + m₀) (L - m₀)
  set S : ℕ → Set ℝ := fun j =>
    { s ∈ Ioo (-L) L | m₀ * (2 : ℝ) ^ (-(j : ℝ) - 1) < L - |s| ∧ L - |s| ≤ m₀ * (2 : ℝ) ^ (-(j : ℝ)) }
  have hcover : Ioo (-L) L ⊆ I_core ∪ ⋃ j : ℕ, S j := by
    intro s hs
    by_cases hcore : m₀ < L - |s|
    · left
      have habs : |s| < L - m₀ := by linarith
      have ⟨h1, h2⟩ := abs_lt.mp habs
      exact ⟨by linarith, h2⟩
    · right
      push_neg at hcore
      have hd_pos : 0 < L - |s| := by linarith [abs_lt.mpr hs]
      have hratio_ge : 1 ≤ m₀ / (L - |s|) := (one_le_div hd_pos).mpr hcore
      -- Choose j = ⌊Real.logb 2 (m₀ / (L - |s|))⌋₊
      have hlog_nn : 0 ≤ Real.log (m₀ / (L - |s|)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hratio_ge) (Real.log_pos one_lt_two).le
      set j : ℕ := ⌊Real.log (m₀ / (L - |s|)) / Real.log 2⌋₊
      refine Set.mem_iUnion.mpr ⟨j, hs, ?_, ?_⟩
      · have hjlt : Real.log (m₀ / (L - |s|)) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlt2 : m₀ / (L - |s|) < (2 : ℝ) ^ ((j : ℝ) + 1) := by
          rw [Real.rpow_def_of_pos two_pos]
          have := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp hjlt
          have h1 := Real.exp_lt_exp.mpr this
          rwa [Real.exp_log (div_pos hm₀_pos hd_pos), mul_comm] at h1
        have hpos2 : 0 < (2 : ℝ) ^ ((j : ℝ) + 1) := Real.rpow_pos_of_pos two_pos _
        have hinv : m₀ * (2 : ℝ) ^ (-(j : ℝ) - 1) = m₀ / (2 : ℝ) ^ ((j : ℝ) + 1) := by
          rw [show -(j : ℝ) - 1 = -((j : ℝ) + 1) by ring, Real.rpow_neg two_pos.le, div_eq_mul_inv]
        rw [hinv, div_lt_iff₀ hpos2]
        have := (div_lt_iff₀ hd_pos).mp hlt2
        linarith
      · have hjle : (j : ℝ) ≤ Real.log (m₀ / (L - |s|)) / Real.log 2 := Nat.floor_le hlog_nn
        have hle2 : (2 : ℝ) ^ (j : ℝ) ≤ m₀ / (L - |s|) := by
          rw [Real.rpow_def_of_pos two_pos]
          have := (le_div_iff₀ (Real.log_pos one_lt_two)).mp hjle
          have h1 := Real.exp_le_exp.mpr this
          rwa [Real.exp_log (div_pos hm₀_pos hd_pos), mul_comm] at h1
        have hpos2 : 0 < (2 : ℝ) ^ (j : ℝ) := Real.rpow_pos_of_pos two_pos _
        have hinv : m₀ * (2 : ℝ) ^ (-(j : ℝ)) = m₀ / (2 : ℝ) ^ (j : ℝ) := by
          rw [Real.rpow_neg two_pos.le, div_eq_mul_inv]
        rw [hinv, le_div_iff₀ hpos2]
        have := (le_div_iff₀ hd_pos).mp hle2
        linarith
  -- Bound integral on I_core:
  have hcore_lt : ∫⁻ s in I_core, (ENNReal.ofReal (w s)⁻¹) ^ p < ⊤ := by
    have hIsub : I_core ⊆ Ioo (-L) L := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmeas_core : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict I_core) :=
      hw_meas.mono_measure (Measure.restrict_mono hIsub le_rfl)
    have hhold := lintegral_rpow_inv_le_holder hp_pos hp_lt hmeas_core
    obtain ⟨hint_c, hbd_c⟩ := hint m₀ hm₀_pos hm₀_lt
    have hlint_c : ∫⁻ s in I_core, ENNReal.ofReal (w s)⁻¹ < ⊤ := by
      have hnn : ∀ s ∈ I_core, 0 ≤ (w s)⁻¹ := fun s hs =>
        inv_nonneg.mpr (lt_of_lt_of_le (by
          have hr0 : 0 < min 1 (L - |s|) := lt_min zero_lt_one (by linarith [abs_lt.mpr (hIsub hs)])
          have : 0 < 1 + |Real.log (min 1 (L - |s|))| := by linarith [abs_nonneg (Real.log (min 1 (L - |s|)))]
          positivity) (hw_bounds s (hIsub hs)).1).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_c ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))]
      exact ENNReal.ofReal_lt_top
    have hvol_c : volume I_core < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hhold (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hlint_c.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hvol_c.ne))
  -- Bound each shell S j by Hölder:
  -- Each S j ⊆ Ioo (-L + r_j) (L - r_j) with r_j = m₀ * 2^(-j - 1) < min 1 L,
  -- AND volume (S j) ≤ 2 * (m₀ * 2^(-j))!
  set K_sh : ℝ := (C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2)) ^ p * (2 * m₀) ^ (1 - p)
  have hKsh_pos : 0 < K_sh := by
    have : 0 < 1 + |Real.log (m₀ / 2)| + Real.log 2 := by
      linarith [abs_nonneg (Real.log (m₀ / 2)), Real.log_pos one_lt_two]
    positivity
  have hshell_le : ∀ j : ℕ, ∫⁻ s in S j, (ENNReal.ofReal (w s)⁻¹) ^ p ≤
      ENNReal.ofReal K_sh * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (1 - p)) * (1 + (j : ℝ))) := by
    intro j
    set r_j : ℝ := m₀ * (2 : ℝ) ^ (-(j : ℝ) - 1)
    have hrj_pos : 0 < r_j := mul_pos hm₀_pos (Real.rpow_pos_of_pos two_pos _)
    have hrj_lt : r_j < min 1 L := by
      have h2le : (2 : ℝ) ^ (-(j : ℝ) - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      calc r_j ≤ m₀ * 1 := mul_le_mul_of_nonneg_left h2le hm₀_pos.le
        _ = m₀ := mul_one _
        _ < min 1 L := hm₀_lt
    have hSj_sub_int : S j ⊆ Ioo (-L + r_j) (L - r_j) := by
      intro s ⟨_, hr1, _⟩
      have habs : |s| < L - r_j := by linarith
      have ⟨h1, h2⟩ := abs_lt.mp habs
      exact ⟨by linarith, h2⟩
    have hSj_sub_L : S j ⊆ Ioo (-L) L := fun _ hs => hs.1
    have hmeas_j : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict (S j)) :=
      hw_meas.mono_measure (Measure.restrict_mono hSj_sub_L le_rfl)
    have hhold := lintegral_rpow_inv_le_holder hp_pos hp_lt hmeas_j
    -- Bound ∫⁻_{S j} w⁻¹ ≤ ∫⁻_{(-L+r_j, L-r_j)} w⁻¹ ≤ C₁ (1 + |log r_j|)
    obtain ⟨hint_j, hbd_j⟩ := hint r_j hrj_pos hrj_lt
    have hnn_j : ∀ s ∈ Ioo (-L + r_j) (L - r_j), 0 ≤ (w s)⁻¹ := fun s hs =>
      inv_nonneg.mpr (lt_of_lt_of_le (by
        have hsL : s ∈ Ioo (-L) L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hr0 : 0 < min 1 (L - |s|) := lt_min zero_lt_one (by linarith [abs_lt.mpr hsL])
        have : 0 < 1 + |Real.log (min 1 (L - |s|))| := by linarith [abs_nonneg (Real.log (min 1 (L - |s|)))]
        positivity) (hw_bounds s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1).le
    have hlint_j : ∫⁻ s in S j, ENNReal.ofReal (w s)⁻¹ ≤
        ENNReal.ofReal (C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2) * (1 + (j : ℝ))) := by
      have h1 : ∫⁻ s in S j, ENNReal.ofReal (w s)⁻¹ ≤
          ∫⁻ s in Ioo (-L + r_j) (L - r_j), ENNReal.ofReal (w s)⁻¹ :=
        lintegral_mono_set hSj_sub_int
      rw [← ofReal_integral_eq_lintegral_ofReal hint_j ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn_j))] at h1
      have hlog_rj : 1 + |Real.log r_j| ≤ (1 + |Real.log (m₀ / 2)| + Real.log 2) * (1 + (j : ℝ)) := by
        have hrj_eq : r_j = (m₀ / 2) * (2 : ℝ) ^ (-(j : ℝ)) := by
          simp only [r_j]
          rw [show -(j : ℝ) - 1 = -(j : ℝ) + (-1) by ring, Real.rpow_add two_pos,
            Real.rpow_neg_one]
          ring
        rw [hrj_eq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne',
          Real.log_rpow two_pos]
        have habs : |Real.log (m₀ / 2) + -(j : ℝ) * Real.log 2| ≤
            |Real.log (m₀ / 2)| + (j : ℝ) * Real.log 2 := by
          have hterm2 : |-(j : ℝ) * Real.log 2| = (j : ℝ) * Real.log 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg j),
              abs_of_pos (Real.log_pos one_lt_two)]
          calc |Real.log (m₀ / 2) + -(j : ℝ) * Real.log 2|
              ≤ |Real.log (m₀ / 2)| + |-(j : ℝ) * Real.log 2| := abs_add_le _ _
            _ = |Real.log (m₀ / 2)| + (j : ℝ) * Real.log 2 := by rw [hterm2]
        nlinarith [abs_nonneg (Real.log (m₀ / 2)), Real.log_pos one_lt_two, Nat.cast_nonneg (α := ℝ) j]
      exact h1.trans (ENNReal.ofReal_le_ofReal (hbd_j.trans (by
        have := mul_le_mul_of_nonneg_left hlog_rj hC₁.le
        linarith)))
    -- Bound volume (S j) ≤ ENNReal.ofReal (2 * m₀ * 2^(-j)):
    have hvol_j : volume (S j) ≤ ENNReal.ofReal ((2 * m₀) * (2 : ℝ) ^ (-(j : ℝ))) := by
      set u : ℝ := m₀ * (2 : ℝ) ^ (-(j : ℝ))
      have hsub_u : S j ⊆ Icc (-L) (-L + u) ∪ Icc (L - u) L := by
        intro s ⟨⟨hs1, hs2⟩, _, hle⟩
        by_cases hs0 : 0 ≤ s
        · right; rw [abs_of_nonneg hs0] at hle; exact ⟨by linarith, hs2.le⟩
        · left; rw [abs_of_neg (lt_of_not_ge hs0)] at hle; exact ⟨hs1.le, by linarith⟩
      calc volume (S j)
          ≤ volume (Icc (-L) (-L + u) ∪ Icc (L - u) L) := measure_mono hsub_u
        _ ≤ volume (Icc (-L) (-L + u)) + volume (Icc (L - u) L) := measure_union_le _ _
        _ = ENNReal.ofReal u + ENNReal.ofReal u := by
              rw [Real.volume_Icc, Real.volume_Icc]
              congr 1 <;> [congr 1; congr 1] <;> ring
        _ = ENNReal.ofReal ((2 * m₀) * (2 : ℝ) ^ (-(j : ℝ))) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; simp only [u]; ring
    -- Combine via Hölder:
    have h1 := ENNReal.rpow_le_rpow hlint_j hp_pos.le
    have h2 := ENNReal.rpow_le_rpow hvol_j (by linarith : 0 ≤ 1 - p)
    have hprod := mul_le_mul' h1 h2
    refine hhold.trans (hprod.trans ?_)
    have hbase_nn : 0 ≤ C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2) := by
      have : 0 ≤ 1 + |Real.log (m₀ / 2)| + Real.log 2 := by
        linarith [abs_nonneg (Real.log (m₀ / 2)), Real.log_pos one_lt_two]
      exact mul_nonneg hC₁.le this
    have h1j_nn : 0 ≤ 1 + (j : ℝ) := by positivity
    have h2m_nn : 0 ≤ 2 * m₀ * (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    have hlhs_eq :
        ENNReal.ofReal (C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2) * (1 + (j : ℝ))) ^ p *
        ENNReal.ofReal (2 * m₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ (1 - p) =
        ENNReal.ofReal ((C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2) * (1 + (j : ℝ))) ^ p *
          (2 * m₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ (1 - p)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hbase_nn h1j_nn) _),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hbase_nn h1j_nn) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg h2m_nn (by linarith)]
    rw [hlhs_eq, ← ENNReal.ofReal_mul hKsh_pos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hbase_nn h1j_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg two_pos.le _),
      ← Real.rpow_mul two_pos.le]
    have h1j_le : (1 + (j : ℝ)) ^ p ≤ 1 + (j : ℝ) := by
      calc (1 + (j : ℝ)) ^ p ≤ (1 + (j : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hp_lt.le
        _ = 1 + (j : ℝ) := Real.rpow_one _
    have hcalc : (C₁ * (1 + |Real.log (m₀ / 2)| + Real.log 2)) ^ p * (1 + (j : ℝ)) ^ p *
        ((2 * m₀) ^ (1 - p) * (2 : ℝ) ^ (-(j : ℝ) * (1 - p))) =
        K_sh * ((2 : ℝ) ^ (-(j : ℝ) * (1 - p)) * (1 + (j : ℝ)) ^ p) := by
      simp only [K_sh]; ring
    rw [hcalc]
    apply mul_le_mul_of_nonneg_left _ hKsh_pos.le
    exact mul_le_mul_of_nonneg_left h1j_le (Real.rpow_nonneg two_pos.le _)
  -- Step 5: Sum over I_core and all dyadic shells S j!
  have hsum_shells : ∑' j : ℕ, ∫⁻ s in S j, (ENNReal.ofReal (w s)⁻¹) ^ p < ⊤ := by
    calc ∑' j : ℕ, ∫⁻ s in S j, (ENNReal.ofReal (w s)⁻¹) ^ p
        ≤ ∑' j : ℕ, (ENNReal.ofReal K_sh *
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (1 - p)) * (1 + (j : ℝ)))) :=
            tsum_le_tsum hshell_le
      _ = ENNReal.ofReal K_sh *
            ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (1 - p)) * (1 + (j : ℝ))) :=
            ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_dyadic_poly_lt_top (by linarith))
  calc ∫⁻ s in Ioo (-L) L, (ENNReal.ofReal (w s)⁻¹) ^ p
      ≤ ∫⁻ s in (I_core ∪ ⋃ j : ℕ, S j), (ENNReal.ofReal (w s)⁻¹) ^ p :=
          lintegral_mono_set hcover
    _ ≤ (∫⁻ s in I_core, (ENNReal.ofReal (w s)⁻¹) ^ p) +
        (∫⁻ s in ⋃ j : ℕ, S j, (ENNReal.ofReal (w s)⁻¹) ^ p) :=
          lintegral_union_le _ _ _
    _ ≤ (∫⁻ s in I_core, (ENNReal.ofReal (w s)⁻¹) ^ p) +
        ∑' j : ℕ, ∫⁻ s in S j, (ENNReal.ofReal (w s)⁻¹) ^ p :=
          add_le_add le_rfl (lintegral_iUnion_le S (fun s => (ENNReal.ofReal (w s)⁻¹) ^ p))
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hcore_lt, hsum_shells⟩

/-! ## Part 5: Truncated reciprocal bound ⇒ a.e. positivity & `L^q` integrability (`reciprocaltrace`, L6402–6425) -/

/-- **Theorem `reciprocaltrace` (deduction from truncated reciprocal bound, L6413–6423):**
If `P ≥ 0` is measurable on a finite-measure measurable set `J` and for all `R ≥ 1`
`∫⁻ x in J, min (ENNReal.ofReal R) (ENNReal.ofReal D / ENNReal.ofReal (P x)) ≤ ENNReal.ofReal (A * (1 + Real.log R) ^ p)`,
then:
1. `P x > 0` for a.e. `x ∈ J`;
2. for every `0 < q < 1`, `∫⁻ x in J, (ENNReal.ofReal D / ENNReal.ofReal (P x)) ^ q < ⊤`. -/
theorem reciprocalTrace_ae_pos_and_Lq
    {P : ℝ → ℝ} {J : Set ℝ} {D A p : ℝ}
    (hD : 0 < D) (hA : 0 < A) (hp : 0 ≤ p)
    (hJmeas : MeasurableSet J) (hJfin : volume J < ⊤)
    (hPnn : ∀ x ∈ J, 0 ≤ P x)
    (hPmeas : Measurable P)
    (htrunc : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ x in J, min (ENNReal.ofReal R) (ENNReal.ofReal D / ENNReal.ofReal (P x)) ≤
        ENNReal.ofReal (A * (1 + Real.log R) ^ p)) :
    (∀ᵐ x ∂(volume.restrict J), 0 < P x) ∧
    ∀ q : ℝ, 0 < q → q < 1 →
      ∫⁻ x in J, (ENNReal.ofReal D / ENNReal.ofReal (P x)) ^ q < ⊤ := by
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal D / ENNReal.ofReal (P x)
  have hFmeas : Measurable F := measurable_const.div (ENNReal.measurable_ofReal.comp hPmeas)
  -- First, superlevel tail bound: for every R ≥ 1, volume {x ∈ J | F x ≥ R} ≤ A (1 + log R)^p / R!
  have htail : ∀ R : ℝ, 1 ≤ R →
      (volume.restrict J) { x | ENNReal.ofReal R ≤ F x } ≤
        ENNReal.ofReal (A * (1 + Real.log R) ^ p / R) := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have h1 : ENNReal.ofReal R * (volume.restrict J) { x | ENNReal.ofReal R ≤ F x } ≤
        ∫⁻ x in J, min (ENNReal.ofReal R) (F x) := by
      have hmin_meas : AEMeasurable (fun x => min (ENNReal.ofReal R) (F x)) (volume.restrict J) :=
        (measurable_const.min hFmeas).aemeasurable
      have hmark := mul_meas_ge_le_lintegral₀ hmin_meas (ENNReal.ofReal R)
      have hsub : { x | ENNReal.ofReal R ≤ F x } ⊆
          { x | ENNReal.ofReal R ≤ min (ENNReal.ofReal R) (F x) } :=
        fun _ hx => Set.mem_setOf.mpr (le_min le_rfl hx)
      have hm : (volume.restrict J) { x | ENNReal.ofReal R ≤ F x } ≤
          (volume.restrict J) { x | ENNReal.ofReal R ≤ min (ENNReal.ofReal R) (F x) } :=
        measure_mono hsub
      exact (by gcongr : ENNReal.ofReal R * (volume.restrict J) { x | ENNReal.ofReal R ≤ F x } ≤
        ENNReal.ofReal R * (volume.restrict J) { x | ENNReal.ofReal R ≤ min (ENNReal.ofReal R) (F x) }).trans hmark
    have h2 := h1.trans (htrunc R hR)
    have hmul : ENNReal.ofReal R⁻¹ * (ENNReal.ofReal R * (volume.restrict J) { x | ENNReal.ofReal R ≤ F x }) ≤
        ENNReal.ofReal R⁻¹ * ENNReal.ofReal (A * (1 + Real.log R) ^ p) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le), inv_mul_cancel₀ hRpos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)] at hmul
    simpa [div_eq_inv_mul] using hmul
  constructor
  · -- Part 1: P x > 0 a.e. on J (equivalently {x ∈ J | P x = 0} has measure 0)
    have hzero_le : ∀ n : ℕ, (volume.restrict J) { x | P x ≤ 0 } ≤
        ENNReal.ofReal (A * (1 + Real.log (2 ^ n : ℝ)) ^ p / (2 ^ n : ℝ)) := by
      intro n
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      have hsub : { x | P x ≤ 0 } ⊆ { x | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ F x } := by
        intro x hx
        have hP0 : ENNReal.ofReal (P x) = 0 := ENNReal.ofReal_eq_zero.mpr hx
        simp only [Set.mem_setOf_eq, F, hP0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hD).ne']
        exact le_top
      exact (measure_mono hsub).trans (htail ((2 : ℝ) ^ n) h2n)
    have hmeas0 : (volume.restrict J) { x | P x ≤ 0 } = 0 := by
      apply le_antisymm _ bot_le
      have htend : Filter.Tendsto (fun n : ℕ => A * (1 + Real.log ((2 : ℝ) ^ n)) ^ p / (2 : ℝ) ^ n)
          Filter.atTop (nhds 0) := by
        have hdom : ∀ n : ℕ, 0 ≤ A * (1 + Real.log ((2 : ℝ) ^ n)) ^ p / (2 : ℝ) ^ n := fun n => by
          have : 0 ≤ Real.log ((2 : ℝ) ^ n) := Real.log_nonneg (one_le_pow₀ one_le_two)
          positivity
        set k : ℕ := ⌈p⌉₊
        have hpow_le : ∀ n : ℕ, (1 + Real.log ((2 : ℝ) ^ n)) ^ p ≤ (1 + (n : ℝ)) ^ k := by
          intro n
          have hlog : Real.log ((2 : ℝ) ^ n) ≤ (n : ℝ) := by
            rw [Real.log_pow]
            have hlog2_le : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos two_pos; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hbase : 1 ≤ 1 + Real.log ((2 : ℝ) ^ n) := by
            linarith [Real.log_nonneg (one_le_pow₀ (one_le_two) (n := n))]
          calc (1 + Real.log ((2 : ℝ) ^ n)) ^ p
              ≤ (1 + (n : ℝ)) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
            _ ≤ (1 + (n : ℝ)) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_ceil p)
            _ = (1 + (n : ℝ)) ^ k := Real.rpow_natCast _ k
        have htend_poly : Filter.Tendsto (fun n : ℕ => A * ((1 + (n : ℝ)) ^ k / (2 : ℝ) ^ n))
            Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 + (n : ℝ)) ^ k / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
            have hshift : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n + 1))
                Filter.atTop (nhds 0) :=
              (tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).comp (Filter.tendsto_add_atTop_nat 1)
            have h2 := hshift.const_mul (2 : ℝ)
            simp only [mul_zero] at h2
            refine h2.congr (fun n => ?_)
            rw [pow_succ, Nat.cast_add, Nat.cast_one]
            field_simp; ring
          simpa using h0.const_mul A
        refine squeeze_zero hdom (fun n => ?_) htend_poly
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hpow_le n) (pow_nonneg two_pos.le n)) hA.le
      have htend_enn : Filter.Tendsto (fun n : ℕ =>
          ENNReal.ofReal (A * (1 + Real.log ((2 : ℝ) ^ n)) ^ p / (2 : ℝ) ^ n))
          Filter.atTop (nhds 0) := by
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp htend
        rw [ENNReal.ofReal_zero] at hcomp
        exact hcomp
      exact ge_of_tendsto htend_enn (Filter.Eventually.of_forall hzero_le)
    rw [ae_iff]
    simpa [not_lt] using hmeas0
  · -- Part 2: For 0 < q < 1, dyadic decomposition of F^q gives finite integral!
    intro q hq0 hq1
    have hsplit_fn : ∀ x, (F x) ^ q ≤
        1 + ∑' k : ℕ, (Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x) := by
      intro x
      by_cases h1 : F x ≤ 1
      · calc (F x) ^ q ≤ (1 : ℝ≥0∞) ^ q := ENNReal.rpow_le_rpow h1 hq0.le
          _ = 1 := ENNReal.one_rpow q
          _ ≤ 1 + _ := le_self_add
      · push_neg at h1
        by_cases htop : F x = ⊤
        · have hall : ∀ k : ℕ, x ∈ { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y } := fun k => by
            simp [htop]
          have htsum_top : ∑' k : ℕ, (Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x) = ⊤ := by
            simp only [Set.indicator_of_mem (hall _)]
            have hge1 : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) := fun k => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (one_le_pow₀ one_le_two) hq0.le)
            have h1top : (∑' (_ : ℕ), (1 : ℝ≥0∞)) = ⊤ := by simp
            exact top_unique (h1top ▸ tsum_le_tsum hge1)
          rw [htop, htsum_top, add_top]
          exact le_top
        · set r : ℝ := (F x).toReal
          have hr1 : 1 < r := by
            have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
            simpa using this
          have hFx_eq : F x = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
          set k : ℕ := ⌊Real.log r / Real.log 2⌋₊
          have h2k_le : (2 : ℝ) ^ k ≤ r := by
            have hkle : (k : ℝ) ≤ Real.log r / Real.log 2 :=
              Nat.floor_le (div_nonneg (Real.log_nonneg hr1.le) (Real.log_pos one_lt_two).le)
            have h1' := Real.exp_le_exp.mpr ((le_div_iff₀ (Real.log_pos one_lt_two)).mp hkle)
            rw [Real.exp_log (lt_trans zero_lt_one hr1), Real.exp_nat_mul,
              Real.exp_log two_pos] at h1'
            exact h1'
          have hr_lt : r < (2 : ℝ) ^ (k + 1) := by
            have hklt : Real.log r / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
            have h1' := Real.exp_lt_exp.mpr ((div_lt_iff₀ (Real.log_pos one_lt_two)).mp hklt)
            rw [Real.exp_log (lt_trans zero_lt_one hr1), ← Nat.cast_succ, Real.exp_nat_mul,
              Real.exp_log two_pos] at h1'
            exact h1'
          have hmem : x ∈ { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y } := by
            rw [Set.mem_setOf_eq, hFx_eq]; exact ENNReal.ofReal_le_ofReal h2k_le
          have hterm_le : (F x) ^ q ≤
              Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
                (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x := by
            rw [Set.indicator_of_mem hmem]
            calc (F x) ^ q = ENNReal.ofReal r ^ q := by rw [hFx_eq]
              _ = ENNReal.ofReal (r ^ q) := ENNReal.ofReal_rpow_of_nonneg (by linarith) hq0.le
              _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) :=
                  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) hr_lt.le hq0.le)
          have hle_sum : Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x ≤
              ∑' n : ℕ, Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ F y }
                (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ q)) x :=
            le_tsum (f := fun n : ℕ => Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ q)) x) k
          exact hterm_le.trans (hle_sum.trans le_add_self)
    have hmeas_ind : ∀ k : ℕ, Measurable (Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
        (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q))) := fun k =>
      measurable_const.indicator (measurableSet_le measurable_const hFmeas)
    have hlint_le : ∫⁻ x in J, (F x) ^ q ≤
        volume J + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) *
          (volume.restrict J) { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y } := by
      calc ∫⁻ x in J, (F x) ^ q
          ≤ ∫⁻ x in J, (1 + ∑' k : ℕ, Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x) :=
              lintegral_mono hsplit_fn
        _ = (∫⁻ _x in J, (1 : ℝ≥0∞)) +
            ∫⁻ x in J, ∑' k : ℕ, Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x := by
              rw [lintegral_add_left measurable_const]
        _ = volume J + ∑' k : ℕ, ∫⁻ x in J, Set.indicator { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)) x := by
              simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
              rw [lintegral_tsum (fun k => (hmeas_ind k).aemeasurable)]
        _ ≤ volume J + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) *
              (volume.restrict J) { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y } := by
              gcongr with k
              exact lintegral_indicator_const_le _ _
    have hsum_lt : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) *
        (volume.restrict J) { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y } < ⊤ := by
      set α : ℝ := 1 - q
      have hα : 0 < α := by linarith
      set K_nat : ℕ := ⌈p⌉₊
      have hterm_summable : Summable (fun k : ℕ =>
          ((2 : ℝ) ^ (k + 1)) ^ q * (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p / (2 : ℝ) ^ k)) := by
        have hmaj : Summable (fun k : ℕ => (2 : ℝ) ^ q * A * ((1 + (k : ℝ)) ^ K_nat / ((2 : ℝ) ^ α) ^ k)) := by
          have hbase : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
          have h0 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ K_nat / ((2 : ℝ) ^ α) ^ (k + 1)) := by
            have hs0 := summable_pow_mul_geometric_of_norm_lt_one K_nat (r := ((2 : ℝ) ^ α)⁻¹)
              (by rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_lt_one_of_one_lt₀ hbase)
            refine (hs0.comp_injective Nat.succ_injective).congr (fun k => ?_)
            simp only [Function.comp_apply, inv_pow, div_eq_mul_inv]
          have h1 := h0.mul_left ((2 : ℝ) ^ α)
          have h2 : Summable (fun k : ℕ => (1 + (k : ℝ)) ^ K_nat / ((2 : ℝ) ^ α) ^ k) := by
            refine h1.congr (fun k => ?_)
            rw [pow_succ, Nat.cast_add, Nat.cast_one]
            have hne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
            field_simp; ring
          exact h2.mul_left ((2 : ℝ) ^ q * A)
        refine Summable.of_nonneg_of_le (fun k => by
          have : 0 ≤ Real.log ((2 : ℝ) ^ k) := Real.log_nonneg (one_le_pow₀ one_le_two)
          positivity) (fun k => ?_) hmaj
        have hlog : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
          rw [Real.log_pow]
          have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hpow_le : (1 + Real.log ((2 : ℝ) ^ k)) ^ p ≤ (1 + (k : ℝ)) ^ K_nat := by
          have hbase : 1 ≤ 1 + Real.log ((2 : ℝ) ^ k) := by
            linarith [Real.log_nonneg (one_le_pow₀ one_le_two (n := k))]
          calc (1 + Real.log ((2 : ℝ) ^ k)) ^ p
              ≤ (1 + (k : ℝ)) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
            _ ≤ (1 + (k : ℝ)) ^ (K_nat : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.le_ceil p)
            _ = (1 + (k : ℝ)) ^ K_nat := Real.rpow_natCast _ K_nat
        have hrew : ((2 : ℝ) ^ (k + 1)) ^ q / (2 : ℝ) ^ k = (2 : ℝ) ^ q / ((2 : ℝ) ^ α) ^ k := by
          rw [pow_succ, Real.mul_rpow (pow_nonneg two_pos.le k) two_pos.le,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ α) k, ← Real.rpow_mul two_pos.le]
          have hne1 : (2 : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have hne2 : (2 : ℝ) ^ (α * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          rw [div_eq_div_iff hne1 hne2]
          calc (2 : ℝ) ^ ((k : ℝ) * q) * (2 : ℝ) ^ q * (2 : ℝ) ^ (α * (k : ℝ))
              = (2 : ℝ) ^ q * ((2 : ℝ) ^ ((k : ℝ) * q) * (2 : ℝ) ^ (α * (k : ℝ))) := by ring
            _ = (2 : ℝ) ^ q * (2 : ℝ) ^ ((k : ℝ) * q + α * (k : ℝ)) := by rw [← Real.rpow_add two_pos]
            _ = (2 : ℝ) ^ q * (2 : ℝ) ^ (k : ℝ) := by congr 2; simp only [α]; ring
        calc ((2 : ℝ) ^ (k + 1)) ^ q * (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p / (2 : ℝ) ^ k)
            = (((2 : ℝ) ^ (k + 1)) ^ q / (2 : ℝ) ^ k) * (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p) := by ring
          _ = ((2 : ℝ) ^ q / ((2 : ℝ) ^ α) ^ k) * (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p) := by rw [hrew]
          _ ≤ ((2 : ℝ) ^ q / ((2 : ℝ) ^ α) ^ k) * (A * (1 + (k : ℝ)) ^ K_nat) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hA.le) (by positivity)
          _ = (2 : ℝ) ^ q * A * ((1 + (k : ℝ)) ^ K_nat / ((2 : ℝ) ^ α) ^ k) := by ring
      calc ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) *
            (volume.restrict J) { y | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ F y }
          ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q) *
              ENNReal.ofReal (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p / (2 : ℝ) ^ k) := by
              gcongr with k
              exact htail ((2 : ℝ) ^ k) (one_le_pow₀ one_le_two)
        _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q *
              (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p / (2 : ℝ) ^ k)) := by
              congr 1; ext k; rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ (k + 1)) ^ q *
              (A * (1 + Real.log ((2 : ℝ) ^ k)) ^ p / (2 : ℝ) ^ k)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by
                have : 0 ≤ Real.log ((2 : ℝ) ^ k) := Real.log_nonneg (one_le_pow₀ one_le_two)
                positivity) hterm_summable).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hlint_le (ENNReal.add_lt_top.mpr ⟨hJfin, hsum_lt⟩)

/-! ## Part 6: Moving-edge corollary & `firstmomentricci` curvature-range inequality (L19771–19774) -/

/-- **Theorem `movingedge` (L9076):** Reciprocal integrability on `(-L, L)` holds
for every `0 < q < 1 / (m + 3 d / 4) = 4 / (11 d + 4)` (strictly included in
`sectiongain`'s improved range `0 < q < 4 / (11 d + 1)`). -/
theorem movingEdge_reciprocal_integrable
    {d : ℕ} {L c_w W C₁ c₀ q : ℝ} {w P : ℝ → ℝ}
    (hd : 3 ≤ d) (hL : 0 < L) (hcw : 0 < c_w) (hW : 0 < W) (hC₁ : 0 < C₁) (hc₀ : 0 < c₀)
    (hq0 : 0 < q) (hq : q < movingEdgeExponent d)
    (hw_meas : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict (Ioo (-L) L)))
    (hw_bounds : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c_w * r_s ^ 2 / (1 + |Real.log r_s|) ≤ w s ∧ w s ≤ W)
    (hint : ∀ r : ℝ, 0 < r → r < min 1 L →
      IntegrableOn (fun s => (w s)⁻¹) (Ioo (-L + r) (L - r)) volume ∧
      (∫ s in Ioo (-L + r) (L - r), (w s)⁻¹) ≤ C₁ * (1 + |Real.log r|))
    (hP : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c₀ * w s ^ (3 * d) / (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ P s) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal ((P s) ^ (-q)) < ⊤ :=
  sectionGain_reciprocal_integrable hd hL hcw hW hC₁ hc₀ hq0
    (hq.trans (movingEdge_lt_mainTraceExponent d)) hw_meas hw_bounds hint hP

/-- **Theorem `firstmomentricci` (explicit `k² ≤ 3` curvature-range inequality, L19771–19774):**
For every `d ≥ 3` (`n = d + 1 ≥ 4`) and `λ = 3 (d + 2)`:
`3 d (1 + λ) - (d + 1) λ < (λ - 1) (λ - d)` (verifying `θ_R ≤ 1 - δ` for `k² ≤ 3`). -/
theorem firstMomentRicci_curvature_range_ineq (d : ℕ) (hd : 3 ≤ d) :
    let lam : ℝ := 3 * ((d : ℝ) + 2)
    3 * (d : ℝ) * (1 + lam) - ((d : ℝ) + 1) * lam < (lam - 1) * (lam - (d : ℝ)) := by
  intro lam
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Difference RHS - LHS = (3d + 5)(2d + 6) - (3d(3d + 7) - (d + 1)(3d + 6)) = 24d + 36 - ...
  have hdiff : (lam - 1) * (lam - (d : ℝ)) - (3 * (d : ℝ) * (1 + lam) - ((d : ℝ) + 1) * lam) =
      16 * (d : ℝ) + 36 := by
    simp only [lam]; ring
  linarith

end AnalyticConjugacy.SpectralTrace
