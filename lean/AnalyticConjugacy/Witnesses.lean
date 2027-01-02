-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.AnalyticFocal
public import AnalyticConjugacy.BaseAverages
public import AnalyticConjugacy.CollapseOrder
public import AnalyticConjugacy.LaplaceCorrelations
public import AnalyticConjugacy.PairingBootstrap
public import AnalyticConjugacy.SpectralTrace

/-!
# Compiled non-vacuous witnesses for AnalyticConjugacy

Every major hypothesis bundle and theorem across the library is instantiated on
explicit, concrete, non-degenerate mathematical objects (non-identity matrices,
strictly monotone non-constant focal tuples, nontrivial contractions, nontrivial
pairing and trace functions) to verify that no hypothesis set is vacuous or
self-contradictory.
-/

@[expose] public section
noncomputable section

open scoped Matrix BigOperators Topology
open Matrix MeasureTheory Set Filter

namespace AnalyticConjugacy.Witnesses

/-- Concrete non-identity `3 × 3` matrix `R = diag(2, 1, 1/2)`. -/
def sampleR : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, 1, (1 / 2 : ℝ)]

lemma sampleR_ne_one : sampleR ≠ 1 := by
  intro h
  have h00 : sampleR 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by rw [h]
  simp [sampleR] at h00

/-- Non-vacuous witness for `Pairing.graphInvolution_sq` and `graphProjection_isOrthogonalProjection`. -/
theorem witness_graphInvolution :
    graphInvolution sampleR * graphInvolution sampleR = 1 ∧
    (graphProjection sampleR)ᵀ = graphProjection sampleR ∧
    graphProjection sampleR * graphProjection sampleR = graphProjection sampleR :=
  ⟨Pairing.graphInvolution_sq sampleR,
   (Pairing.graphProjection_isOrthogonalProjection sampleR).1,
   (Pairing.graphProjection_isOrthogonalProjection sampleR).2⟩

/-- Concrete non-constant ordered focal tuple `τ = (-1, 0, 2)` in dimension `d = 3`. -/
def sampleFocal : Fin 3 → ℝ := ![-1, 0, 2]

lemma sampleFocal_mono : Monotone sampleFocal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (simp [sampleFocal] at hij ⊢; try norm_num)

/-- Non-vacuous witness for `AnalyticFocal.focalSpread_sq_equiv_traceFreeSq`:
`focalSpread = 3 > 0`, `traceFreeSq = 14/3 > 0`, and `(1/2) * 9 ≤ 14/3 ≤ 3 * 9`. -/
theorem witness_focalSpread :
    0 < focalSpread (by omega : 0 < 3) sampleFocal ∧
    0 < traceFreeSq sampleFocal ∧
    (1 / 2 : ℝ) * (focalSpread (by omega : 0 < 3) sampleFocal) ^ 2 ≤ traceFreeSq sampleFocal ∧
    traceFreeSq sampleFocal ≤ 3 * (focalSpread (by omega : 0 < 3) sampleFocal) ^ 2 := by
  have hsp : focalSpread (by omega : 0 < 3) sampleFocal = 3 := by
    simp [focalSpread, sampleFocal]; norm_num
  have ⟨h1, h2⟩ := AnalyticFocal.focalSpread_sq_equiv_traceFreeSq (by omega : 0 < 3) sampleFocal_mono
  refine ⟨by linarith, by linarith [show (0 : ℝ) < (1 / 2 : ℝ) * 3 ^ 2 by norm_num, hsp ▸ h1], h1, by simpa using h2⟩

/-- Non-vacuous witness for `AnalyticFocal.exists_clusterPt_of_volume_pos` on `[0, 1]`. -/
theorem witness_clusterPt :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, ∀ r > 0, ∃ x ∈ Icc (0 : ℝ) 1, x ≠ x₀ ∧ |x - x₀| < r :=
  AnalyticFocal.exists_clusterPt_of_volume_pos (by rw [Real.volume_Icc]; norm_num)

/-- Non-vacuous witness for `Pairing.polynomial_pairing_bootstrap` parameter hypotheses:
`h₀ = 1/2, ρ = 1/4, γ = 1/2, C₀ = 1/2` satisfies `C₀ * ρ^γ = 1/4 ≤ 1/2`. -/
theorem witness_bootstrap_params :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (D W : ℝ) (P : ℕ → ℝ),
      0 < D → D ≤ 1 →
      (∀ i, (1 / 2 : ℝ) * D ≤ P i) →
      (∀ i, P i ≤ 1 * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ i) ^ ((1 / 2 : ℝ) - 1) * D) →
      (∀ j, 1 ≤ j →
        (∑ i ∈ Finset.range j, P i) ≤ 1 * (D + P j + W / ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j))) →
      (∀ N M, N < M →
        P N ≤ ((1 / 2 : ℝ) * (1 / 4 : ℝ)) ^ (M - N) * P M +
          1 * (1 + W / ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ M))) →
      c * D ^ (1 + P₀) < W := by
  apply Pairing.polynomial_pairing_bootstrap (h₀ := 1/2) (ρ := 1/4) (γ := 1/2)
    (c₀ := 1/2) (C₀ := 1/2) (C₁ := 1) (C₂ := 1) (C_up := 1) (D_max := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hsqrt : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num

/-- Non-vacuous witness for `Pairing.two_shift_sublevel_measure` with `J(s) = s²` on `[-1, 1]`:
`s² + t² ≥ (1/2)(s - t)²` holds for all `s, t`. -/
theorem witness_two_shift_sublevel :
    volume { s ∈ Icc (-1 : ℝ) 1 | s ^ 2 ≤ (1 / 4 : ℝ) * 1 } ≤
      ENNReal.ofReal ((2 * 1 / 1 + 1) * (2 * Real.sqrt ((1 / 4 : ℝ) / 1 ^ 3))) := by
  apply Pairing.two_shift_sublevel_measure (J := fun s => s ^ 2) (T := 1) (a := 1) (D := 1) (ε := 1 / 4)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro s _ t _ _
    nlinarith [sq_nonneg (s + t)]

/-- Non-vacuous witness for `SpectralTrace.sectionGain_reciprocal_integrable` (`d = 3`, `L = 1`, `q = 1/10 < 4/34`,
`w(s) = 1`, `P(s) = 1`): all hypotheses hold simultaneously! -/
theorem witness_sectionGain_integrable :
    ∫⁻ s in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 : ℝ) ^ (-(1 / 10 : ℝ))) < ⊤ := by
  apply SpectralTrace.sectionGain_reciprocal_integrable (d := 3) (L := 1) (c_w := 1 / 2)
    (W := 2) (C₁ := 4) (c₀ := 1 / 4) (q := 1 / 10) (w := fun _ => 1) (P := fun _ => 1)
  · omega
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp [mainTraceExponent]; norm_num
  · exact aemeasurable_const
  · intro s hs
    constructor
    · have hr0 : 0 < min 1 (1 - |s|) := lt_min zero_lt_one (by linarith [abs_lt.mpr hs])
      have hr1 : min 1 (1 - |s|) ≤ 1 := min_le_left _ _
      have hsq : (min 1 (1 - |s|)) ^ 2 ≤ 1 := by nlinarith
      have hden : 1 ≤ 1 + |Real.log (min 1 (1 - |s|))| := by linarith [abs_nonneg (Real.log (min 1 (1 - |s|)))]
      rw [div_le_iff₀ (by linarith)]
      linarith
    · norm_num
  · intro r hr0 hr1
    have hr_lt1 : r < 1 := lt_of_lt_of_le hr1 (min_le_left _ _)
    constructor
    · simp only [inv_one]; exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · simp only [inv_one, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith)]
      have : 0 ≤ |Real.log r| := abs_nonneg _
      linarith
  · intro s hs
    dsimp only
    have hr1 : min 1 (1 - |s|) ≤ 1 := min_le_left _ _
    have hr0 : 0 ≤ min 1 (1 - |s|) := (lt_min zero_lt_one (by linarith [abs_lt.mpr hs])).le
    have hpow : (min 1 (1 - |s|) + 1) ^ (((3 - 1 : ℕ) : ℝ) / 2) = min 1 (1 - |s|) + 1 := by
      norm_num
    rw [one_pow, mul_one, hpow, div_le_iff₀ (by linarith)]
    linarith

/-- Non-vacuous witness for `BaseAverages.index_one_variational_identity` on `H = ℝ` with
contraction `T s x = (1 / 2) * x` at `s = 1`: `b₁(1) = 3 / 4`. -/
theorem witness_variational_index_one :
    variationalValue (fun (_ : ℝ) => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 1 = 3 / 4 := by
  have h := BaseAverages.index_one_variational_identity
    (fun (_ : ℝ) => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (s := 1) one_ne_zero
  have hnorm : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ContinuousLinearMap.norm_id, mul_one]
  rw [h, hnorm]
  norm_num

/-- Non-vacuous witness for `CollapseOrder.flat_point_log_limit` with `t(s) = √(max 0 (1 - s²/2))`. -/
theorem witness_flat_log_limit :
    Tendsto (fun s : ℝ => Real.log (1 - (Real.sqrt (max 0 (1 - s ^ 2 / 2))) ^ 2) / Real.log |s|)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 2) := by
  apply CollapseOrder.flat_point_log_limit (c₀ := 1 / 2) (δ₀ := 1)
  · norm_num
  · norm_num
  · intro s _ hs
    have hnn : 0 ≤ 1 - s ^ 2 / 2 := by
      have : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      linarith
    rw [max_eq_right hnn, Real.sq_sqrt hnn, sq_abs]
    linarith
  · intro j hj
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun s hs_ne hs => ?_⟩
    have hnn : 0 ≤ 1 - s ^ 2 / 2 := by
      have : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      linarith
    rw [max_eq_right hnn, Real.sq_sqrt hnn]
    have habs_pos : 0 < |s| := abs_pos.mpr hs_ne
    have hpow : |s| ^ (2 : ℝ) ≤ |s| ^ ((2 : ℝ) - 2 / (j : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge habs_pos hs.le
      have : (0 : ℝ) < 2 / (j : ℝ) := by positivity
      linarith
    rw [Real.rpow_two, sq_abs] at hpow
    nlinarith [sq_nonneg s]

/-- Non-vacuous witness for `Laplace.basesquare_isometry_upper` on a nontrivial 2-mode sum. -/
theorem witness_basesquare_upper :
    ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)), ((1 : ℝ)) ^ 2 ≤ (2 * Real.sqrt 3) * 2 := by
  apply Laplace.basesquare_isometry_upper (ι₁ := ℕ) (ι₂ := ℕ) (S := {(0, 0), (1, 1)})
    (lam := fun n => (n : ℝ)) (mu := fun n => (n : ℝ)) (a := fun _ => 1)
    (C := 2) (R := 2) (M_sq := 4)
  · norm_num
  · norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp <;> norm_num
  · simp; norm_num
  · simp only [Finset.sum_pair (by decide : (0, 0) ≠ (1, 1)), one_pow, mul_one,
      Nat.cast_zero, Nat.cast_one, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    have h2 : (1 : ℝ) + (2 + 1) = 4 := by norm_num
    rw [h1, h2]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [hsq4]
    linarith

end AnalyticConjugacy.Witnesses
