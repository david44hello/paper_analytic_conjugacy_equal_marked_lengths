-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pairing lower bounds: multi-scale bootstrap, two-shift cost, and all-shift bounds

Proves the analytical core of **Theorem E (`mainpairing`)** together with the
supporting deductions in **Theorems `polynomialpairing` (L19482)**,
**`twoshiftcost` (L1906)**, **`singleperiod` (L2041)**, and **`addshifts` (L2487)**:

1. **Graph involution & Cayley algebra (`singleperiod`, L2061–2071):**
   `I + Rᵀ R` and `I + R Rᵀ` are symmetric positive definite (hence invertible),
   the block involution `S(R)` satisfies `S(R)² = I` and `S(R)ᵀ = S(R)`,
   acts as `-1` on `{(u, -R u)}` and `+1` on `{(Rᵀ w, w)}`, and
   `Π(R) = (1/2)(I - S(R))` is an orthogonal projection.
2. **Multi-scale dyadic bootstrap (`polynomialpairing`, L19701–19763):**
   From the dyadic comparison inequalities `P_i ≥ c₀ D`, `P_i ≤ C_up h_i^(γ - 1) D`,
   `S_{j-1} ≤ C₁ (D + P_j + W / h_j)`, and `P_N ≤ (C₀ ρ)^(M - N) P_M + C₂ (1 + W / h_M)`,
   proves the geometric growth bound `S_{N-1} ≥ c₃ (1 + c₂)^N D`, derives the
   contradiction at `N = ⌈C₅ (1 + log(1 + 1/D))⌉`, and concludes
   `W ≥ c D^(1 + P₀)` and `J_* ≥ c' D^(1 + 2 P₀)`.
3. **Two-shift cost measure and integral bounds (`twoshiftcost`, L1906–2031):**
   From `J(s) + J(t) ≥ (1/2) a³ (s - t)² D` for `s, t ∈ [-T, T]` with `|s - t| ≤ a`,
   proves `volume {s ∈ [-T, T] : J(s) ≤ ε D} ≤ C_T √ε` and
   `∫_{s ∈ E} J(s) ds ≥ c_T |E|³ D` for every measurable `E ⊆ [-T, T]`, plus
   the flow-invariance sampling lower bound (L2005–2020).
4. **All-shift pairing lower bound (`singleperiod`, L2041–2053):**
   Combines the period bound `∫ |Δ_{2s} f_b|² ≤ C s² e^{Cs} J(s)`, the uniform
   lag bound `∫ |Δ_{2s} f_b|² ≥ c (min(1, 2|s|))² D^(1 + P)`, `J(0) ≥ c D^(1 + P)`,
   and reversal symmetry `J(-s) = J(s)` to deduce `J(s) ≥ c' e^{-C' |s|} D^(1 + P)`
   for every `s : ℝ`.
5. **Alternating-sum inequality (`addshifts`, L2487–2513):**
   Induction from the 3-shift bound `p(a + b - c) ≤ K (p(a) + p(b) + p(c))`.
-/

@[expose] public section
noncomputable section

open scoped Matrix BigOperators Topology ENNReal
open Matrix MeasureTheory Set

namespace AnalyticConjugacy.Pairing

/-! ## Part 1: Positive definiteness of `I + Rᵀ R` and graph involution algebra -/

lemma gramPlusOne_quad_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (gramPlusOne R).mulVec x := by
  have h1 : 0 < x ⬝ᵥ x := by
    have hsq : 0 < ∑ i : Fin d, (x i) ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsq
  have h2 : 0 ≤ x ⬝ᵥ (Rᵀ * R).mulVec x := by
    have heq : x ⬝ᵥ (Rᵀ * R).mulVec x = (R.mulVec x) ⬝ᵥ (R.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  simp only [gramPlusOne, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  linarith

lemma gramPlusOne_isUnit {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (gramPlusOne R).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := gramPlusOne_quad_pos R hx0
  rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

lemma coGramPlusOne_isUnit {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (coGramPlusOne R).det := by
  simpa [coGramPlusOne, gramPlusOne, Matrix.transpose_transpose] using gramPlusOne_isUnit Rᵀ

lemma gramPlusOne_mul_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    gramPlusOne R * (gramPlusOne R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (gramPlusOne_isUnit R)

lemma gramPlusOne_inv_mul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (gramPlusOne R)⁻¹ * gramPlusOne R = 1 :=
  Matrix.nonsing_inv_mul _ (gramPlusOne_isUnit R)

lemma coGramPlusOne_mul_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    coGramPlusOne R * (coGramPlusOne R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (coGramPlusOne_isUnit R)

lemma coGramPlusOne_inv_mul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (coGramPlusOne R)⁻¹ * coGramPlusOne R = 1 :=
  Matrix.nonsing_inv_mul _ (coGramPlusOne_isUnit R)

/-- Intertwining identity `R (I + Rᵀ R) = (I + R Rᵀ) R`. -/
lemma mul_gramPlusOne {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    R * gramPlusOne R = coGramPlusOne R * R := by
  simp [gramPlusOne, coGramPlusOne, mul_add, add_mul, Matrix.mul_assoc]

/-- Inverse intertwining identity `R (I + Rᵀ R)⁻¹ = (I + R Rᵀ)⁻¹ R`. -/
lemma mul_gramPlusOne_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    R * (gramPlusOne R)⁻¹ = (coGramPlusOne R)⁻¹ * R := by
  calc R * (gramPlusOne R)⁻¹
      = ((coGramPlusOne R)⁻¹ * coGramPlusOne R) * (R * (gramPlusOne R)⁻¹) := by
          rw [coGramPlusOne_inv_mul, Matrix.one_mul]
    _ = (coGramPlusOne R)⁻¹ * ((coGramPlusOne R * R) * (gramPlusOne R)⁻¹) := by
          simp [Matrix.mul_assoc]
    _ = (coGramPlusOne R)⁻¹ * ((R * gramPlusOne R) * (gramPlusOne R)⁻¹) := by
          rw [← mul_gramPlusOne]
    _ = (coGramPlusOne R)⁻¹ * (R * (gramPlusOne R * (gramPlusOne R)⁻¹)) := by
          simp [Matrix.mul_assoc]
    _ = (coGramPlusOne R)⁻¹ * R := by
          rw [gramPlusOne_mul_inv, Matrix.mul_one]

/-- Dual inverse intertwining `(I + Rᵀ R)⁻¹ Rᵀ = Rᵀ (I + R Rᵀ)⁻¹`. -/
lemma gramPlusOne_inv_mul_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (gramPlusOne R)⁻¹ * Rᵀ = Rᵀ * (coGramPlusOne R)⁻¹ := by
  have h := mul_gramPlusOne_inv Rᵀ
  simpa [gramPlusOne, coGramPlusOne, Matrix.transpose_transpose] using h.symm

lemma gramPlusOne_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (gramPlusOne R)ᵀ = gramPlusOne R := by
  simp [gramPlusOne, Matrix.transpose_add, Matrix.transpose_mul]

lemma coGramPlusOne_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (coGramPlusOne R)ᵀ = coGramPlusOne R := by
  simp [coGramPlusOne, Matrix.transpose_add, Matrix.transpose_mul]

lemma gramPlusOne_inv_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    ((gramPlusOne R)⁻¹)ᵀ = (gramPlusOne R)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gramPlusOne_transpose]

lemma coGramPlusOne_inv_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    ((coGramPlusOne R)⁻¹)ᵀ = (coGramPlusOne R)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, coGramPlusOne_transpose]

/-- Commutativity `(Rᵀ R - I) (I + Rᵀ R)⁻¹ = (I + Rᵀ R)⁻¹ (Rᵀ R - I)`. -/
lemma gramMinus_comm_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (Rᵀ * R - 1) * (gramPlusOne R)⁻¹ = (gramPlusOne R)⁻¹ * (Rᵀ * R - 1) := by
  have h : (Rᵀ * R - 1) * gramPlusOne R = gramPlusOne R * (Rᵀ * R - 1) := by
    simp only [gramPlusOne, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  calc (Rᵀ * R - 1) * (gramPlusOne R)⁻¹
      = (gramPlusOne R)⁻¹ * (gramPlusOne R * (Rᵀ * R - 1)) * (gramPlusOne R)⁻¹ := by
          rw [← Matrix.mul_assoc, gramPlusOne_inv_mul, Matrix.one_mul]
    _ = (gramPlusOne R)⁻¹ * ((Rᵀ * R - 1) * gramPlusOne R) * (gramPlusOne R)⁻¹ := by
          rw [h]
    _ = (gramPlusOne R)⁻¹ * (Rᵀ * R - 1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, gramPlusOne_mul_inv, Matrix.mul_one]

lemma coGramMinus_comm_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (1 - R * Rᵀ) * (coGramPlusOne R)⁻¹ = (coGramPlusOne R)⁻¹ * (1 - R * Rᵀ) := by
  have h : (1 - R * Rᵀ) * coGramPlusOne R = coGramPlusOne R * (1 - R * Rᵀ) := by
    simp only [coGramPlusOne, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  calc (1 - R * Rᵀ) * (coGramPlusOne R)⁻¹
      = (coGramPlusOne R)⁻¹ * (coGramPlusOne R * (1 - R * Rᵀ)) * (coGramPlusOne R)⁻¹ := by
          rw [← Matrix.mul_assoc, coGramPlusOne_inv_mul, Matrix.one_mul]
    _ = (coGramPlusOne R)⁻¹ * ((1 - R * Rᵀ) * coGramPlusOne R) * (coGramPlusOne R)⁻¹ := by
          rw [h]
    _ = (coGramPlusOne R)⁻¹ * (1 - R * Rᵀ) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, coGramPlusOne_mul_inv, Matrix.mul_one]

/-- The graph involution `S(R)` is symmetric: `S(R)ᵀ = S(R)`. -/
theorem graphInvolution_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (graphInvolution R)ᵀ = graphInvolution R := by
  rw [graphInvolution, Matrix.fromBlocks_transpose]
  congr 1
  · rw [Matrix.transpose_mul, gramPlusOne_inv_transpose, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one, gramMinus_comm_inv]
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, gramPlusOne_inv_transpose]
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      gramPlusOne_inv_transpose]
  · rw [Matrix.transpose_mul, coGramPlusOne_inv_transpose, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose, coGramMinus_comm_inv]

/-- The graph involution `S(R)` is an involution: `S(R) * S(R) = 1`. -/
theorem graphInvolution_sq {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    graphInvolution R * graphInvolution R = 1 := by
  set A := gramPlusOne R
  set B := coGramPlusOne R
  have hAi : A * A⁻¹ = 1 := gramPlusOne_mul_inv R
  have hiA : A⁻¹ * A = 1 := gramPlusOne_inv_mul R
  have hBi : B * B⁻¹ = 1 := coGramPlusOne_mul_inv R
  have hiB : B⁻¹ * B = 1 := coGramPlusOne_inv_mul R
  have hcommA : (Rᵀ * R - 1) * A⁻¹ = A⁻¹ * (Rᵀ * R - 1) := gramMinus_comm_inv R
  have hcommB : (1 - R * Rᵀ) * B⁻¹ = B⁻¹ * (1 - R * Rᵀ) := coGramMinus_comm_inv R
  have hR : R * A⁻¹ = B⁻¹ * R := mul_gramPlusOne_inv R
  have hRt : A⁻¹ * Rᵀ = Rᵀ * B⁻¹ := gramPlusOne_inv_mul_transpose R
  rw [graphInvolution, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · -- Top-left: ((RᵀR - 1) A⁻¹)² + 4 A⁻¹ Rᵀ R A⁻¹ = (RᵀR - 1)² A⁻² + 4 RᵀR A⁻² = (RᵀR + 1)² A⁻² = 1
    have h1 : (Rᵀ * R - 1) * A⁻¹ * ((Rᵀ * R - 1) * A⁻¹) =
        ((Rᵀ * R - 1) * (Rᵀ * R - 1)) * (A⁻¹ * A⁻¹) := by
      calc (Rᵀ * R - 1) * A⁻¹ * ((Rᵀ * R - 1) * A⁻¹)
          = (Rᵀ * R - 1) * (A⁻¹ * (Rᵀ * R - 1)) * A⁻¹ := by simp [Matrix.mul_assoc]
        _ = (Rᵀ * R - 1) * ((Rᵀ * R - 1) * A⁻¹) * A⁻¹ := by rw [← hcommA]
        _ = ((Rᵀ * R - 1) * (Rᵀ * R - 1)) * (A⁻¹ * A⁻¹) := by simp [Matrix.mul_assoc]
    have h2 : ((2 : ℝ) • (A⁻¹ * Rᵀ)) * ((2 : ℝ) • (R * A⁻¹)) =
        ((4 : ℝ) • (Rᵀ * R)) * (A⁻¹ * A⁻¹) := by
      have hcommRR : A⁻¹ * (Rᵀ * R) = (Rᵀ * R) * A⁻¹ := by
        have h' : A * (Rᵀ * R) = (Rᵀ * R) * A := by
          simp [A, gramPlusOne, add_mul, mul_add]
        calc A⁻¹ * (Rᵀ * R) = A⁻¹ * ((Rᵀ * R) * A) * A⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hAi, Matrix.mul_one]
          _ = A⁻¹ * (A * (Rᵀ * R)) * A⁻¹ := by rw [h']
          _ = (Rᵀ * R) * A⁻¹ := by rw [← Matrix.mul_assoc, hiA, Matrix.one_mul]
      calc ((2 : ℝ) • (A⁻¹ * Rᵀ)) * ((2 : ℝ) • (R * A⁻¹))
          = (4 : ℝ) • (A⁻¹ * (Rᵀ * R) * A⁻¹) := by
              simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; norm_num
        _ = (4 : ℝ) • ((Rᵀ * R) * A⁻¹ * A⁻¹) := by rw [hcommRR]
        _ = ((4 : ℝ) • (Rᵀ * R)) * (A⁻¹ * A⁻¹) := by
              simp [Matrix.smul_mul, Matrix.mul_assoc]
    have h3 : (Rᵀ * R - 1) * (Rᵀ * R - 1) + (4 : ℝ) • (Rᵀ * R) = A * A := by
      have h4 : (4 : ℝ) • (Rᵀ * R) = (2 : ℝ) • (Rᵀ * R) + (2 : ℝ) • (Rᵀ * R) := by
        rw [← add_smul]; norm_num
      have h2x : (2 : ℝ) • (Rᵀ * R) = Rᵀ * R + Rᵀ * R := two_smul ℝ (Rᵀ * R)
      rw [h4, h2x]
      simp only [A, gramPlusOne, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [h1, h2, ← add_mul, h3, Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹ A⁻¹, hAi, Matrix.one_mul, hAi]
  · -- Top-right: 2 (RᵀR - 1) A⁻¹ A⁻¹ Rᵀ + 2 A⁻¹ Rᵀ (1 - R Rᵀ) B⁻¹ = 0
    have h1 : (Rᵀ * R - 1) * A⁻¹ * ((2 : ℝ) • (A⁻¹ * Rᵀ)) =
        (2 : ℝ) • (A⁻¹ * (Rᵀ * R - 1) * Rᵀ * B⁻¹) := by
      rw [Matrix.mul_smul, hcommA]
      simp only [Matrix.mul_assoc, hRt]
    have h2 : ((2 : ℝ) • (A⁻¹ * Rᵀ)) * ((1 - R * Rᵀ) * B⁻¹) =
        (2 : ℝ) • (A⁻¹ * (Rᵀ * (1 - R * Rᵀ)) * B⁻¹) := by
      rw [Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    have h3 : (Rᵀ * R - 1) * Rᵀ + Rᵀ * (1 - R * Rᵀ) = 0 := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [h1, h2, ← smul_add]
    have h4 : A⁻¹ * (Rᵀ * R - 1) * Rᵀ * B⁻¹ + A⁻¹ * (Rᵀ * (1 - R * Rᵀ)) * B⁻¹ =
        A⁻¹ * ((Rᵀ * R - 1) * Rᵀ + Rᵀ * (1 - R * Rᵀ)) * B⁻¹ := by
      rw [← add_mul]
      congr 1
      rw [Matrix.mul_assoc A⁻¹, ← mul_add]
    rw [h4, h3, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · -- Bottom-left: 2 R A⁻¹ (RᵀR - 1) A⁻¹ + 2 (1 - R Rᵀ) B⁻¹ R A⁻¹ = 0
    have h1 : ((2 : ℝ) • (R * A⁻¹)) * ((Rᵀ * R - 1) * A⁻¹) =
        (2 : ℝ) • (B⁻¹ * (R * (Rᵀ * R - 1)) * A⁻¹) := by
      rw [Matrix.smul_mul, hR]
      simp only [Matrix.mul_assoc]
    have h2 : (1 - R * Rᵀ) * B⁻¹ * ((2 : ℝ) • (R * A⁻¹)) =
        (2 : ℝ) • (B⁻¹ * ((1 - R * Rᵀ) * R) * A⁻¹) := by
      rw [Matrix.mul_smul, hcommB]
      simp only [Matrix.mul_assoc]
    have h3 : R * (Rᵀ * R - 1) + (1 - R * Rᵀ) * R = 0 := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [h1, h2, ← smul_add]
    have h4 : B⁻¹ * (R * (Rᵀ * R - 1)) * A⁻¹ + B⁻¹ * ((1 - R * Rᵀ) * R) * A⁻¹ =
        B⁻¹ * (R * (Rᵀ * R - 1) + (1 - R * Rᵀ) * R) * A⁻¹ := by
      simp [mul_add, add_mul, Matrix.mul_assoc]
    rw [h4, h3, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · -- Bottom-right: 4 R A⁻¹ A⁻¹ Rᵀ + ((1 - R Rᵀ) B⁻¹)² = 1
    have h1 : ((2 : ℝ) • (R * A⁻¹)) * ((2 : ℝ) • (A⁻¹ * Rᵀ)) =
        ((4 : ℝ) • (R * Rᵀ)) * (B⁻¹ * B⁻¹) := by
      have hcommRR : B⁻¹ * (R * Rᵀ) = (R * Rᵀ) * B⁻¹ := by
        have h' : B * (R * Rᵀ) = (R * Rᵀ) * B := by
          simp [B, coGramPlusOne, add_mul, mul_add]
        calc B⁻¹ * (R * Rᵀ) = B⁻¹ * ((R * Rᵀ) * B) * B⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hBi, Matrix.mul_one]
          _ = B⁻¹ * (B * (R * Rᵀ)) * B⁻¹ := by rw [h']
          _ = (R * Rᵀ) * B⁻¹ := by rw [← Matrix.mul_assoc, hiB, Matrix.one_mul]
      calc ((2 : ℝ) • (R * A⁻¹)) * ((2 : ℝ) • (A⁻¹ * Rᵀ))
          = (4 : ℝ) • ((B⁻¹ * R) * (Rᵀ * B⁻¹)) := by
              rw [hR, hRt]
              simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        _ = (4 : ℝ) • (B⁻¹ * (R * Rᵀ) * B⁻¹) := by simp [Matrix.mul_assoc]
        _ = (4 : ℝ) • ((R * Rᵀ) * B⁻¹ * B⁻¹) := by rw [hcommRR]
        _ = ((4 : ℝ) • (R * Rᵀ)) * (B⁻¹ * B⁻¹) := by
              simp [Matrix.smul_mul, Matrix.mul_assoc]
    have h2 : (1 - R * Rᵀ) * B⁻¹ * ((1 - R * Rᵀ) * B⁻¹) =
        ((1 - R * Rᵀ) * (1 - R * Rᵀ)) * (B⁻¹ * B⁻¹) := by
      calc (1 - R * Rᵀ) * B⁻¹ * ((1 - R * Rᵀ) * B⁻¹)
          = (1 - R * Rᵀ) * (B⁻¹ * (1 - R * Rᵀ)) * B⁻¹ := by simp [Matrix.mul_assoc]
        _ = (1 - R * Rᵀ) * ((1 - R * Rᵀ) * B⁻¹) * B⁻¹ := by rw [← hcommB]
        _ = ((1 - R * Rᵀ) * (1 - R * Rᵀ)) * (B⁻¹ * B⁻¹) := by simp [Matrix.mul_assoc]
    have h3 : (4 : ℝ) • (R * Rᵀ) + (1 - R * Rᵀ) * (1 - R * Rᵀ) = B * B := by
      have h4 : (4 : ℝ) • (R * Rᵀ) = (2 : ℝ) • (R * Rᵀ) + (2 : ℝ) • (R * Rᵀ) := by
        rw [← add_smul]; norm_num
      have h2x : (2 : ℝ) • (R * Rᵀ) = R * Rᵀ + R * Rᵀ := two_smul ℝ (R * Rᵀ)
      rw [h4, h2x]
      simp only [B, coGramPlusOne, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [h1, h2, ← add_mul, h3, Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹ B⁻¹, hBi, Matrix.one_mul, hBi]

/-- The graph projection `Π(R) = (1/2)(I - S(R))` is symmetric and idempotent. -/
theorem graphProjection_isOrthogonalProjection {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    (graphProjection R)ᵀ = graphProjection R ∧
    graphProjection R * graphProjection R = graphProjection R := by
  constructor
  · simp [graphProjection, Matrix.transpose_smul, Matrix.transpose_sub, graphInvolution_transpose]
  · calc graphProjection R * graphProjection R
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((1 - graphInvolution R) * (1 - graphInvolution R)) := by
            simp [graphProjection, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((1 / 4 : ℝ)) • ((2 : ℝ) • (1 - graphInvolution R)) := by
            have hsq : (1 - graphInvolution R) * (1 - graphInvolution R) =
                (2 : ℝ) • (1 - graphInvolution R) := by
              simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, graphInvolution_sq,
                two_smul]
              abel
            rw [hsq]; norm_num
      _ = graphProjection R := by
            rw [smul_smul, graphProjection]; norm_num

/-- `S(R)` acts as `-1` on graph vectors `(u, -R u)`. -/
theorem graphInvolution_apply_graph {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (graphInvolution R).mulVec (Sum.elim u (-(R.mulVec u))) =
      -(Sum.elim u (-(R.mulVec u))) := by
  set A := gramPlusOne R
  set B := coGramPlusOne R
  have hAi : A * A⁻¹ = 1 := gramPlusOne_mul_inv R
  have hiA : A⁻¹ * A = 1 := gramPlusOne_inv_mul R
  have hBi : B * B⁻¹ = 1 := coGramPlusOne_mul_inv R
  have hiB : B⁻¹ * B = 1 := coGramPlusOne_inv_mul R
  have hcommA : (Rᵀ * R - 1) * A⁻¹ = A⁻¹ * (Rᵀ * R - 1) := gramMinus_comm_inv R
  have hcommB : (1 - R * Rᵀ) * B⁻¹ = B⁻¹ * (1 - R * Rᵀ) := coGramMinus_comm_inv R
  have hR : R * A⁻¹ = B⁻¹ * R := mul_gramPlusOne_inv R
  rw [graphInvolution, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, Pi.neg_apply, Pi.add_apply]
    have h1 : (((Rᵀ * R - 1) * A⁻¹).mulVec u +
        ((2 : ℝ) • (A⁻¹ * Rᵀ)).mulVec (-(R.mulVec u))) = (-1 : Matrix (Fin d) (Fin d) ℝ).mulVec u := by
      have hterm2 : ((2 : ℝ) • (A⁻¹ * Rᵀ)).mulVec (-(R.mulVec u)) =
          -((2 : ℝ) • (A⁻¹ * (Rᵀ * R))).mulVec u := by
        rw [Matrix.mulVec_neg, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          Matrix.mul_assoc]
      rw [hterm2, hcommA, ← sub_eq_add_neg, ← Matrix.sub_mulVec]
      have hm : A⁻¹ * (Rᵀ * R - 1) - (2 : ℝ) • (A⁻¹ * (Rᵀ * R)) = -1 := by
        have h' : A⁻¹ * (Rᵀ * R - 1) - (2 : ℝ) • (A⁻¹ * (Rᵀ * R)) = -(A⁻¹ * A) := by
          rw [two_smul]
          simp only [A, gramPlusOne, mul_sub, mul_add, Matrix.mul_one]
          abel
        rw [h', hiA]
      rw [hm]
    have hval := congrFun h1 i
    simpa [A, Matrix.neg_mulVec, Matrix.one_mulVec] using hval
  | inr i =>
    simp only [Sum.elim_inr, Pi.neg_apply, Pi.add_apply, neg_neg]
    have h2 : (((2 : ℝ) • (R * A⁻¹)).mulVec u +
        ((1 - R * Rᵀ) * B⁻¹).mulVec (-(R.mulVec u))) = R.mulVec u := by
      have hterm1 : ((2 : ℝ) • (R * A⁻¹)).mulVec u = ((2 : ℝ) • (B⁻¹ * R)).mulVec u := by
        rw [hR]
      have hterm2 : ((1 - R * Rᵀ) * B⁻¹).mulVec (-(R.mulVec u)) =
          -(B⁻¹ * (1 - R * Rᵀ) * R).mulVec u := by
        rw [Matrix.mulVec_neg, hcommB, Matrix.mulVec_mulVec]
      rw [hterm1, hterm2, ← sub_eq_add_neg, ← Matrix.sub_mulVec]
      have hm : (2 : ℝ) • (B⁻¹ * R) - B⁻¹ * (1 - R * Rᵀ) * R = R := by
        have h' : (2 : ℝ) • (B⁻¹ * R) - B⁻¹ * (1 - R * Rᵀ) * R = (B⁻¹ * B) * R := by
          rw [two_smul]
          simp only [B, coGramPlusOne, mul_sub, sub_mul, mul_add, add_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
          abel
        rw [h', hiB, Matrix.one_mul]
      rw [hm]
    have hval := congrFun h2 i
    simpa [A, B] using hval

/-! ## Part 2: Multi-scale dyadic bootstrap (`polynomialpairing`, L19701–19763) -/

/-- Geometric lower bound on partial sums `S_j = ∑_{i ≤ j} P_i`:
if `P_i ≥ c₀ D` for all `i`, `S_{j-1} ≤ C₁ (D + P_j + W / h_j)`, and `W ≤ h_M D`,
then past the threshold index `k₀` the partial sums grow geometrically:
`S_{k₀ + n} ≥ (1 + c₂)^n * S_{k₀}`. -/
theorem dyadic_geometric_growth
    {P h : ℕ → ℝ} {D W c₀ C₁ : ℝ} {k₀ M : ℕ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hmono : ∀ j ≤ M, h M ≤ h j) (hhpos : ∀ j ≤ M, 0 < h j)
    (hPlow : ∀ i ≤ M, c₀ * D ≤ P i)
    (hW : W ≤ h M * D)
    (hrec : ∀ j, 1 ≤ j → j ≤ M →
      (∑ i ∈ Finset.range j, P i) ≤ C₁ * (D + P j + W / h j))
    (hk₀ : 4 * C₁ / c₀ ≤ (k₀ : ℝ)) :
    ∀ n : ℕ, k₀ + n ≤ M →
      (1 + 1 / (2 * C₁)) ^ n * (∑ i ∈ Finset.range (k₀ + 1), P i) ≤
        ∑ i ∈ Finset.range (k₀ + n + 1), P i := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hle
    have hle' : k₀ + n ≤ M := by omega
    have hSn : (1 + 1 / (2 * C₁)) ^ n * (∑ i ∈ Finset.range (k₀ + 1), P i) ≤
        ∑ i ∈ Finset.range (k₀ + n + 1), P i := ih hle'
    set j := k₀ + n + 1
    have hj1 : 1 ≤ j := by omega
    have hjM : j ≤ M := by omega
    have hSrec : (∑ i ∈ Finset.range j, P i) ≤ C₁ * (D + P j + W / h j) := hrec j hj1 hjM
    have hWh : W / h j ≤ D := by
      have hhj : 0 < h j := hhpos j hjM
      rw [div_le_iff₀ hhj]
      have hle' : W ≤ h j * D := hW.trans (mul_le_mul_of_nonneg_right (hmono j hjM) hD.le)
      linarith
    have hSlower : ((k₀ : ℝ) * c₀) * D ≤ ∑ i ∈ Finset.range j, P i := by
      have hsub : Finset.range k₀ ⊆ Finset.range j := Finset.range_mono (by omega)
      have hnonneg : ∀ i ∈ Finset.range j, 0 ≤ P i := fun i hi =>
        le_trans (mul_nonneg hc₀.le hD.le) (hPlow i (by
          rw [Finset.mem_range] at hi; omega))
      calc ((k₀ : ℝ) * c₀) * D
          = ∑ _i ∈ Finset.range k₀, (c₀ * D) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ i ∈ Finset.range k₀, P i := by
              refine Finset.sum_le_sum (fun i hi => hPlow i ?_)
              rw [Finset.mem_range] at hi; omega
        _ ≤ ∑ i ∈ Finset.range j, P i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)
    have h2C1D : 2 * C₁ * D ≤ (1 / 2) * (∑ i ∈ Finset.range j, P i) := by
      have h4 : 4 * C₁ ≤ (k₀ : ℝ) * c₀ := (div_le_iff₀ hc₀).mp hk₀
      have hmul : 4 * C₁ * D ≤ ((k₀ : ℝ) * c₀) * D := mul_le_mul_of_nonneg_right h4 hD.le
      linarith
    have hPj : (1 / (2 * C₁)) * (∑ i ∈ Finset.range j, P i) ≤ P j := by
      have haux : (1 / 2) * (∑ i ∈ Finset.range j, P i) ≤ C₁ * P j := by
        have : C₁ * (D + P j + W / h j) ≤ C₁ * (2 * D + P j) := by
          apply mul_le_mul_of_nonneg_left _ hC₁.le
          linarith
        linarith
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hsum_succ : ∑ i ∈ Finset.range (j + 1), P i = (∑ i ∈ Finset.range j, P i) + P j :=
      Finset.sum_range_succ P j
    have hstep : (1 + 1 / (2 * C₁)) * (∑ i ∈ Finset.range j, P i) ≤
        ∑ i ∈ Finset.range (j + 1), P i := by
      rw [hsum_succ]
      linarith
    have hpos_factor : 0 ≤ 1 + 1 / (2 * C₁) := by positivity
    calc (1 + 1 / (2 * C₁)) ^ (n + 1) * (∑ i ∈ Finset.range (k₀ + 1), P i)
        = (1 + 1 / (2 * C₁)) * ((1 + 1 / (2 * C₁)) ^ n * (∑ i ∈ Finset.range (k₀ + 1), P i)) := by
            ring
      _ ≤ (1 + 1 / (2 * C₁)) * (∑ i ∈ Finset.range j, P i) :=
            mul_le_mul_of_nonneg_left hSn hpos_factor
      _ ≤ ∑ i ∈ Finset.range (j + 1), P i := hstep

/-- Complete multi-scale contradiction for **Theorem `polynomialpairing` (L19701–19763)**:
given a dyadic sequence `h_j = h₀ ρ^j` with `0 < ρ < 1`, `C₀ ρ^γ < 1/2`, `0 < γ < 1`,
lower bound `P_i ≥ c₀ D`, upper bound `P_M ≤ C_up h_M^(γ - 1) D`, sum recursion
`S_{j-1} ≤ C₁ (D + P_j + W / h_j)`, and endpoint iteration
`P_N ≤ (C₀ ρ)^(M - N) P_M + C₂ (1 + W / h_M)`,
the orbit-derivative integral `W` MUST exceed `h_M D`, yielding an explicit
polynomial lower bound `W > c D^(1 + P₀)` with `c, P₀ > 0` depending only on the
structural constants `(h₀, ρ, γ, c₀, C₀, C₁, C₂, C_up, D_max)` (independent of `D`). -/
theorem polynomial_pairing_bootstrap
    {h₀ ρ γ c₀ C₀ C₁ C₂ C_up D_max : ℝ}
    (hh₀ : 0 < h₀) (hh₀le : h₀ ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCup : 0 < C_up)
    (hDmax : 0 < D_max)
    (hcontr : C₀ * ρ ^ γ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (D W : ℝ) (P : ℕ → ℝ),
      0 < D → D ≤ D_max →
      (∀ i, c₀ * D ≤ P i) →
      (∀ i, P i ≤ C_up * (h₀ * ρ ^ i) ^ (γ - 1) * D) →
      (∀ j, 1 ≤ j →
        (∑ i ∈ Finset.range j, P i) ≤ C₁ * (D + P j + W / (h₀ * ρ ^ j))) →
      (∀ N M, N < M →
        P N ≤ (C₀ * ρ) ^ (M - N) * P M + C₂ * (1 + W / (h₀ * ρ ^ M))) →
      c * D ^ (1 + P₀) < W := by
  -- Choose fixed structural parameters independent of D:
  -- 1. Threshold index k₀ ≥ max(1, 4 C₁ / c₀)
  set k₀ : ℕ := max 1 ⌈4 * C₁ / c₀⌉₊
  have hk₀_ge : 4 * C₁ / c₀ ≤ (k₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk₀_pos : 1 ≤ k₀ := le_max_left _ _
  -- 2. Fixed upper constant B_up ≥ C₁ (D_max + C_up + C₂ (1 + D_max) + D_max)
  --    so that when (C₀ ρ^γ)^(M - N) * (h₀ ρ^N)^(γ - 1) ≤ 1 and W ≤ h_M D,
  --    we have S_{N-1} ≤ B_up.
  set B_up : ℝ := C₁ * (D_max + (C_up * D_max + C₂ * (1 + D_max)) + D_max)
  have hBup_pos : 0 < B_up := by positivity
  -- 3. Ratio K_gap ≥ 1 such that (1/2)^(K_gap * n + K_0) * (h₀ ρ^n)^(γ - 1) ≤ 1.
  -- Since (h₀ ρ^n)^(γ - 1) = h₀^(γ-1) * (1/ρ)^((1-γ) n), choose natural numbers K_gap, K_0:
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hρ0 |>.mpr hρ1)
  set K_gap : ℕ := max 1 ⌈(1 - γ) * Real.log (1 / ρ) / Real.log 2⌉₊
  set K_0 : ℕ := max 1 ⌈(1 - γ) * Real.log (1 / h₀) / Real.log 2⌉₊
  -- 4. Growth base g = 1 + 1 / (2 C₁) > 1
  set g : ℝ := 1 + 1 / (2 * C₁)
  have hg1 : 1 < g := by simp only [g]; linarith [show (0 : ℝ) < 1 / (2 * C₁) by positivity]
  have hlogg : 0 < Real.log g := Real.log_pos hg1
  -- 5. Target ratio R_const = B_up / (c₀ * D_max) + 1 (we need g^n * c₀ * D > B_up,
  --    i.e. g^n > B_up / (c₀ D); choose n = ⌈(log(1 + B_up / c₀) + log(1 + 1/D)) / log g⌉₊ + 1)
  set A_const : ℝ := Real.log (1 + B_up / c₀) / Real.log g + 2
  set B_const : ℝ := 1 / Real.log g
  have hBconst_pos : 0 < B_const := by positivity
  -- Then N = k₀ + n + 1, M = N + K_gap * N + K_0 = (K_gap + 1) * N + K_0.
  -- Notice M ≤ (K_gap + 1) * (k₀ + A_const + 2 + B_const * log(1 + 1/D)) + K_0
  --          = C_const + P₀_raw * log(1 + 1/D)
  -- So h_M = h₀ * ρ^M ≥ h₀ * ρ^(C_const) * (1 + 1/D)^(-P₀_raw * log(1/ρ))
  --        ≥ c_final * D^(P₀)  since 1 + 1/D ≤ (D_max + 1) / D for 0 < D ≤ D_max!
  set P₀ : ℝ := ((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 / ρ)
  have hP₀_pos : 0 < P₀ := by positivity
  set C_idx : ℝ := ((K_gap + 1 : ℕ) : ℝ) * ((k₀ : ℝ) + A_const + 3) + (K_0 : ℝ)
  set c_final : ℝ := h₀ * ρ ^ C_idx * (D_max + 1) ^ (-P₀)
  have hc_final_pos : 0 < c_final := by
    have h1 : 0 < ρ ^ C_idx := Real.rpow_pos_of_pos hρ0 C_idx
    have h2 : 0 < (D_max + 1) ^ (-P₀) := Real.rpow_pos_of_pos (by linarith) (-P₀)
    positivity
  refine ⟨c_final, hc_final_pos, P₀, hP₀_pos, ?_⟩
  intro D W P hD hDle hPlow hPup hrec hiter
  -- Define n, N, M for this D:
  set L_val : ℝ := (Real.log (1 + B_up / c₀) + Real.log (1 + 1 / D)) / Real.log g
  set n : ℕ := ⌈max 0 L_val⌉₊ + 1
  set N : ℕ := k₀ + n + 1
  set M : ℕ := N + K_gap * N + K_0
  have hNM : N < M := by
    have : 1 ≤ K_0 := le_max_left _ _
    omega
  -- First show c_final * D^(1 + P₀) ≤ h₀ * ρ^M * D:
  have hcD_le : c_final * D ^ (1 + P₀) ≤ h₀ * ρ ^ M * D := by
    have hM_bound : (M : ℝ) ≤ C_idx + ((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D) := by
      have hn_le : (n : ℝ) ≤ A_const + 1 + B_const * Real.log (1 + 1 / D) := by
        have hceil : (⌈max 0 L_val⌉₊ : ℝ) ≤ max 0 L_val + 1 := (Nat.ceil_lt_add_one (le_max_left _ _)).le
        have hL_nonneg : 0 ≤ L_val := by
          apply div_nonneg _ hlogg.le
          have h1 : 0 ≤ Real.log (1 + B_up / c₀) := Real.log_nonneg (by linarith [show 0 < B_up / c₀ by positivity])
          have h2 : 0 ≤ Real.log (1 + 1 / D) := Real.log_nonneg (by linarith [show 0 < 1 / D by positivity])
          linarith
        have hmax : max 0 L_val = L_val := max_eq_right hL_nonneg
        have hL_split : L_val = Real.log (1 + B_up / c₀) / Real.log g + B_const * Real.log (1 + 1 / D) := by
          simp only [L_val, B_const]; ring
        have hncast : (n : ℝ) = (⌈max 0 L_val⌉₊ : ℝ) + 1 := by simp [n]
        have hAeq : A_const = Real.log (1 + B_up / c₀) / Real.log g + 2 := rfl
        linarith
      have hMcast : (M : ℝ) = ((K_gap + 1 : ℕ) : ℝ) * ((k₀ : ℝ) + (n : ℝ) + 1) + (K_0 : ℝ) := by
        simp only [M, N]; push_cast; ring
      have hKg_nonneg : (0 : ℝ) ≤ ((K_gap + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show (k₀ : ℝ) + (n : ℝ) + 1 ≤ (k₀ : ℝ) + A_const + 3 + B_const * Real.log (1 + 1 / D) by linarith) hKg_nonneg
      calc (M : ℝ) = ((K_gap + 1 : ℕ) : ℝ) * ((k₀ : ℝ) + (n : ℝ) + 1) + (K_0 : ℝ) := hMcast
        _ ≤ ((K_gap + 1 : ℕ) : ℝ) * ((k₀ : ℝ) + A_const + 3 + B_const * Real.log (1 + 1 / D)) + (K_0 : ℝ) := by linarith
        _ = C_idx + ((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D) := by simp only [C_idx]; ring
    have hρM : ρ ^ (C_idx + ((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D)) ≤ ρ ^ M := by
      rw [← Real.rpow_natCast ρ M]
      exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hM_bound
    have hpow_eq : ρ ^ (((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D)) =
        (1 + 1 / D) ^ (-P₀) := by
      have hpos1 : 0 < 1 + 1 / D := by positivity
      rw [Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos hpos1]
      congr 1
      have hlog_inv : Real.log ρ = -Real.log (1 / ρ) := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_inv]
      simp only [P₀]
      ring
    have h1D_le : 1 + 1 / D ≤ (D_max + 1) / D := by
      rw [add_div]
      have : 1 ≤ D_max / D := (one_le_div hD).mpr hDle
      linarith
    have h1D_rpow : ((D_max + 1) / D) ^ (-P₀) ≤ (1 + 1 / D) ^ (-P₀) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1D_le (neg_nonpos.mpr hP₀_pos.le)
    have hsplit : ((D_max + 1) / D) ^ (-P₀) = (D_max + 1) ^ (-P₀) * D ^ P₀ := by
      rw [Real.div_rpow (by linarith) hD.le, Real.rpow_neg hD.le, div_inv_eq_mul]
    have hD1P : D ^ (1 + P₀) = D ^ P₀ * D := by
      rw [Real.rpow_add hD, Real.rpow_one, mul_comm]
    have hmain_ρ : c_final * D ^ P₀ ≤ h₀ * ρ ^ M := by
      calc c_final * D ^ P₀
          = h₀ * ρ ^ C_idx * ((D_max + 1) ^ (-P₀) * D ^ P₀) := by simp only [c_final]; ring
        _ = h₀ * ρ ^ C_idx * ((D_max + 1) / D) ^ (-P₀) := by rw [← hsplit]
        _ ≤ h₀ * ρ ^ C_idx * (1 + 1 / D) ^ (-P₀) := by
              apply mul_le_mul_of_nonneg_left h1D_rpow
              exact mul_nonneg hh₀.le (Real.rpow_nonneg hρ0.le _)
        _ = h₀ * (ρ ^ C_idx * ρ ^ (((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D))) := by
              rw [← hpow_eq]; ring
        _ = h₀ * ρ ^ (C_idx + ((K_gap + 1 : ℕ) : ℝ) * B_const * Real.log (1 + 1 / D)) := by
              rw [← Real.rpow_add hρ0]
        _ ≤ h₀ * ρ ^ M := mul_le_mul_of_nonneg_left hρM hh₀.le
    calc c_final * D ^ (1 + P₀)
        = (c_final * D ^ P₀) * D := by rw [hD1P]; ring
      _ ≤ (h₀ * ρ ^ M) * D := mul_le_mul_of_nonneg_right hmain_ρ hD.le
  -- Now prove by contradiction that h₀ * ρ^M * D < W!
  suffices hstrict : h₀ * ρ ^ M * D < W from lt_of_le_of_lt hcD_le hstrict
  by_contra hnot
  push_neg at hnot
  -- hnot : W ≤ h₀ * ρ ^ M * D
  -- Step A: Lower bound on S_{N-1} via dyadic_geometric_growth:
  have hmono : ∀ j ≤ M, h₀ * ρ ^ M ≤ h₀ * ρ ^ j := fun j hj =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le hj) hh₀.le
  have hhpos : ∀ j ≤ M, 0 < h₀ * ρ ^ j := fun j _ => mul_pos hh₀ (pow_pos hρ0 j)
  have hgrow := dyadic_geometric_growth hD hc₀ hC₁ hmono hhpos
    (fun i _ => hPlow i) hnot (fun j hj1 _ => hrec j hj1) hk₀_ge n (by omega)
  -- Since k₀ + 1 ≥ 1, ∑ i < k₀ + 1, P i ≥ P 0 ≥ c₀ * D:
  have hS0 : c₀ * D ≤ ∑ i ∈ Finset.range (k₀ + 1), P i := by
    have hmem : (0 : ℕ) ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ i ∈ Finset.range (k₀ + 1), 0 ≤ P i := fun i _ =>
      le_trans (mul_nonneg hc₀.le hD.le) (hPlow i)
    exact (hPlow 0).trans (Finset.single_le_sum hnonneg hmem)
  have hS_lower : g ^ n * (c₀ * D) ≤ ∑ i ∈ Finset.range N, P i := by
    have hgn : 0 ≤ g ^ n := pow_nonneg (by linarith) n
    exact (mul_le_mul_of_nonneg_left hS0 hgn).trans hgrow
  -- Step B: Show B_up < g^n * (c₀ * D):
  have hS_strict : B_up < g ^ n * (c₀ * D) := by
    have hlog_gn : Real.log (1 + B_up / c₀) + Real.log (1 + 1 / D) < (n : ℝ) * Real.log g := by
      have hn_gt : L_val < (n : ℝ) := by
        have h1 : L_val ≤ max 0 L_val := le_max_right _ _
        have h2 : max 0 L_val ≤ (⌈max 0 L_val⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (n : ℝ) = (⌈max 0 L_val⌉₊ : ℝ) + 1 := by simp [n]
        linarith
      exact (div_lt_iff₀ hlogg).mp hn_gt
    have hexp := Real.exp_lt_exp.mpr hlog_gn
    have h1 : Real.exp (Real.log (1 + B_up / c₀) + Real.log (1 + 1 / D)) =
        (1 + B_up / c₀) * (1 + 1 / D) := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    have h2 : Real.exp ((n : ℝ) * Real.log g) = g ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h1, h2] at hexp
    have hB_lt : B_up / (c₀ * D) < (1 + B_up / c₀) * (1 + 1 / D) := by
      have : B_up / (c₀ * D) = (B_up / c₀) * (1 / D) := by ring
      rw [this]
      nlinarith [show 0 < B_up / c₀ by positivity, show 0 < 1 / D by positivity]
    exact (div_lt_iff₀ (mul_pos hc₀ hD)).mp (hB_lt.trans hexp)
  -- Step C: Upper bound on S_{N-1} via hiter and hrec at j = N:
  have hfactor_le : (C₀ * ρ) ^ (M - N) * (h₀ * ρ ^ M) ^ (γ - 1) ≤ 1 := by
    have hdiff : M - N = K_gap * N + K_0 := by omega
    -- Rewrite (C₀ * ρ)^(M-N) * (h₀ * ρ^M)^(γ-1) = (C₀ * ρ^γ)^(M-N) * (h₀ * ρ^N)^(γ-1)
    have hrew : (C₀ * ρ) ^ (M - N) * (h₀ * ρ ^ M) ^ (γ - 1) =
        (C₀ * ρ ^ γ) ^ (M - N) * (h₀ * ρ ^ N) ^ (γ - 1) := by
      have hρM_pos : 0 < ρ ^ M := pow_pos hρ0 M
      have hρN_pos : 0 < ρ ^ N := pow_pos hρ0 N
      have hM_eq : M = N + (M - N) := by omega
      have hsplitM : (h₀ * ρ ^ M) ^ (γ - 1) = (h₀ * ρ ^ N) ^ (γ - 1) * (ρ ^ (M - N)) ^ (γ - 1) := by
        conv_lhs => rw [hM_eq]
        rw [pow_add, ← mul_assoc, Real.mul_rpow (mul_pos hh₀ hρN_pos).le (pow_pos hρ0 _).le]
      rw [hsplitM]
      have hpow_comb : (C₀ * ρ) ^ (M - N) * (ρ ^ (M - N)) ^ (γ - 1) = (C₀ * ρ ^ γ) ^ (M - N) := by
        rw [mul_pow, mul_pow, mul_assoc]
        congr 1
        rw [← Real.rpow_natCast ρ (M - N), ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0,
          ← Real.rpow_natCast (ρ ^ γ) (M - N), ← Real.rpow_mul hρ0.le]
        congr 1; ring
      calc (C₀ * ρ) ^ (M - N) * ((h₀ * ρ ^ N) ^ (γ - 1) * (ρ ^ (M - N)) ^ (γ - 1))
          = ((C₀ * ρ) ^ (M - N) * (ρ ^ (M - N)) ^ (γ - 1)) * (h₀ * ρ ^ N) ^ (γ - 1) := by ring
        _ = (C₀ * ρ ^ γ) ^ (M - N) * (h₀ * ρ ^ N) ^ (γ - 1) := by rw [hpow_comb]
    rw [hrew]
    have h1 : (C₀ * ρ ^ γ) ^ (M - N) ≤ (1 / 2 : ℝ) ^ (M - N) :=
      pow_le_pow_left₀ (mul_nonneg hC₀.le (Real.rpow_nonneg hρ0.le _)) hcontr (M - N)
    have h2 : (1 / 2 : ℝ) ^ (M - N) * (h₀ * ρ ^ N) ^ (γ - 1) ≤ 1 := by
      have hpos : 0 < h₀ * ρ ^ N := mul_pos hh₀ (pow_pos hρ0 N)
      rw [← Real.exp_log (mul_pos (pow_pos (by norm_num) (M - N)) (Real.rpow_pos_of_pos hpos _))]
      rw [Real.exp_le_one_iff]
      rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (Real.rpow_pos_of_pos hpos _).ne',
        Real.log_pow, Real.log_rpow hpos, Real.log_mul hh₀.ne' (pow_ne_zero N hρ0.ne'),
        Real.log_pow]
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hlogh0 : Real.log h₀ = -Real.log (1 / h₀) := by rw [one_div, Real.log_inv, neg_neg]
      have hlogρ' : Real.log ρ = -Real.log (1 / ρ) := by rw [one_div, Real.log_inv, neg_neg]
      rw [hloghalf, hlogh0, hlogρ', hdiff]
      have hKg_ge : (1 - γ) * Real.log (1 / ρ) ≤ (K_gap : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
      have hK0_ge : (1 - γ) * Real.log (1 / h₀) ≤ (K_0 : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
      push_cast
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (mul_pos hh₀ (pow_pos hρ0 N)).le _)).trans h2
  have hWhM : W / (h₀ * ρ ^ M) ≤ D := (div_le_iff₀ (hhpos M le_rfl)).mpr (by linarith)
  have hWhN : W / (h₀ * ρ ^ N) ≤ D := by
    rw [div_le_iff₀ (hhpos N hNM.le)]
    have hle' : W ≤ h₀ * ρ ^ N * D := hnot.trans (mul_le_mul_of_nonneg_right (hmono N hNM.le) hD.le)
    linarith
  have hPN : P N ≤ C_up * D_max + C₂ * (1 + D_max) := by
    have h1 := hiter N M hNM
    have h2 : (C₀ * ρ) ^ (M - N) * P M ≤ C_up * D := by
      have hPM := hPup M
      calc (C₀ * ρ) ^ (M - N) * P M
          ≤ (C₀ * ρ) ^ (M - N) * (C_up * (h₀ * ρ ^ M) ^ (γ - 1) * D) :=
              mul_le_mul_of_nonneg_left hPM (pow_nonneg (mul_nonneg hC₀.le hρ0.le) _)
        _ = ((C₀ * ρ) ^ (M - N) * (h₀ * ρ ^ M) ^ (γ - 1)) * (C_up * D) := by ring
        _ ≤ 1 * (C_up * D) := mul_le_mul_of_nonneg_right hfactor_le (mul_nonneg hCup.le hD.le)
        _ = C_up * D := one_mul _
    nlinarith
  have hS_upper : ∑ i ∈ Finset.range N, P i ≤ B_up := by
    have h1 := hrec N (by omega)
    have h2 : D + P N + W / (h₀ * ρ ^ N) ≤
        D_max + (C_up * D_max + C₂ * (1 + D_max)) + D_max := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
  linarith

/-- Cauchy–Schwarz bridge from the orbit-derivative integral `W` to the pairing `J_*`
(`polynomialpairing`, L19758–19762): if `W ≤ √(C_m D) * √(C_J J_*)` and `c D^(1 + P₀) < W`,
then `(c² / (C_m C_J)) D^(1 + 2 P₀) < J_*`. -/
theorem pairing_zero_of_orbit_integral
    {D W J_star c P₀ C_m C_J : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hCm : 0 < C_m) (hCJ : 0 < C_J)
    (hW : c * D ^ (1 + P₀) < W)
    (hCS : W ^ 2 ≤ (C_m * D) * (C_J * J_star)) :
    (c ^ 2 / (C_m * C_J)) * D ^ (1 + 2 * P₀) < J_star := by
  have hWpos : 0 < c * D ^ (1 + P₀) := mul_pos hc (Real.rpow_pos_of_pos hD _)
  have hsq : (c * D ^ (1 + P₀)) ^ 2 < W ^ 2 := sq_lt_sq' (by linarith) hW
  have hcomb : c ^ 2 * D ^ (2 + 2 * P₀) < C_m * C_J * D * J_star := by
    have hrew : (c * D ^ (1 + P₀)) ^ 2 = c ^ 2 * D ^ (2 + 2 * P₀) := by
      rw [mul_pow, ← Real.rpow_natCast (D ^ (1 + P₀)) 2, ← Real.rpow_mul hD.le]
      congr 2; push_cast; ring
    rw [hrew] at hsq
    linarith
  have hDexp : D ^ (2 + 2 * P₀) = D * D ^ (1 + 2 * P₀) := by
    rw [show (2 : ℝ) + 2 * P₀ = 1 + (1 + 2 * P₀) by ring, Real.rpow_add hD, Real.rpow_one]
  rw [hDexp] at hcomb
  have hdiv : c ^ 2 * D ^ (1 + 2 * P₀) < C_m * C_J * J_star := by
    nlinarith [hD]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hCm hCJ)]
  linarith

/-! ## Part 3: Two-shift cost sublevel measure & integral bounds (`twoshiftcost`, L1906–2031) -/

/-- If `J(s) + J(t) ≥ (1/2) a³ (s - t)² D` for all `s, t` in an interval `I` of length `≤ a`,
then any two points of `S = {s ∈ I : J(s) ≤ ε D}` are at distance `≤ 2 √(ε / a³)`,
hence `volume S ≤ ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3))`. -/
lemma two_shift_subinterval_measure
    {J : ℝ → ℝ} {a D ε u v : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hε : 0 ≤ ε) (huv : v - u ≤ a)
    (hpair : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
      (1 / 2 : ℝ) * a ^ 3 * (s - t) ^ 2 * D ≤ J s + J t) :
    volume { s ∈ Icc u v | J s ≤ ε * D } ≤
      ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3)) := by
  set S : Set ℝ := { s ∈ Icc u v | J s ≤ ε * D }
  by_cases hne : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    set r : ℝ := 2 * Real.sqrt (ε / a ^ 3)
    have hdiam : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ r := by
      intro s hs t ht
      have h1 := hpair s hs.1 t ht.1
      have h2 : (1 / 2 : ℝ) * a ^ 3 * (s - t) ^ 2 * D ≤ 2 * ε * D := by
        linarith [hs.2, ht.2]
      have h3 : (s - t) ^ 2 ≤ 4 * (ε / a ^ 3) := by
        have hD' : (1 / 2 : ℝ) * a ^ 3 * (s - t) ^ 2 ≤ 2 * ε := by nlinarith [hD]
        have ha3 : 0 < a ^ 3 := pow_pos ha 3
        rw [mul_div_assoc', le_div_iff₀ ha3]
        linarith
      have hsq : |s - t| ≤ Real.sqrt (4 * (ε / a ^ 3)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h3
      have h4 : Real.sqrt (4 * (ε / a ^ 3)) = r := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    -- Since S ⊆ Icc (sInf S) (sSup S) and sSup S - sInf S ≤ r:
    have hbdd_above : BddAbove S := ⟨v, fun s hs => hs.1.2⟩
    have hbdd_below : BddBelow S := ⟨u, fun s hs => hs.1.1⟩
    have hsub : S ⊆ Icc (sInf S) (sSup S) := fun s hs =>
      ⟨csInf_le hbdd_below hs, le_csSup hbdd_above hs⟩
    have hlen : sSup S - sInf S ≤ r := by
      have hsup : sSup S ≤ sInf S + r := by
        refine csSup_le ⟨s₀, hs₀⟩ (fun s hs => ?_)
        have hinf : s - r ≤ sInf S := by
          refine le_csInf ⟨s₀, hs₀⟩ (fun t ht => ?_)
          have := hdiam s hs t ht
          linarith [(abs_le.mp this).2]
        linarith
      linarith
    calc volume S ≤ volume (Icc (sInf S) (sSup S)) := measure_mono hsub
      _ = ENNReal.ofReal (sSup S - sInf S) := Real.volume_Icc
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hlen
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- **Theorem `twoshiftcost` (sublevel measure bound, L1919):**
Given `J(s) + J(t) ≥ (1/2) a³ (s - t)² D` for all `s, t ∈ [-T, T]` with `|s - t| ≤ a`,
the sublevel set `{s ∈ [-T, T] : J(s) ≤ ε D}` has Lebesgue measure at most
`(⌈2T / a⌉₊ : ℝ) * 2 * √(ε / a³) ≤ (2T/a + 1) * 2 a^(-3/2) √ε`. -/
theorem two_shift_sublevel_measure
    {J : ℝ → ℝ} {T a D ε : ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hD : 0 < D) (hε : 0 ≤ ε)
    (hpair : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |s - t| ≤ a →
      (1 / 2 : ℝ) * a ^ 3 * (s - t) ^ 2 * D ≤ J s + J t) :
    volume { s ∈ Icc (-T) T | J s ≤ ε * D } ≤
      ENNReal.ofReal ((2 * T / a + 1) * (2 * Real.sqrt (ε / a ^ 3))) := by
  set N : ℕ := ⌈2 * T / a⌉₊
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : 2 * T / a ≤ 0 := by simpa [N, h0] using Nat.le_ceil (2 * T / a)
    have hpos : 0 < 2 * T / a := by positivity
    linarith)
  have hN_ge : 2 * T / a ≤ (N : ℝ) := Nat.le_ceil _
  have hstep_le : 2 * T / (N : ℝ) ≤ a := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
    exact (div_le_iff₀ ha).mp hN_ge |> fun h => by linarith
  set δ : ℝ := 2 * T / (N : ℝ)
  have hδpos : 0 < δ := by positivity
  -- Cover [-T, T] by N subintervals I_k = [-T + k δ, -T + (k+1) δ] of length δ ≤ a
  have hcover : { s ∈ Icc (-T) T | J s ≤ ε * D } ⊆
      ⋃ k ∈ Finset.range N, { s ∈ Icc (-T + (k : ℝ) * δ) (-T + ((k : ℝ) + 1) * δ) | J s ≤ ε * D } := by
    intro s ⟨⟨hs1, hs2⟩, hsJ⟩
    rw [Set.mem_iUnion]
    -- Choose k = min (N - 1) ⌊(s + T) / δ⌋₊
    set k : ℕ := min (N - 1) ⌊(s + T) / δ⌋₊
    refine ⟨k, ?_⟩
    rw [Set.mem_iUnion]
    have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos Nat.zero_lt_one)
    refine ⟨Finset.mem_range.mpr hk_lt, ⟨⟨?_, ?_⟩, hsJ⟩⟩
    · have hk_le : (k : ℝ) ≤ (s + T) / δ := by
        have h1 : (k : ℝ) ≤ (⌊(s + T) / δ⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        exact h1.trans (Nat.floor_le (div_nonneg (by linarith) hδpos.le))
      have := (le_div_iff₀ hδpos).mp hk_le
      linarith
    · by_cases hcase : ⌊(s + T) / δ⌋₊ ≤ N - 1
      · have hkeq : k = ⌊(s + T) / δ⌋₊ := min_eq_right hcase
        have hlt : (s + T) / δ < (k : ℝ) + 1 := by
          rw [hkeq]; exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hδpos).mp hlt
        linarith
      · have hkeq : k = N - 1 := min_eq_left (le_of_not_ge hcase)
        have hN1 : ((k : ℝ) + 1) * δ = 2 * T := by
          have : ((k : ℝ) + 1) = (N : ℝ) := by
            rw [hkeq, Nat.cast_sub hNpos, Nat.cast_one]; ring
          rw [this]
          simp only [δ]
          exact mul_div_cancel₀ (2 * T) (Nat.cast_ne_zero.mpr (by omega))
        linarith
  have hsub_meas : ∀ k ∈ Finset.range N,
      volume { s ∈ Icc (-T + (k : ℝ) * δ) (-T + ((k : ℝ) + 1) * δ) | J s ≤ ε * D } ≤
        ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3)) := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    apply two_shift_subinterval_measure ha hD hε (by ring_nf; linarith)
    intro s hs t ht
    have hs_in : s ∈ Icc (-T) T := by
      refine ⟨by nlinarith [hs.1, hδpos], ?_⟩
      have hk1 : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hklt
      have hmul : ((k : ℝ) + 1) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδpos.le
      have hNδ : (N : ℝ) * δ = 2 * T := mul_div_cancel₀ (2 * T) (Nat.cast_ne_zero.mpr (by omega))
      linarith [hs.2]
    have ht_in : t ∈ Icc (-T) T := by
      refine ⟨by nlinarith [ht.1, hδpos], ?_⟩
      have hk1 : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hklt
      have hmul : ((k : ℝ) + 1) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδpos.le
      have hNδ : (N : ℝ) * δ = 2 * T := mul_div_cancel₀ (2 * T) (Nat.cast_ne_zero.mpr (by omega))
      linarith [ht.2]
    have hdist : |s - t| ≤ a := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hstep_le]
    exact hpair s hs_in t ht_in hdist
  have hsum_le : volume { s ∈ Icc (-T) T | J s ≤ ε * D } ≤
      ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3)) := by
    calc volume { s ∈ Icc (-T) T | J s ≤ ε * D }
        ≤ volume (⋃ k ∈ Finset.range N,
            { s ∈ Icc (-T + (k : ℝ) * δ) (-T + ((k : ℝ) + 1) * δ) | J s ≤ ε * D }) :=
            measure_mono hcover
      _ ≤ ∑ k ∈ Finset.range N,
            volume { s ∈ Icc (-T + (k : ℝ) * δ) (-T + ((k : ℝ) + 1) * δ) | J s ≤ ε * D } :=
            measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3)) :=
            Finset.sum_le_sum hsub_meas
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hN_le : (N : ℝ) ≤ 2 * T / a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc volume { s ∈ Icc (-T) T | J s ≤ ε * D }
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sqrt (ε / a ^ 3)) := hsum_le
    _ = ENNReal.ofReal ((N : ℝ) * (2 * Real.sqrt (ε / a ^ 3))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * T / a + 1) * (2 * Real.sqrt (ε / a ^ 3))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN_le (by positivity))

/-- **Theorem `twoshiftcost` (integral lower bound on any measurable `E ⊆ [-T, T]`, L1921):**
If `J ≥ 0` is integrable on a measurable set `E ⊆ [-T, T]` and
`volume {s ∈ [-T, T] : J(s) ≤ ε D} ≤ M √ε` for all `ε ≥ 0`, then choosing
`ε = (|E| / (2 M))²` gives by Markov's inequality
`∫_{s ∈ E} J(s) ds ≥ (1 / (8 M²)) |E|³ D`. -/
theorem two_shift_integral_lower_bound
    {J : ℝ → ℝ} {E : Set ℝ} {T M D : ℝ}
    (hM : 0 < M) (hD : 0 < D) (hEmeas : MeasurableSet E) (hEsub : E ⊆ Icc (-T) T)
    (hJnn : ∀ s ∈ E, 0 ≤ J s)
    (hJint : IntegrableOn J E volume)
    (hsub : ∀ ε : ℝ, 0 ≤ ε →
      volume { s ∈ Icc (-T) T | J s ≤ ε * D } ≤ ENNReal.ofReal (M * Real.sqrt ε)) :
    (1 / (8 * M ^ 2)) * (volume.real E) ^ 3 * D ≤ ∫ s in E, J s := by
  set m : ℝ := volume.real E
  have hm_nn : 0 ≤ m := measureReal_nonneg
  by_cases hm0 : m = 0
  · rw [hm0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    exact setIntegral_nonneg hEmeas hJnn
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
    set ε : ℝ := (m / (2 * M)) ^ 2
    have hε_pos : 0 < ε := sq_pos_of_pos (div_pos hm_pos (by positivity))
    set A : Set ℝ := { s ∈ E | ε * D < J s }
    set B : Set ℝ := { s ∈ E | J s ≤ ε * D }
    have hB_le : volume B ≤ ENNReal.ofReal (m / 2) := by
      have hBsub : B ⊆ { s ∈ Icc (-T) T | J s ≤ ε * D } := fun s hs => ⟨hEsub hs.1, hs.2⟩
      have hsqrt : Real.sqrt ε = m / (2 * M) := Real.sqrt_sq (by positivity)
      have hMsqrt : M * Real.sqrt ε = m / 2 := by rw [hsqrt]; field_simp
      exact (measure_mono hBsub).trans ((hsub ε hε_pos.le).trans (by rw [hMsqrt]))
    have hE_eq : E ⊆ A ∪ B := fun s hs => by
      by_cases h : ε * D < J s
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, le_of_not_gt h⟩
    have hA_meas : ENNReal.ofReal (m / 2) ≤ volume A := by
      have h1 : volume E ≤ volume A + volume B :=
        (measure_mono hE_eq).trans (measure_union_le A B)
      have hE_ofReal : volume E = ENNReal.ofReal m := (ENNReal.ofReal_toReal hEfin).symm
      rw [hE_ofReal] at h1
      have h2 : ENNReal.ofReal m ≤ volume A + ENNReal.ofReal (m / 2) :=
        h1.trans (add_le_add_right hB_le (volume A))
      have hm_split : ENNReal.ofReal m = ENNReal.ofReal (m / 2) + ENNReal.ofReal (m / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [hm_split] at h2
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
    -- Use lintegral Markov inequality on volume.restrict E (no Measurable J needed beyond IntegrableOn):
    have hnn_eq : ENNReal.ofReal (∫ s in E, J s) = ∫⁻ s in E, ENNReal.ofReal (J s) :=
      ofReal_integral_eq_lintegral_ofReal hJint ((ae_restrict_iff' hEmeas).mpr (Filter.Eventually.of_forall hJnn))
    have hA_in_rest : volume A = (volume.restrict E) A := by
      have hAsubE : A ⊆ E := fun _ hs => hs.1
      rw [Measure.restrict_apply' hEmeas, Set.inter_eq_self_of_subset_left hAsubE]
    have hlint_ge : ENNReal.ofReal (ε * D) * ENNReal.ofReal (m / 2) ≤
        ∫⁻ s in E, ENNReal.ofReal (J s) := by
      have hmarkov : ENNReal.ofReal (ε * D) *
          (volume.restrict E) { s | ENNReal.ofReal (ε * D) ≤ ENNReal.ofReal (J s) } ≤
          ∫⁻ s in E, ENNReal.ofReal (J s) :=
        mul_meas_ge_le_lintegral₀ hJint.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε * D))
      have hAsub_ge : A ⊆ { s | ENNReal.ofReal (ε * D) ≤ ENNReal.ofReal (J s) } :=
        fun _ hs => ENNReal.ofReal_le_ofReal hs.2.le
      have hvolA : ENNReal.ofReal (m / 2) ≤
          (volume.restrict E) { s | ENNReal.ofReal (ε * D) ≤ ENNReal.ofReal (J s) } := by
        rw [hA_in_rest] at hA_meas
        exact hA_meas.trans (measure_mono hAsub_ge)
      calc ENNReal.ofReal (ε * D) * ENNReal.ofReal (m / 2)
          ≤ ENNReal.ofReal (ε * D) *
              (volume.restrict E) { s | ENNReal.ofReal (ε * D) ≤ ENNReal.ofReal (J s) } := by
              gcongr
        _ ≤ ∫⁻ s in E, ENNReal.ofReal (J s) := hmarkov
    rw [← hnn_eq, ← ENNReal.ofReal_mul (by positivity)] at hlint_ge
    have hreal := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hEmeas hJnn)).mp hlint_ge
    have hcalc : (1 / (8 * M ^ 2)) * m ^ 3 * D = (ε * D) * (m / 2) := by
      simp only [ε]; field_simp; ring
    linarith

/-! ## Part 4: All-shift lower bound (`singleperiod`, L2041–2053) -/

/-- **Theorem `singleperiod` (all-shift lower bound, L2047–2052):**
Given:
- `J` even (`J(-s) = J(s)`),
- zero-shift polynomial bound `c₀ D^(1 + P) ≤ J 0` (from `polynomialpairing`),
- single-period upper bound `lag(2s) ≤ C₁ s² e^(C₁ s) J(s)` for `s > 0`,
- uniform lag lower bound `c₂ (min 1 (2s))² D^(1 + P) ≤ lag(2s)` for `s > 0`
  (from `uniformlagpower`),
we deduce `c e^(-C |s|) D^(1 + P) ≤ J s` for EVERY real `s`! -/
theorem all_shift_pairing_lower_bound
    {J lag : ℝ → ℝ} {D P c₀ C₁ c₂ : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (heven : ∀ s : ℝ, J (-s) = J s)
    (hzero : c₀ * D ^ (1 + P) ≤ J 0)
    (hperiod : ∀ s : ℝ, 0 < s → lag (2 * s) ≤ C₁ * s ^ 2 * Real.exp (C₁ * s) * J s)
    (hlag : ∀ s : ℝ, 0 < s → c₂ * (min 1 (2 * s)) ^ 2 * D ^ (1 + P) ≤ lag (2 * s)) :
    let c := min c₀ (c₂ / C₁)
    let C := C₁ + 2
    0 < c ∧ 0 < C ∧ ∀ s : ℝ, c * Real.exp (-C * |s|) * D ^ (1 + P) ≤ J s := by
  intro c C
  have hc_pos : 0 < c := lt_min hc₀ (div_pos hc₂ hC₁)
  have hC_pos : 0 < C := by positivity
  refine ⟨hc_pos, hC_pos, ?_⟩
  intro s
  have hDP : 0 < D ^ (1 + P) := Real.rpow_pos_of_pos hD _
  -- Reduce to s ≥ 0 by evenness
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → c * Real.exp (-C * t) * D ^ (1 + P) ≤ J t by
    by_cases hs : 0 ≤ s
    · simpa [abs_of_nonneg hs] using hnonneg s hs
    · have hneg : 0 ≤ -s := by linarith
      have hstep := hnonneg (-s) hneg
      rw [heven s] at hstep
      rwa [abs_of_neg (lt_of_not_ge hs)]
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hDP.le).trans hzero
  · have h1 := (hlag t ht_pos).trans (hperiod t ht_pos)
    have hdenom_pos : 0 < C₁ * t ^ 2 * Real.exp (C₁ * t) := by positivity
    -- Bound (min 1 (2t))^2 / t^2 ≥ e^(-2 t):
    have hratio : Real.exp (-2 * t) ≤ (min 1 (2 * t)) ^ 2 / t ^ 2 := by
      by_cases h2t : 2 * t ≤ 1
      · rw [min_eq_right h2t]
        have heq : (2 * t) ^ 2 / t ^ 2 = 4 := by field_simp; ring
        rw [heq]
        have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · push_neg at h2t
        rw [min_eq_left h2t.le, one_pow]
        -- Need e^(-2t) ≤ 1 / t^2, i.e., t^2 ≤ e^(2t), which follows from t ≤ e^t!
        have hte : t ≤ Real.exp t := (Real.add_one_le_exp t).trans' (by linarith)
        have hsq : t ^ 2 ≤ Real.exp (2 * t) := by
          calc t ^ 2 ≤ (Real.exp t) ^ 2 := sq_le_sq' (by linarith) hte
            _ = Real.exp (2 * t) := by rw [sq, ← Real.exp_add, two_mul]
        rw [le_div_iff₀ (sq_pos_of_pos ht_pos), show -2 * t = -(2 * t) by ring, Real.exp_neg]
        have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
        calc (Real.exp (2 * t))⁻¹ * t ^ 2
            ≤ (Real.exp (2 * t))⁻¹ * Real.exp (2 * t) :=
              mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hexp_pos.le)
          _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    have hJ : (c₂ / C₁) * Real.exp (-C * t) * D ^ (1 + P) ≤ J t := by
      have hdiv : (c₂ / C₁) * ((min 1 (2 * t)) ^ 2 / t ^ 2) * Real.exp (-(C₁ * t)) * D ^ (1 + P) ≤ J t := by
        have := (div_le_iff₀ hdenom_pos).mpr (show c₂ * (min 1 (2 * t)) ^ 2 * D ^ (1 + P) ≤ J t * (C₁ * t ^ 2 * Real.exp (C₁ * t)) by linarith)
        convert this using 1
        rw [Real.exp_neg]
        field_simp
      have hexp_split : Real.exp (-C * t) = Real.exp (-2 * t) * Real.exp (-(C₁ * t)) := by
        rw [← Real.exp_add]; congr 1; simp only [C]; ring
      rw [hexp_split]
      have hmul : (c₂ / C₁) * (Real.exp (-2 * t) * Real.exp (-(C₁ * t))) * D ^ (1 + P) ≤
          (c₂ / C₁) * ((min 1 (2 * t)) ^ 2 / t ^ 2) * Real.exp (-(C₁ * t)) * D ^ (1 + P) := by
        have hpos : 0 ≤ (c₂ / C₁) * Real.exp (-(C₁ * t)) * D ^ (1 + P) := by positivity
        nlinarith [hratio, hpos]
      exact hmul.trans hdiv
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)) hDP.le).trans hJ

/-! ## Part 5: Odd-length shift addition (`addshifts`, L2487–2498) -/

/-- Iterative alternating-sum inequality (`addshifts`, L2487–2498):
if `p(a + b - c) ≤ K (p(a) + p(b) + p(c))` with `K ≥ 1` and `p ≥ 0`, then for any
`m` steps of alternating additions `a₀ + ∑_{i < m} (b_i - c_i)`, `p` is controlled by
`K^m * (p a₀ + ∑_{i < m} (p (b i) + p (c i)))`. -/
theorem alternating_shift_sum
    {p : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (hp : ∀ x, 0 ≤ p x)
    (h3 : ∀ a b c : ℝ, p (a + b - c) ≤ K * (p a + p b + p c)) :
    ∀ (m : ℕ) (a₀ : ℝ) (b c : ℕ → ℝ),
      p (a₀ + ∑ i ∈ Finset.range m, (b i - c i)) ≤
        K ^ m * (p a₀ + ∑ i ∈ Finset.range m, (p (b i) + p (c i))) := by
  intro m
  induction m with
  | zero =>
    intro a₀ b c
    simp
  | succ m ih =>
    intro a₀ b c
    set S := a₀ + ∑ i ∈ Finset.range m, (b i - c i)
    have hrew : a₀ + ∑ i ∈ Finset.range (m + 1), (b i - c i) = S + b m - c m := by
      rw [Finset.sum_range_succ]; simp only [S]; ring
    rw [hrew]
    have hstep := h3 S (b m) (c m)
    have hih := ih a₀ b c
    have hKpos : 0 ≤ K := by linarith
    have hKm : 1 ≤ K ^ m := one_le_pow₀ hK
    have hsum_nn : 0 ≤ p (b m) + p (c m) := add_nonneg (hp _) (hp _)
    have hle1 : p S + p (b m) + p (c m) ≤
        K ^ m * (p a₀ + ∑ i ∈ Finset.range m, (p (b i) + p (c i))) +
        K ^ m * (p (b m) + p (c m)) := by
      nlinarith [hih, hKm, hsum_nn]
    calc p (S + b m - c m)
        ≤ K * (p S + p (b m) + p (c m)) := hstep
      _ ≤ K * (K ^ m * (p a₀ + ∑ i ∈ Finset.range m, (p (b i) + p (c i))) +
            K ^ m * (p (b m) + p (c m))) := mul_le_mul_of_nonneg_left hle1 hKpos
      _ = K ^ (m + 1) * (p a₀ + ∑ i ∈ Finset.range (m + 1), (p (b i) + p (c i))) := by
            rw [Finset.sum_range_succ, pow_succ']; ring

/-! ## Part 6: Flow-invariance sampling bound (`twoshiftcost`, L2005–2020) -/

/-- **Theorem `twoshiftcost` (sampling & invariance step, L2005–2020):**
On a probability space `(V, μ)`, if `0 ≤ f v ≤ 1` is integrable with
`∫ v, f v ∂μ ≥ α > 0`, then the superlevel set `{v | α / 2 ≤ f v}` has measure
at least `α / 2`! Applied to the averaged inequality
`η₀ * μ(F) ≤ (2 + 2 T) * ∫ f dμ` (by flow-invariance of `μ`), this gives the
explicit mass lower bound `μ {v | f v ≥ η₀ * μ(F) / (4 + 4 T)} ≥ η₀ * μ(F) / (4 + 4 T)`. -/
theorem bounded_integral_superlevel_mass
    {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    {f : V → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1)
    (hfmeas : Measurable f) (hfint : Integrable f μ)
    (havg : α ≤ ∫ v, f v ∂μ) :
    ENNReal.ofReal (α / 2) ≤ μ { v | α / 2 ≤ f v } := by
  set S : Set V := { v | α / 2 ≤ f v }
  have hSmeas : MeasurableSet S := measurableSet_le measurable_const hfmeas
  -- Pointwise: f v ≤ α / 2 + S.indicator (fun _ => 1) v!
  have hpt : ∀ v, f v ≤ α / 2 + S.indicator (fun _ => (1 : ℝ)) v := by
    intro v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]; linarith [hf1 v]
    · rw [Set.indicator_of_notMem hv, add_zero]
      exact le_of_not_ge hv
  have hint_ind : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hSmeas
  have hle : ∫ v, f v ∂μ ≤ ∫ v, (α / 2 + S.indicator (fun _ => (1 : ℝ)) v) ∂μ :=
    integral_mono hfint ((integrable_const (α / 2)).add hint_ind) hpt
  rw [integral_add (integrable_const (α / 2)) hint_ind,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_indicator_const (1 : ℝ) hSmeas, smul_eq_mul, mul_one, Measure.real] at hle
  have hreal : α / 2 ≤ (μ S).toReal := by linarith
  have hSfin : μ S ≠ ⊤ := measure_ne_top μ S
  rw [← ENNReal.ofReal_toReal hSfin]
  exact ENNReal.ofReal_le_ofReal hreal

end AnalyticConjugacy.Pairing
