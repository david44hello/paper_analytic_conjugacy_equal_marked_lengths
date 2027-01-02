-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core definitions for Analytic Conjugacy and Equal Marked Lengths

Shared definitions and typed hypothesis structures for the formalization of
*Equal Marked Lengths Force Analytically Conjugate Geodesic Flows on Closed
Real Analytic Negatively Curved Manifolds* (v1).

The comments above the compared theorems name all hypotheses. All other
comments of the library, also those at the head of a file, are short
descriptions. They do not always repeat each hypothesis. What is proved is
the Lean statement below the comment.
-/

@[expose] public section
noncomputable section

open scoped Matrix BigOperators Topology
open Matrix MeasureTheory

namespace AnalyticConjugacy

/-! ## 1. Focal times and trace-free symmetric matrices (Section 1, Theorem A) -/

/-- The mean of a finite tuple of `d` real focal times (`d ≥ 1`). -/
def meanFocal {d : ℕ} (τ : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, τ i) / (d : ℝ)

/-- Squared Hilbert–Schmidt norm of the trace-free part of a diagonalizable
symmetric matrix with eigenvalues `τ : Fin d → ℝ`, equal to `∑ (τ i - u)^2`. -/
def traceFreeSq {d : ℕ} (τ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (τ i - meanFocal τ) ^ 2

/-- The focal spread `τ_max - τ_min` for an ordered tuple `τ : Fin d → ℝ` (`hd : 0 < d`). -/
def focalSpread {d : ℕ} (hd : 0 < d) (τ : Fin d → ℝ) : ℝ :=
  τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ - τ ⟨0, hd⟩

/-- Infinite-order vanishing (flatness) of a nonnegative real function `f` at a
point `x₀` in a metric space: for every `j ≥ 1`, `f x = O(dist x x₀ ^ j)` near `x₀`. -/
def VanishesToInfiniteOrder {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x₀ : X) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ C > 0, ∃ r > 0, ∀ x : X, dist x x₀ < r → |f x| ≤ C * dist x x₀ ^ j

/-- Vanishing to order at least `j` at `x₀`. -/
def VanishesToOrder {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x₀ : X) (j : ℕ) : Prop :=
  ∃ C > 0, ∃ r > 0, ∀ x : X, dist x x₀ < r → |f x| ≤ C * dist x x₀ ^ j

/-- Two-sided comparability `f ≍ g` near `0` through nonzero shifts `s ≠ 0`. -/
def ComparableAtZero (f g : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
    c * g s ≤ f s ∧ f s ≤ C * g s

/-! ## 2. Moving frames, Cayley matrix, and orthogonal graph involution (Section 3, Theorem E) -/

/-- The symmetric matrix `I + Rᵀ R` for a `d × d` real matrix `R`. -/
def gramPlusOne {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Rᵀ * R

/-- The symmetric matrix `I + R Rᵀ` for a `d × d` real matrix `R`. -/
def coGramPlusOne {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + R * Rᵀ

/-- The Cayley transform `V(R) = (R Rᵀ - I) (R Rᵀ + I)⁻¹` from `singleperiod` (L2066). -/
def cayleyTarget {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (R * Rᵀ - 1) * (coGramPlusOne R)⁻¹

/-- The block involution `S(R)` on `ℝ^d ⊕ ℝ^d` equal to `-1` on `{(u, -R u)}`
and `+1` on its orthogonal complement `{(Rᵀ w, w)}`:
- top-left block: `(Rᵀ R - I) (I + Rᵀ R)⁻¹`
- top-right block: `2 (I + Rᵀ R)⁻¹ Rᵀ`
- bottom-left block: `2 R (I + Rᵀ R)⁻¹`
- bottom-right block: `(I - R Rᵀ) (I + R Rᵀ)⁻¹ = -V(R)`. -/
def graphInvolution {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    ((Rᵀ * R - 1) * (gramPlusOne R)⁻¹)
    ((2 : ℝ) • ((gramPlusOne R)⁻¹ * Rᵀ))
    ((2 : ℝ) • (R * (gramPlusOne R)⁻¹))
    ((1 - R * Rᵀ) * (coGramPlusOne R)⁻¹)

/-- The orthogonal projection `Π(R) = (1/2) (I - S(R))` onto the graph `{(u, -R u)}`
(`singleperiod`, L2067). -/
def graphProjection {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  ((1 / 2 : ℝ)) • (1 - graphInvolution R)

/-! ## 3. Spectral trace exponent helper (Theorem F, `sectiongain` / `movingedge`) -/

/-- The critical integrability exponent `4 / (11 d + 1)` of Theorem F (`maintrace`). -/
def mainTraceExponent (d : ℕ) : ℝ :=
  (4 : ℝ) / (11 * (d : ℝ) + 1)

/-- The earlier moving-edge integrability exponent `1 / ((2d + 1) + 3d / 4) = 4 / (11 d + 4)`. -/
def movingEdgeExponent (d : ℕ) : ℝ :=
  (1 : ℝ) / (((2 * d + 1 : ℕ) : ℝ) + (3 : ℝ) * (d : ℝ) / 4)

/-! ## 4. Laplace correlation sums and heat trace (Theorem G, `basesquare`) -/

/-- Truncated Laplace correlation sum
`E_s(R) = ∑_{λ_j ≤ R, μ_l ≤ R} w(j, l)` on a finite cutoff index set. -/
def laplaceCorrelationSum {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (w : ι₁ → ι₂ → ℝ) (R : ℝ) : ℝ :=
  ∑ j ∈ S₁.filter (fun j => lam j ≤ R), ∑ l ∈ S₂.filter (fun l => mu l ≤ R), w j l

/-- Full heat-weighted correlation series `H(t) = ∑'_{j, l} exp(-t (λ_j² + μ_l²)) w(j, l)`. -/
def heatCorrelationTrace {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ)
    (w : ι₁ → ι₂ → ℝ) (t : ℝ) : ℝ :=
  ∑' p : ι₁ × ι₂, Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w p.1 p.2

/-! ## 5. Variational functional for spherical averages (Theorems B, C, D) -/

/-- The normalized quadratic norm-loss functional `q_s(g) = (‖g‖² - ‖T_s g‖²) / s²`. -/
def normLossQuotient {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : ℝ → H₁ →L[ℝ] H₂) (s : ℝ) (g : H₁) : ℝ :=
  (‖g‖ ^ 2 - ‖T s g‖ ^ 2) / s ^ 2

/-- The Rayleigh–Courant–Fischer variational value
`b_i(s) = inf_{dim V = i} sup_{g ∈ V, ‖g‖ = 1} q_s(g)` on a real Hilbert space `H₁`
of mean-zero functions. -/
def variationalValue {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : ℝ → H₁ →L[ℝ] H₂) (i : ℕ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ V : Submodule ℝ H₁, Module.finrank ℝ V = i ∧
    ∀ g : H₁, g ∈ V → ‖g‖ = 1 → normLossQuotient T s g ≤ r }

end AnalyticConjugacy
