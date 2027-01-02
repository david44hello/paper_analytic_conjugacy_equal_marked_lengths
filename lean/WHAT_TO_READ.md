# What to read: Lean 4 formalization of *Equal Marked Lengths Force Analytically Conjugate Geodesic Flows on Closed Real Analytic Negatively Curved Manifolds*

Theorem numbers and labels refer to version 1 of the paper (218 pages, 7 main theorems A–G and 106 numbered theorem/corollary environments, Zenodo `25811427`, commit `7cf4abcbf0e23f721b57ff9921090e1ae02330ba`).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Proof architecture and proved modules

All Lean source files live under `AnalyticConjugacy/` (Lean 4 `v4.37.1` and Mathlib `v4.37.1`), compile with zero `sorry` and zero custom `axiom` declarations, and depend only on Lean's three standard axioms.

1. **`AnalyticConjugacy/Defs.lean`** — Shared definitions: `meanFocal`, `traceFreeSq`, `focalSpread`, `VanishesToInfiniteOrder`, `VanishesToOrder`, `ComparableAtZero`, `gramPlusOne`, `coGramPlusOne`, `cayleyTarget`, `graphInvolution`, `graphProjection`, `mainTraceExponent`, `movingEdgeExponent`, `laplaceCorrelationSum`, `heatCorrelationTrace`, `normLossQuotient`, and `variationalValue`.
2. **`AnalyticConjugacy/AnalyticFocal.lean`** (Theorem A / `mainanalytic`, `flatcoincidence`, `analyticbundle`) — Proves the sharp two-sided comparison `(1/2) (focalSpread τ)² ≤ traceFreeSq τ ≤ d (focalSpread τ)²`, the zero-spread equivalence `traceFreeSq τ = 0 ↔ ∀ i j, τ i = τ j`, the infinite-order equivalence `focalSpread_flat_iff_traceFree_flat`, the 1D cluster-point Taylor flatness theorem `vanishesToInfiniteOrder_of_clusterPt`, and existence of a cluster point in any positive-Lebesgue-measure subset of `ℝ` (`exists_clusterPt_of_volume_pos`).
3. **`AnalyticConjugacy/BaseAverages.lean`** (Theorems B & D / `mainaverages`, `averagevariation`, `zeronorm`, `mainaway`, `baseaverage`) — Proves the exact Pythagorean conditional-variance loss (`pythagorean_norm_loss`), the Hilbert-space reversal lower bound `‖U(2s)G - G‖² / (4s²) ≤ ‖(I - P) U_s G‖² / s²` (`reversal_lower_bound`), the Courant–Fischer index-1 norm identity `b₁(s) = (1 - ‖T_s‖²) / s²` (`index_one_variational_identity`), monotonicity `b_i(s) ≤ b_j(s)` (`variationalValue_mono`), global compact-interval contraction when shift-zero contraction holds (`uniform_contraction_on_compact_shifts`), iterated Doeblin contraction (`contraction_of_iterated_gap`), and exponential Sobolev decay of arbitrarily long alternating products (`alternating_product_sobolev_decay`).
4. **`AnalyticConjugacy/CollapseOrder.lean`** (Theorem C / `mainorder`, `zeroorder`, `medianorder`, `sharpsmooth`) — Proves the exact flat-point logarithmic limit `log(1 - t(s)²) / log|s| → 2` (`flat_point_log_limit`), the Sobolev–Poincaré interpolation exponent gap `δ² ≥ c a^(2 - 4θ/n)` (`no_flat_point_exponent_gap`), the exact comparability equivalence `1 - t(s)² ≍ |s|^(2 - 2/l) ↔ b₁(s) ≍ |s|^(-2/l)` (`norm_loss_comparable_iff_variational`), and the local bump weighted-energy scaling identity (`local_bump_weighted_energy_scaling`).
5. **`AnalyticConjugacy/PairingBootstrap.lean`** (Theorem E / `mainpairing`, `polynomialpairing`, `singleperiod`, `twoshiftcost`, `addshifts`) — Proves positive definiteness and invertibility of `I + Rᵀ R` and `I + R Rᵀ`, symmetry and involutivity `S(R)² = I` of the block graph involution (`graphInvolution_transpose`, `graphInvolution_sq`), orthogonal projection of `Π(R) = (1/2)(I - S(R))` (`graphProjection_isOrthogonalProjection`), eigenvalue `-1` on graph vectors `(u, -R u)` (`graphInvolution_apply_graph`), the complete multi-scale dyadic bootstrap contradiction yielding `W > c D^(1 + P₀)` (`dyadic_geometric_growth`, `polynomial_pairing_bootstrap`), the Cauchy–Schwarz step to `J_* > c' D^(1 + 2 P₀)` (`pairing_zero_of_orbit_integral`), the two-shift sublevel measure bound `volume {s ∈ [-T, T] : J(s) ≤ ε D} ≤ C_T √ε` (`two_shift_sublevel_measure`), the integral lower bound `∫_E J(s) ds ≥ c_T |E|³ D` (`two_shift_integral_lower_bound`), the probability-space flow-invariance sampling bound (`bounded_integral_superlevel_mass`), the all-shift exponential-in-`|s|` pairing lower bound (`all_shift_pairing_lower_bound`), and the iterative odd-sum shift inequality (`alternating_shift_sum`).
6. **`AnalyticConjugacy/SpectralTrace.lean`** (Theorem F / `maintrace`, `edgesupport`, `movingedge`, `sectiongain`, `reciprocaltrace`, `firstmomentricci`) — Proves exact exponent equality `1 / (m + 3(d - 1)/4) = 4 / (11 d + 1)` (`sectionGain_exponent_eq`) and strict improvement over `movingedge` (`movingEdge_lt_mainTraceExponent`), the section volume gain algebra (`section_volume_gain`), edge-to-weight domination `r + w ≤ C_γ w^γ` (`edge_add_weight_le_rpow`), the exceptional-shift measure bound `C' a (1 + |log a|)` (`exceptional_shift_measure`), dyadic shell Hölder integrability `∫_{-L}^L P(s)^(-q) ds < ∞` for every `0 < q < 4 / (11 d + 1)` (`sectionGain_reciprocal_integrable`) and its `movingedge` corollary (`movingEdge_reciprocal_integrable`), a.e. positivity and `L^q` (`0 < q < 1`) integrability from truncated reciprocal bounds (`reciprocalTrace_ae_pos_and_Lq`), and the explicit `k² ≤ 3` curvature-range inequality (`firstMomentRicci_curvature_range_ineq`).
7. **`AnalyticConjugacy/LaplaceCorrelations.lean`** (Theorem G / `mainlaplace`, `basesquare`, `squareupper`) — Proves the sharp heat-to-square Tauberian cutoff (`heat_tail_le_exp_half_doubling`, `basesquare_lower_from_heat`) deriving `E_s(R) ≥ c₂ V_Y D R log R` from the heat trace lower bound and Li–Yau doubling, the marked-isometry `O(R)` upper bound from immersion trace and Cauchy–Schwarz (`basesquare_isometry_upper`), and the dyadic focal-band summation regimes `O(R) / R log R / O(R^q)` (`dyadic_focal_band_regimes`).
8. **`AnalyticConjugacy/Paper/Statements.lean`** — Headline statements for all seven main theorems (`theorem_A_mainanalytic`, `theorem_A_positive_measure_flatness_1D`, `theorem_B_mainaverages_variational`, `theorem_B_mainaverages_zeronorm`, `theorem_C_mainorder`, `theorem_D_mainaway`, `theorem_E_mainpairing`, `theorem_F_maintrace`, `theorem_G_mainlaplace`, `theorem_G_mainlaplace_isometry_upper`).
9. **`AnalyticConjugacy/Witnesses.lean`** — Compiled non-vacuous witnesses instantiating every major hypothesis bundle on concrete non-degenerate mathematical objects.
10. **`PrintAxioms.lean`** — Public dependency audit printing the exact types and standard-axiom dependencies of all 28 headline and core declarations.

## 2. Open bridges vs. cited inputs

This is a **partial formalization** of version 1. No unconditional proof of the manuscript's differential-geometric main theorems is claimed. All external literature results, companion-paper theorems, and unformalized geometric/PDE steps of this paper's own proof enter strictly as explicit typed hypotheses in `AnalyticConjugacy/Paper/Statements.lean` (never as custom `axiom` declarations) and are itemized in `CLAIM_MAP.tsv`.

- **Cited literature and companion-paper inputs** (Section 4 of the manuscript):
  - D'Ambrosio (§5, Theorem 1.2) and Wu–Peng (§1.2, Theorem 1.1, Propositions 6.2 & 7.1, diameter bound §3, curvature inequality §8.1);
  - Companion papers by D. Goel cited as `[EE]`, `[XX]`, `[AB]`, `[Goel284]` (angular determinant excess, large projected fibres, two-step round-step density, spectral trace positivity, small-shift pairing bound, matched-geodesic energy inequality);
  - Classical geometric analysis and PDE sources: Ruiz (real-analytic curve selection), Łojasiewicz gradient inequality, Boutonnet / Furstenberg projective measure lemma, Gérard / Hörmander / Melrose microlocal defect measures, Golse–Lions–Perthame–Sentis velocity averaging, Cheeger–Yau and Li–Yau heat kernel bounds, Aronszajn unique continuation, Rellich–Kondrachov compactness.
- **Steps of this paper's own proof remaining unformalized as typed bridges in the main manifold theorems**:
  - Real-analyticity of the normalized conjugacy along contracting/expanding disks and Fourier-test integration by parts (`analyticbundle`);
  - Normal-coordinate jet identification and analytic continuation to a universal-cover isometry (`flatcoincidence`);
  - `L²` compactness, common-eigenfunction gradient collapse, and microlocal shift-zero covector transport (`averagevariation`, `zeronorm`);
  - Weighted-energy equivalence with `‖f - u‖² + ∫ (s² + A_X²) |∇u|²` and line-median root estimates (`medianorder`, `sharpsmooth`, `zeroorder`);
  - Flow-differential local bounds on small balls and discarded-triple marginal estimates (`smallflow`, `uniformlagpower`, `twoshiftcost` transport step, `singleperiod` commutator ODE step);
  - Transverse-section implicit-function-theorem patch construction and Busemann maximum loop argument (`edgesupport`, `movingedge`, `sectiongain`);
  - Unfolded Cheeger–Yau pair lower bound, Li–Yau parabolic differential inequality, and isometry immersion trace charts (`basesquare`);
  - Secondary numbered results in Parts I–IV marked `UNFORMALIZED` in `CLAIM_MAP.tsv`.

## 3. Compiled non-vacuous witnesses

`AnalyticConjugacy/Witnesses.lean` compiles concrete witnesses showing that the hypothesis bundles are non-vacuous and non-contradictory:
- `witness_graphInvolution` (`sampleR = diag(2, 1, 1/2) ≠ 1`),
- `witness_focalSpread` (`sampleFocal = (-1, 0, 2)` in dimension `d = 3`),
- `witness_clusterPt` (positive-measure interval `[0, 1]`),
- `witness_bootstrap_params` (explicit parameter tuple satisfying `C₀ ρ^γ = 1/4 ≤ 1/2`),
- `witness_two_shift_sublevel` (`J(s) = s²` on `[-1, 1]`),
- `witness_sectionGain_integrable` (`d = 3`, `q = 1/10 < 4/34`, `L = 1`, `w = P = 1`),
- `witness_variational_index_one` (contraction `(1/2) id` on `ℝ`, `b₁(1) = 3/4`),
- `witness_flat_log_limit` (`t(s) = √(max 0 (1 - s²/2))`),
- `witness_basesquare_upper` (explicit 2-mode sum on `{(0, 0), (1, 1)}`).

## 4. How to verify

From the `lean/` directory (with Lean 4 `v4.37.1` installed via `elan`):

```bash
lake build
lake env lean PrintAxioms.lean
```

Every declaration in `PrintAxioms.lean` prints only Lean's three standard axioms, and the exported proofs pass independent checking by `nanoda` (and `con-ron` if verified on the exported environment).
