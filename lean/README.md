<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron.**

Partial formalization: all seven main theorems (Theorems A–G) are proved conditionally on explicit typed hypotheses (including steps of this paper's own proof and cited literature results, listed below; zero custom axioms, using Lean's three standard axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | all Lean files compile cleanly with zero `sorry` and zero custom axioms | passed |
| nanoda | an independent proof checker, run on the exported proofs | passed |
| con-ron | a second independent proof checker, run on the exported proofs | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_analytic_conjugacy_equal_marked_lengths/
<!-- LIVE-LINKS-END -->

# Analytic conjugacy and equal marked lengths

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_analytic_conjugacy_equal_marked_lengths).

Lean source link (when available): https://github.com/david44hello/paper_analytic_conjugacy_equal_marked_lengths/tree/main/lean

**Partial formalization (Lean 4 `v4.37.1`).** All Lean files build cleanly with zero `sorry`, zero custom `axiom` declarations, and depend only on Lean's three standard axioms. Theorem numbers and labels refer to version 1 of the paper (218 pages, 7 main theorems A–G and 106 numbered theorem and corollary environments).

No unconditional proof of the manuscript's differential-geometric main theorems is claimed here. External literature theorems, companion-paper results, and unformalized geometric or PDE steps of this paper's own proof enter strictly as explicit typed hypotheses in `AnalyticConjugacy/Paper/Statements.lean` (never as custom `axiom` declarations). All steps of this paper's own proof that remain assumed in the main theorems, together with all unformalized geometric and PDE bridges and unformalized secondary results, are listed explicitly below and in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) and [`WHAT_TO_READ.md`](WHAT_TO_READ.md).

## Main results formalized (conditional on explicit geometric, PDE, and companion-paper bridges)

* **Theorem A (`mainanalytic`, backed by `flatcoincidence` and `analyticbundle`):** `AnalyticConjugacy.Paper.theorem_A_mainanalytic` proves the sharp two-sided equivalence between infinite-order agreement of the focal spread and infinite-order vanishing of the trace-free Hilbert–Schmidt norm (`AnalyticFocal.focalSpread_flat_iff_traceFree_flat`, via `(1/2) (focalSpread τ)² ≤ traceFreeSq τ ≤ d (focalSpread τ)²`), and derives the single-vector and positive-measure rigidity criteria conditionally on the normal-coordinate jet propagation and positive-measure flatness bridges. `theorem_A_positive_measure_flatness_1D` unconditionally proves the 1D positive-measure cluster-point Taylor flatness core (`AnalyticFocal.exists_clusterPt_of_volume_pos`, `vanishesToInfiniteOrder_of_clusterPt`).
* **Theorem B (`mainaverages`, backed by `averagevariation` and `zeronorm`):** `AnalyticConjugacy.Paper.theorem_B_mainaverages_variational` proves the exact Courant–Fischer index-1 norm identity `b₁(s) = (1 - ‖T_s‖²) / s²` (`BaseAverages.index_one_variational_identity`), accompanied by the Pythagorean conditional-variance loss (`pythagorean_norm_loss`), the Hilbert-space reversal lower bound (`reversal_lower_bound`), and subspace monotonicity (`variationalValue_mono`), and states the variational limit and marked-isometry characterization conditionally on the `L²` compactness and common-eigenfunction collapse bridges. `theorem_B_mainaverages_zeronorm` proves uniform contraction on every compact shift interval `[-T, T]` (`BaseAverages.uniform_contraction_on_compact_shifts`) conditionally on the shift-zero linear-isometry equivalence and away-from-zero contraction.
* **Theorem C (`mainorder`, backed by `zeroorder`, `medianorder`, and `sharpsmooth`):** `AnalyticConjugacy.Paper.theorem_C_mainorder` proves the exact flat-point logarithmic limit `log(1 - t(s)²) / log|s| → 2` (`CollapseOrder.flat_point_log_limit`) and the scaling equivalence `1 - t(s)² ≍ |s|^(2 - 2/l) ↔ b₁(s) ≍ |s|^(-2/l)` (`norm_loss_comparable_iff_variational`), accompanied by the no-flat-point Sobolev–Poincaré interpolation exponent gap (`no_flat_point_exponent_gap`) and local bump weighted-energy scaling (`local_bump_weighted_energy_scaling`), conditionally on the weighted-energy comparison and real-analytic identity bridges.
* **Theorem D (`mainaway`, backed by `baseaverage`):** `AnalyticConjugacy.Paper.theorem_D_mainaway` proves strict uniform `L²` contraction `ρ = (1 - δ)^(1 / (2 m)) < 1` from an iterated `L²` gap (`BaseAverages.contraction_of_iterated_gap`) and exponential Sobolev decay `N k (K_j x) ≤ C_k ρ^j N 0 x` for arbitrarily long alternating products (`alternating_product_sobolev_decay`), conditionally on the geometric iterated transition minorization and single-step Sobolev smoothing inputs.
* **Theorem E (`mainpairing`, backed by `polynomialpairing`, `singleperiod`, `twoshiftcost`, and `addshifts`):** `AnalyticConjugacy.Paper.theorem_E_mainpairing` proves the all-shift lower bound `J(s) ≥ c e^(-C |s|) D^(1 + P)` (`Pairing.all_shift_pairing_lower_bound`) and the two-shift sublevel measure bound `O(e^(C T) √ε)` (`two_shift_sublevel_measure`), accompanied by the block graph-involution and orthogonal-projection algebra (`graphInvolution_transpose`, `graphInvolution_sq`, `graphProjection_isOrthogonalProjection`, `graphInvolution_apply_graph`), the complete multi-scale dyadic bootstrap contradiction (`dyadic_geometric_growth`, `polynomial_pairing_bootstrap`, `pairing_zero_of_orbit_integral`), the `|E|³ D` integral lower bound (`two_shift_integral_lower_bound`), the probability-space sampling mass bound (`bounded_integral_superlevel_mass`), and the iterative odd-sum shift bound (`alternating_shift_sum`), conditionally on the geometric differential-flow discard bounds, period commutator ODE, and two-shift pair inequality.
* **Theorem F (`maintrace`, backed by `edgesupport`, `movingedge`, `sectiongain`, and `reciprocaltrace`):** `AnalyticConjugacy.Paper.theorem_F_maintrace` proves the exact critical integrability exponent `4 / (11 d + 1)` (`SpectralTrace.sectionGain_exponent_eq`, strictly improving `movingEdge_lt_mainTraceExponent`), section volume gain (`section_volume_gain`), edge-to-weight domination (`edge_add_weight_le_rpow`), exceptional-shift measure bound `C' a (1 + |log a|)` (`exceptional_shift_measure`), and full dyadic shell Hölder integrability `∫_{-L}^L P_s(0)^(-q) ds < ∞` for every `0 < q < 4 / (11 d + 1)` (`sectionGain_reciprocal_integrable`, `movingEdge_reciprocal_integrable`), together with a.e. positivity and `L^q` integrability from truncated reciprocal bounds (`reciprocalTrace_ae_pos_and_Lq`) and the `k² ≤ 3` curvature-range polynomial inequality (`firstMomentRicci_curvature_range_ineq`), conditionally on the geometric trace lower bound and vanishing outside `[-L, L]`.
* **Theorem G (`mainlaplace`, backed by `basesquare` and `squareupper`):** `AnalyticConjugacy.Paper.theorem_G_mainlaplace` proves the sharp heat-to-square Tauberian cutoff deriving `E_s(R) ≥ c₂ V_Y D R log R` (`Laplace.heat_tail_le_exp_half_doubling`, `basesquare_lower_from_heat`) conditionally on the unfolded Cheeger–Yau pair lower bound and Li–Yau doubling; `theorem_G_mainlaplace_isometry_upper` proves the marked-isometry `O(R)` bound (`basesquare_isometry_upper`) conditionally on the immersion trace inequality and Cauchy–Schwarz; and `Laplace.dyadic_focal_band_regimes` proves the `O(R) / R log R / O(R^q)` dyadic summation regimes.

## Guide, witnesses, and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the module guide, open bridges, and compiled non-vacuous witnesses (`AnalyticConjugacy/Witnesses.lean`), and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the line-by-line mapping of all 7 main theorems and all 106 numbered theorem and corollary environments.

## How to verify

Lean 4 and Mathlib are pinned to `v4.37.1` (`lean-toolchain` and `lake-manifest.json`). From this directory:

```bash
lake build
lake env lean PrintAxioms.lean
```

Expected output: `Build completed successfully` followed by `#check` and `#print axioms` output for all 28 declarations in `PrintAxioms.lean`, each depending only on Lean's three standard axioms.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](../LICENSE).
