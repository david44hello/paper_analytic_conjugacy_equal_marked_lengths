-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy

/-!
# Public dependency check for AnalyticConjugacy

Checks the type and dependencies of all headline statements and core
analytical theorems in version 1 of the paper.
-/

#check @AnalyticConjugacy.Paper.theorem_A_mainanalytic
#print axioms AnalyticConjugacy.Paper.theorem_A_mainanalytic

#check @AnalyticConjugacy.Paper.theorem_A_positive_measure_flatness_1D
#print axioms AnalyticConjugacy.Paper.theorem_A_positive_measure_flatness_1D

#check @AnalyticConjugacy.Paper.theorem_B_mainaverages_variational
#print axioms AnalyticConjugacy.Paper.theorem_B_mainaverages_variational

#check @AnalyticConjugacy.Paper.theorem_B_mainaverages_zeronorm
#print axioms AnalyticConjugacy.Paper.theorem_B_mainaverages_zeronorm

#check @AnalyticConjugacy.Paper.theorem_C_mainorder
#print axioms AnalyticConjugacy.Paper.theorem_C_mainorder

#check @AnalyticConjugacy.Paper.theorem_D_mainaway
#print axioms AnalyticConjugacy.Paper.theorem_D_mainaway

#check @AnalyticConjugacy.Paper.theorem_E_mainpairing
#print axioms AnalyticConjugacy.Paper.theorem_E_mainpairing

#check @AnalyticConjugacy.Paper.theorem_F_maintrace
#print axioms AnalyticConjugacy.Paper.theorem_F_maintrace

#check @AnalyticConjugacy.Paper.theorem_G_mainlaplace
#print axioms AnalyticConjugacy.Paper.theorem_G_mainlaplace

#check @AnalyticConjugacy.Paper.theorem_G_mainlaplace_isometry_upper
#print axioms AnalyticConjugacy.Paper.theorem_G_mainlaplace_isometry_upper

#check @AnalyticConjugacy.Pairing.polynomial_pairing_bootstrap
#print axioms AnalyticConjugacy.Pairing.polynomial_pairing_bootstrap

#check @AnalyticConjugacy.Pairing.two_shift_sublevel_measure
#print axioms AnalyticConjugacy.Pairing.two_shift_sublevel_measure

#check @AnalyticConjugacy.Pairing.two_shift_integral_lower_bound
#print axioms AnalyticConjugacy.Pairing.two_shift_integral_lower_bound

#check @AnalyticConjugacy.Pairing.bounded_integral_superlevel_mass
#print axioms AnalyticConjugacy.Pairing.bounded_integral_superlevel_mass

#check @AnalyticConjugacy.Pairing.graphInvolution_sq
#print axioms AnalyticConjugacy.Pairing.graphInvolution_sq

#check @AnalyticConjugacy.Pairing.alternating_shift_sum
#print axioms AnalyticConjugacy.Pairing.alternating_shift_sum

#check @AnalyticConjugacy.SpectralTrace.sectionGain_reciprocal_integrable
#print axioms AnalyticConjugacy.SpectralTrace.sectionGain_reciprocal_integrable

#check @AnalyticConjugacy.SpectralTrace.movingEdge_reciprocal_integrable
#print axioms AnalyticConjugacy.SpectralTrace.movingEdge_reciprocal_integrable

#check @AnalyticConjugacy.SpectralTrace.exceptional_shift_measure
#print axioms AnalyticConjugacy.SpectralTrace.exceptional_shift_measure

#check @AnalyticConjugacy.SpectralTrace.reciprocalTrace_ae_pos_and_Lq
#print axioms AnalyticConjugacy.SpectralTrace.reciprocalTrace_ae_pos_and_Lq

#check @AnalyticConjugacy.SpectralTrace.firstMomentRicci_curvature_range_ineq
#print axioms AnalyticConjugacy.SpectralTrace.firstMomentRicci_curvature_range_ineq

#check @AnalyticConjugacy.Laplace.basesquare_lower_from_heat
#print axioms AnalyticConjugacy.Laplace.basesquare_lower_from_heat

#check @AnalyticConjugacy.Laplace.basesquare_isometry_upper
#print axioms AnalyticConjugacy.Laplace.basesquare_isometry_upper

#check @AnalyticConjugacy.BaseAverages.reversal_lower_bound
#print axioms AnalyticConjugacy.BaseAverages.reversal_lower_bound

#check @AnalyticConjugacy.BaseAverages.alternating_product_sobolev_decay
#print axioms AnalyticConjugacy.BaseAverages.alternating_product_sobolev_decay

#check @AnalyticConjugacy.CollapseOrder.flat_point_log_limit
#print axioms AnalyticConjugacy.CollapseOrder.flat_point_log_limit

#check @AnalyticConjugacy.CollapseOrder.no_flat_point_exponent_gap
#print axioms AnalyticConjugacy.CollapseOrder.no_flat_point_exponent_gap

#check @AnalyticConjugacy.AnalyticFocal.focalSpread_flat_iff_traceFree_flat
#print axioms AnalyticConjugacy.AnalyticFocal.focalSpread_flat_iff_traceFree_flat
