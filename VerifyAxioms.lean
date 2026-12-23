/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Axiom Verification Audit (`VerifyAxioms.lean`):
Prints exact kernel axiom dependencies for EVERY headline theorem across all 5 pillars,
all 10 non-vacuity/negative controls, and all 15 Palomar `Solution` theorems.
Every dependency MUST be strictly within `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

import MetaFrontier
import Solution

-- Pillar 1: Erdős #142 Meta-Barriers
#print axioms MetaFrontier.Erdos142MetaBarriers.fekete_subadditive_of_antitone_density
#print axioms MetaFrontier.Erdos142MetaBarriers.fekete_product_exponent_oscillation_barrier
#print axioms MetaFrontier.Erdos142MetaBarriers.fixed_exponent_constant_oscillation_barrier
#print axioms MetaFrontier.Erdos142MetaBarriers.faulhaber_power_sum_lower
#print axioms MetaFrontier.Erdos142MetaBarriers.unamortized_density_increment_rank_barrier
#print axioms MetaFrontier.Erdos142MetaBarriers.unamortized_sanders_rank_locked_at_sixth
#print axioms MetaFrontier.Erdos142MetaBarriers.killer_b_multiplicative_scale_collapse
#print axioms MetaFrontier.Erdos142MetaBarriers.amortized_rank_necessary_for_behrend_half
#print axioms MetaFrontier.Erdos142MetaBarriers.constructive_fekete_guerra_toninelli_criterion

-- Pillar 2: Spectral-Positivity-Free U^{2,2r} / U^{3,2r} Sifting & Yao Zhi Fractional Energy
#print axioms MetaFrontier.KelleyMekaU2r.nat_weighted_holder
#print axioms MetaFrontier.KelleyMekaU2r.u2r_eq_gowers_u2_at_r1
#print axioms MetaFrontier.KelleyMekaU2r.u2r_moment_monotonicity
#print axioms MetaFrontier.KelleyMekaU2r.leng_milicevic_u2r_3ap_sifting_all_r
#print axioms MetaFrontier.KelleyMekaU2r.u3r_eq_gowers_u3_at_r1
#print axioms MetaFrontier.KelleyMekaU2r.u3r_4ap_sifting_sharp_all_r
#print axioms MetaFrontier.KelleyMekaU2r.yao_zhi_weighted_collision_cs
#print axioms MetaFrontier.KelleyMekaU2r.fractional_energy_log_convexity_all_rationals
#print axioms MetaFrontier.KelleyMekaU2r.double_popular_sum_core_truncation

-- Pillar 3: Diagonal Mixed van der Waerden Boundary
#print axioms MetaFrontier.MixedVdW.kap_free_complement_bridge
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_upper_all_k
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_prime_exact
#print axioms MetaFrontier.MixedVdW.monotone_distinct_mod_classification
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_composite_upper
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_ceiling_iff_prime
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_shift_lower_all_k
#print axioms MetaFrontier.MixedVdW.diagonal_mixed_vdw_composite_jump_k10
#print axioms MetaFrontier.MixedVdW.exact_W2_eq_3
#print axioms MetaFrontier.MixedVdW.exact_W3_eq_7
#print axioms MetaFrontier.MixedVdW.exact_W4_eq_12
#print axioms MetaFrontier.MixedVdW.exact_W5_eq_21
#print axioms MetaFrontier.MixedVdW.exact_W6_eq_28

-- Pillar 4: Additive Flag Algebras, Ramsey Multiplicity & FlagPSDCert
#print axioms MetaFrontier.AdditiveFlags.exact_2color_3ap_commonality_all_odd
#print axioms MetaFrontier.AdditiveFlags.two_color_3ap_commonality_nat
#print axioms MetaFrontier.AdditiveFlags.dense_single_set_3ap_lower
#print axioms MetaFrontier.AdditiveFlags.exact_2color_schur_commonality_all_N
#print axioms MetaFrontier.AdditiveFlags.exact_2color_4ap_flag_identity
#print axioms MetaFrontier.AdditiveFlags.ap3Count_periodic_lift
#print axioms MetaFrontier.AdditiveFlags.ap4Count_periodic_lift
#print axioms MetaFrontier.AdditiveFlags.wolf_4ap_noncommonality_all_M
#print axioms MetaFrontier.AdditiveFlags.exact_3color_3ap_mono_rainbow_sos_identity
#print axioms MetaFrontier.AdditiveFlags.three_color_3ap_noncommonality_all_M
#print axioms MetaFrontier.AdditiveFlags.flag_sos_nonneg
#print axioms MetaFrontier.AdditiveFlags.flag_psd_dual_lower_bound
#print axioms MetaFrontier.AdditiveFlags.flag_cert_2color_3ap_goodman
#print axioms MetaFrontier.AdditiveFlags.flag_cert_3color_3ap_rainbow_bound

-- Pillar 5: Odd-k=5 Quartic-Norm Variety & Rudin Squares-in-AP Energy
#print axioms MetaFrontier.OddKAndRudin.quarticNorm_anisotropic
#print axioms MetaFrontier.OddKAndRudin.trilinear_base_count_exact
#print axioms MetaFrontier.OddKAndRudin.trilinearRec_closed_form
#print axioms MetaFrontier.OddKAndRudin.cardA5_closed_form
#print axioms MetaFrontier.OddKAndRudin.count_prodList_all_le
#print axioms MetaFrontier.OddKAndRudin.deg5AP_single_coord_le
#print axioms MetaFrontier.OddKAndRudin.degU2_single_coord_le
#print axioms MetaFrontier.OddKAndRudin.a5_5ap_forces_du_zero
#print axioms MetaFrontier.OddKAndRudin.a5_alpha8_product_scaling
#print axioms MetaFrontier.OddKAndRudin.a5_asymptotic_beats_alpha5_at_p5
#print axioms MetaFrontier.OddKAndRudin.a5_p5_m1_exact_oracle
#print axioms MetaFrontier.OddKAndRudin.rudin_energy_to_cardinality_bridge
#print axioms MetaFrontier.OddKAndRudin.squares_diff_divisor_bound
#print axioms MetaFrontier.OddKAndRudin.squares_ap_energy_divisor_bound
#print axioms MetaFrontier.OddKAndRudin.rudin_small_length_witnesses

-- Non-Vacuity Witnesses & Adversarial Negative Controls (10 controls)
#print axioms MetaFrontier.Controls.control_p1_fekete_oscillation_nonvacuity
#print axioms MetaFrontier.Controls.control_p1_unamortized_rank_blocks_behrend
#print axioms MetaFrontier.Controls.control_p2_u2r_u3r_sifting_nonvacuity
#print axioms MetaFrontier.Controls.control_p2_even_modulus_3ap_obstruction
#print axioms MetaFrontier.Controls.control_p3_vdw_prime_vs_composite_nonvacuity
#print axioms MetaFrontier.Controls.control_p3_prime_ceiling_fails_composite
#print axioms MetaFrontier.Controls.control_p4_2color_vs_3color_separation_z19
#print axioms MetaFrontier.Controls.control_p4_schur_holds_at_even_N2_while_3ap_fails
#print axioms MetaFrontier.Controls.control_p5_quartic_norm_fails_p3mod4
#print axioms MetaFrontier.Controls.control_p5_rudin_nonvacuity_and_s0_counterexample

-- Palomar Solution Discharges (15 specs)
#print axioms Solution.solve_fekete_exponent_and_constant_oscillation
#print axioms Solution.solve_unamortized_rank_wall_and_amortization
#print axioms Solution.solve_constructive_fekete_guerra_toninelli
#print axioms Solution.solve_leng_milicevic_u2r_3ap_sifting
#print axioms Solution.solve_higher_order_u3r_4ap_sifting
#print axioms Solution.solve_yao_zhi_fractional_energy_and_popular_core
#print axioms Solution.solve_diagonal_mixed_vdw_ceiling_iff_prime
#print axioms Solution.solve_diagonal_mixed_vdw_shift2_lower
#print axioms Solution.solve_diagonal_mixed_vdw_exact_w2_to_6_and_k10_jump
#print axioms Solution.solve_exact_2color_3ap_schur_and_4ap_flag_identities
#print axioms Solution.solve_infinite_4ap_and_3color_3ap_noncommonality
#print axioms Solution.solve_flag_psd_soundness_and_3color_mono_rainbow_sos
#print axioms Solution.solve_quartic_norm_anisotropy_and_card_a5
#print axioms Solution.solve_oddk5_degenerate_loci_and_alpha8_oracle
#print axioms Solution.solve_rudin_squares_ap_energy_divisor_bottleneck
