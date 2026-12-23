# Erdős #142 Structural Meta-Barriers, Spectral-Positivity-Free $U^{2,2r}/U^{3,2r}$ Sifting, Diagonal Mixed van der Waerden Primality Boundaries, Additive Flag-SOS Multiplicity Disproofs, Odd-$k=5$ Quartic-Norm Uniformity Separation, and Rudin Squares-in-AP Energy

**Author:** Alexander Stephen Donahue (ORCID: [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Archive Status:** Registered in [`0thernes/0thernes-research-archive`](https://github.com/0thernes/0thernes-research-archive)  
**Toolchain:** Zero-Mathlib Lean `v4.36.0` (`autoImplicit = false`, `warningAsError = true`)  
**Status:** Not peer reviewed. Erdős Problem #142 ($10,000), Rudin's Conjecture, quasipolynomial $r_4(N)$, and optimal 4-AP / 3-color 3-AP multiplicity constants remain **OPEN WORLDWIDE**.

---

## Five Sovereign Pillars (`P1–P5`)

> **Attribution to Prior Sovereign Archive Entries:** Earlier archive entries `0TH-2026-092` (`R281`: quartic-norm $N_4$ anisotropy and 4-point $\alpha^6$ variety) and `0TH-2026-098` (`R317–R321`: parallel Fekete/rank-loss barriers, $B_5(p,m)$ all-5-pattern $\alpha^8$ variety, Goodman 3-AP/Schur flag identities, prime $W(p)=p(p-1)+1$ and $W(4), W(6)$) address related foundational motifs. This repository credits those baselines explicitly and proves strictly new, distinct results across all five pillars, highlighted below.

1. **Pillar 1 (`NEW_THEOREM`) — `MetaFrontier/Erdos142MetaBarriers.lean` (50 theorems):**
   - **Fekete-Product Exponent-Oscillation Barrier (`fekete_product_exponent_oscillation_barrier`):** Explicit monotone, Fekete-subadditive, product-supermultiplicative deficiency function oscillating infinitely often across the entire gap $[1/6, 1/2]$ (hitting Behrend's $1/2$ ceiling and Raghavan's $1/6$ floor).
   - **Fixed-Exponent Constant-Oscillation Barrier (`fixed_exponent_constant_oscillation_barrier`):** Fixed-exponent $1/2$ subadditive barrier oscillating infinitely often between constants $4/5$ and $1$.
   - **Faulhaber Unamortized Density-Increment Rank Wall (`unamortized_density_increment_rank_barrier`, `unamortized_sanders_rank_locked_at_sixth`, `amortized_rank_necessary_for_behrend_half`, `killer_b_multiplicative_scale_collapse`):** Proves unamortized rank-4 Sanders iterations lock at $c L_0^6 \le 6 D_0$ (exponent $1/6$), whereas reaching Behrend's $1/2$ requires amortized rank $O(L_0)$.
   - **Constructive Fekete / Guerra–Toninelli Convergence Rate (`constructive_fekete_guerra_toninelli_criterion`):** Explicit finite-scale quantitative convergence with zero limits or real numbers.

2. **Pillar 2 (`KNOWN_RESULT_FORMALIZED` + `NEW_THEOREM`) — `MetaFrontier/KelleyMekaU2rAndFractionalEnergy.lean` (21 theorems):**
   - **Leng–Milićević (`arXiv:2612.23392`) Spectral-Positivity-Free `U^{2,2r}` 3-AP Sifting (`leng_milicevic_u2r_3ap_sifting_all_r`):** Exact identity `u2rMoment N 1 f = gowersU2 N f`, all-$r$ moment monotonicity, and zero-Fourier physical-space 3-AP sifting for every odd $\mathbb{Z}/N\mathbb{Z}$ and every $r \ge 1$.
   - **NEW Higher-Order `U^{3,2r}` Weighted-Fiber 4-AP Sifting (`u3r_eq_gowers_u3_at_r1`, `u3r_4ap_sifting_sharp_all_r`):** Zero-division `nat_weighted_holder` proving $\|T_4(f,1_B,1_C,1_D)\|^{8r} \le |D|^{4r} |B|^{2r} |C|^{8r-2} \mathrm{u3rMoment}(N,r,f)$ over every $\mathbb{Z}/N\mathbb{Z}$ with $\gcd(6,N)=1$.
   - **Yao Zhi (`arXiv:2612.25515`) Fractional-Energy & Popular-Sum Truncation (`yao_zhi_weighted_collision_cs`, `fractional_energy_log_convexity_all_rationals`, `double_popular_sum_core_truncation`):** Choice-free exact rational $E_{2+\theta}$ log-convexity and popular-sum core truncation over all $\mathbb{Z}/N\mathbb{Z}$.

3. **Pillar 3 (`NEW_THEOREM` + `KNOWN_RESULT_FORMALIZED` + `REFUTATION`) — `MetaFrontier/MixedVanDerWaerdenBoundary.lean` (44 theorems):**
   - **Exact `r_k` Complement Bridge (`kap_free_complement_bridge`)** and universal upper bound $W(k) \le k(k-1)+1$ (`diagonal_mixed_vdw_upper_all_k`, using only steps $d \in \{1, k\}$) + all-prime exact formula $W(p) = p(p-1)+1$ (`diagonal_mixed_vdw_prime_exact`).
   - **NEW Exact Primality Characterization (`diagonal_mixed_vdw_ceiling_iff_prime`):** Proves $W(k) = k(k-1)+1 \iff \mathrm{IsPrime}(k)$ for every $k \ge 2$ via a novel Monotone-Jump Classification Lemma showing $W(k) \le k(k-1)$ for EVERY composite $k \ge 4$.
   - **NEW Universal Shift-2 Composite Lower Bound (`diagonal_mixed_vdw_shift_lower_all_k`):** For every prime $p$ and every $k \ge p+1$, $W(k) \ge (k-1)p + 3$ (immediately pinning $W(4) = 12$ without search!).
   - **NEW Composite-Gap Jump Disproof at $k = 10$ (`diagonal_mixed_vdw_composite_jump_k10`):** Witness `[10, 19, 24, 29, 38, 46, 47, 51, 60]` on $[1, 68]$ proves $W(10) \ge 69 > 66 = 9\cdot 7 + 3$, plus pure-kernel exact $W(2..6) = 3, 7, 12, 21, 28$ (0 `native_decide`).

4. **Pillar 4 (`NEW_THEOREM` + `KNOWN_RESULT_FORMALIZED` + `REFUTATION`) — `MetaFrontier/AdditiveFlagAlgebrasAndMultiplicity.lean` (27 theorems):**
   - **Exact 2-Color Flag Identities:** 3-AP commonality over every odd $\mathbb{Z}/N\mathbb{Z}$ + dense single-set bound $M_3(A) \ge |A|(2|A|-N)$, Schur commonality over EVERY $\mathbb{Z}/N\mathbb{Z}$, and 4-AP flag identity over every $\gcd(6, N) = 1$.
   - **NEW All-$M$ Infinite Periodic-Lift Disproofs (`wolf_4ap_noncommonality_all_M`, `three_color_3ap_noncommonality_all_M`):** Universal lift $M_k(BM,A) = M^2 M_k(B,A)$ proving exact 2-color 4-AP non-commonality $1/11 < 1/8$ on $\mathbb{Z}/(11M)\mathbb{Z}$ ($\forall M \ge 1$) and 2-vs-3-color 3-AP phase transition $25/361 < 1/9$ on $\mathbb{Z}/(19M)\mathbb{Z}$ ($\forall M \ge 1$).
   - **NEW Exact 3-Color Monochromatic–Rainbow SOS Law (`exact_3color_3ap_mono_rainbow_sos_identity`):** $2 M_3^{\mathrm{mono}} = R_3^{\mathrm{rainbow}} + (|C_0|-|C_1|)^2 + (|C_1|-|C_2|)^2 + (|C_2|-|C_0|)^2$ for every odd $N$, plus reusable zero-Mathlib `FlagPSDCert` rational SOS verifier (`flag_sos_nonneg`, `flag_psd_dual_lower_bound`, `flag_cert_2color_3ap_goodman`, `flag_cert_3color_3ap_rainbow_bound`).

5. **Pillar 5 (`NEW_THEOREM` + `KNOWN_RESULT_FORMALIZED`) — `MetaFrontier/OddKGowersAndRudinSquaresEnergy.lean` (24 theorems):**
   - **NEW Odd-$k=5$ Anisotropic Quartic-Norm Variety $A_5(p, m) \subset \mathbb{F}_p^{3m+4}$ ($p \equiv 1 \pmod 4$):** All-prime quartic-norm anisotropy (`quarticNorm_anisotropic`), exact closed form $|A_5(p, m)| = p^{3m+3} - (p^3 - 1) p^m (2p - 1)^m$ (`cardA5_closed_form`), 4th-difference $d_u = 0$ collapse, exact single-coordinate degenerate 5-AP ($\le 2p^3$) and $U^2$-energy ($\le 2p^5$) bounds, exponential $B^m$ product-locus lifting, $t$-fold $\alpha^8$ scaling, $>50\times$ asymptotic crossover at $(p=5, m=12)$, and pure-kernel exact oracle at $(p=5, m=1)$ (`|A₅| = 10,045`, `#5AP = 11,785`, $>18\times$ below random).
   - **Cushman–Glidewell (`arXiv:2612.27034`) Rudin Squares-in-AP Energy Kernel:** Exact Cauchy–Schwarz bridge $|S|^4 \le (2N-1) E(S)$, exact difference-of-squares divisor bound $r_{A^2-A^2}(s) \le \tau(s)$, energy-divisor bottleneck $E(A^2) \le (M+1)|A|^2 \implies |A|^2 \le (2N-1)(M+1)$, and Rudin witnesses on $1+24\cdot[0,8)$ ($Q(3) \ge 3$, $Q(6) \ge 4$, $Q(8) \ge 5$, $E = 57$).

---

## Verification & Metrics Summary

- **Lean 4.36.0 Codebase:** 12 files · 9,008 lines · **264 theorems** · 405 declarations · 0 `sorry` · 0 `admit` · 0 `native_decide` · 0 custom axioms · 0 Mathlib · `autoImplicit = false` · `warningAsError = true`.
- **Palomar Comparator Interface:** 15 `Challenge` specifications (`Challenge.lean`) discharged in `Solution.lean` (`comparator.json`), plus 10 non-vacuity and adversarial negative controls (`MetaFrontier/NonVacuityAndControls.lean`).
- **Independent Kernel Replay:** `lake env leanchecker --fresh MetaFrontier` and `lake env leanchecker --fresh Solution` both pass.
- **Independent Python Oracle:** `scripts/verify_meta_frontier.py --tamper-test` passes AST zero-float / zero-`ast.Div` self-audit, 385 exact integer/`Fraction` checks across all 5 pillars, and live Lean kernel tamper rejection.
- **Monograph & arXiv Package:** Compiled AMS-LaTeX monograph in `dist/Donahue_2026_metabarriers_u2r_vdw_flags_and_ramsey_multiplicity.pdf` and clean-room `dist/arxiv_submission.tar.gz`.

---

## Verbatim Kernel Axiom Audit (`VerifyAxioms.lean`)

All 85 audited declarations (60 headline theorems + 10 controls + 15 Palomar solutions)
depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`
(35 strictly choice-free, 5 zero-axiom):

<!-- VERIFY_AXIOMS_START -->
```text
'MetaFrontier.Erdos142MetaBarriers.fekete_subadditive_of_antitone_density' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.fekete_product_exponent_oscillation_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.fixed_exponent_constant_oscillation_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.faulhaber_power_sum_lower' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.unamortized_density_increment_rank_barrier' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.unamortized_sanders_rank_locked_at_sixth' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.killer_b_multiplicative_scale_collapse' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.amortized_rank_necessary_for_behrend_half' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Erdos142MetaBarriers.constructive_fekete_guerra_toninelli_criterion' depends on axioms: [propext,
 Quot.sound]
'MetaFrontier.KelleyMekaU2r.nat_weighted_holder' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.u2r_eq_gowers_u2_at_r1' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.u2r_moment_monotonicity' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.leng_milicevic_u2r_3ap_sifting_all_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.KelleyMekaU2r.u3r_eq_gowers_u3_at_r1' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.u3r_4ap_sifting_sharp_all_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.KelleyMekaU2r.yao_zhi_weighted_collision_cs' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.fractional_energy_log_convexity_all_rationals' depends on axioms: [propext, Quot.sound]
'MetaFrontier.KelleyMekaU2r.double_popular_sum_core_truncation' depends on axioms: [propext, Quot.sound]
'MetaFrontier.MixedVdW.kap_free_complement_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_upper_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_prime_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.monotone_distinct_mod_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_composite_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_ceiling_iff_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_shift_lower_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.diagonal_mixed_vdw_composite_jump_k10' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.exact_W2_eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.exact_W3_eq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.exact_W4_eq_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.exact_W5_eq_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.MixedVdW.exact_W6_eq_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.AdditiveFlags.exact_2color_3ap_commonality_all_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.AdditiveFlags.two_color_3ap_commonality_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.AdditiveFlags.dense_single_set_3ap_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.AdditiveFlags.exact_2color_schur_commonality_all_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.AdditiveFlags.exact_2color_4ap_flag_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.AdditiveFlags.ap3Count_periodic_lift' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.ap4Count_periodic_lift' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.wolf_4ap_noncommonality_all_M' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.exact_3color_3ap_mono_rainbow_sos_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.AdditiveFlags.three_color_3ap_noncommonality_all_M' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.flag_sos_nonneg' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.flag_psd_dual_lower_bound' depends on axioms: [propext, Quot.sound]
'MetaFrontier.AdditiveFlags.flag_cert_2color_3ap_goodman' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.AdditiveFlags.flag_cert_3color_3ap_rainbow_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.OddKAndRudin.quarticNorm_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.trilinear_base_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.trilinearRec_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.cardA5_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.count_prodList_all_le' depends on axioms: [propext]
'MetaFrontier.OddKAndRudin.deg5AP_single_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.degU2_single_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.a5_5ap_forces_du_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.a5_alpha8_product_scaling' depends on axioms: [propext]
'MetaFrontier.OddKAndRudin.a5_asymptotic_beats_alpha5_at_p5' does not depend on any axioms
'MetaFrontier.OddKAndRudin.a5_p5_m1_exact_oracle' depends on axioms: [propext]
'MetaFrontier.OddKAndRudin.rudin_energy_to_cardinality_bridge' depends on axioms: [propext, Quot.sound]
'MetaFrontier.OddKAndRudin.squares_diff_divisor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.squares_ap_energy_divisor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.OddKAndRudin.rudin_small_length_witnesses' does not depend on any axioms
'MetaFrontier.Controls.control_p1_fekete_oscillation_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Controls.control_p1_unamortized_rank_blocks_behrend' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Controls.control_p2_u2r_u3r_sifting_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'MetaFrontier.Controls.control_p2_even_modulus_3ap_obstruction' does not depend on any axioms
'MetaFrontier.Controls.control_p3_vdw_prime_vs_composite_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Controls.control_p3_prime_ceiling_fails_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Controls.control_p4_2color_vs_3color_separation_z19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MetaFrontier.Controls.control_p4_schur_holds_at_even_N2_while_3ap_fails' does not depend on any axioms
'MetaFrontier.Controls.control_p5_quartic_norm_fails_p3mod4' depends on axioms: [propext, Quot.sound]
'MetaFrontier.Controls.control_p5_rudin_nonvacuity_and_s0_counterexample' does not depend on any axioms
'Solution.solve_fekete_exponent_and_constant_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_unamortized_rank_wall_and_amortization' depends on axioms: [propext, Quot.sound]
'Solution.solve_constructive_fekete_guerra_toninelli' depends on axioms: [propext, Quot.sound]
'Solution.solve_leng_milicevic_u2r_3ap_sifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_higher_order_u3r_4ap_sifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_yao_zhi_fractional_energy_and_popular_core' depends on axioms: [propext, Quot.sound]
'Solution.solve_diagonal_mixed_vdw_ceiling_iff_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_diagonal_mixed_vdw_shift2_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_diagonal_mixed_vdw_exact_w2_to_6_and_k10_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_exact_2color_3ap_schur_and_4ap_flag_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_infinite_4ap_and_3color_3ap_noncommonality' depends on axioms: [propext, Quot.sound]
'Solution.solve_flag_psd_soundness_and_3color_mono_rainbow_sos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_quartic_norm_anisotropy_and_card_a5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_oddk5_degenerate_loci_and_alpha8_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_rudin_squares_ap_energy_divisor_bottleneck' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- VERIFY_AXIOMS_END -->

---

## Licenses
- Code (`MetaFrontier/`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `scripts/`, `.github/`): **Apache-2.0** (`LICENSE`).
- Monograph, PDFs, and documentation (`paper/`, `dist/`, `*.md`): **CC-BY-4.0** (`LICENSE-DOCS`).
