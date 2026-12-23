# Statement Fidelity & Formal-to-Mathematical Mapping

**Repository:** `0thernes/erdos-142-metabarriers-u2r-vdw-flags-and-ramsey-multiplicity`  
**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)  
**Toolchain:** Zero-Mathlib Lean `v4.36.0` (`autoImplicit = false`, `warningAsError = true`)

This document maps every headline Lean declaration across all five pillars (`P1–P5`)
to its literal mathematical statement, scope, hypothesis audit, and non-vacuity/adversarial
controls in `MetaFrontier/NonVacuityAndControls.lean`.

---

## Pillar 1 — Erdős #142 Structural Meta-Barriers (`MetaFrontier/Erdos142MetaBarriers.lean`)

| Lean Declaration | Literal Mathematical Statement | Scope & Honest Boundary |
|---|---|---|
| `fekete_product_exponent_oscillation_barrier` | Constructs an explicit monotone, subadditive piecewise-linear `QRat` function $\Phi_{\mathrm{osc}}(t)$ with $\Phi_{\mathrm{osc}}(0) = 0$ whose multiplicative integer lift $\Phi_{\mathbb{Z}}(MN) \le \Phi_{\mathbb{Z}}(M) + \Phi_{\mathbb{Z}}(N)$ is product-supermultiplicative, satisfies $t^{1/6} \le \Phi_{\mathrm{osc}}(t) \le t^{1/2}$ for all $t$, yet hits $\Phi_{\mathrm{osc}}(t) = t^{1/2}$ infinitely often AND $\Phi_{\mathrm{osc}}(t) < 2 t^{1/6}$ infinitely often. | Unconditional meta-barrier proving that monotonicity + Fekete subadditivity + product-supermultiplicativity alone cannot pin a single scaling exponent in $[1/6, 1/2]$ (does NOT prove $r_3(N)$ oscillates). |
| `fixed_exponent_constant_oscillation_barrier` | Constructs an explicit monotone, subadditive `QRat` function $\Psi_{\mathrm{const}}(t)$ locked to exponent $1/2$ ($\frac{4}{5}\sqrt{t} \le \Psi_{\mathrm{const}}(t) \le \sqrt{t}$) that oscillates infinitely often between $\Psi_{\mathrm{const}}(16^m) = \sqrt{16^m}$ and $\Psi_{\mathrm{const}}(4\cdot 16^m) = \frac{4}{5}\sqrt{4\cdot 16^m}$. | Unconditional meta-barrier proving subadditivity + fixed exponent cannot determine the leading constant. |
| `unamortized_density_increment_rank_barrier`, `unamortized_sanders_rank_locked_at_sixth` | Any unamortized density-increment iteration with per-step log-loss $\Delta L \le 1$, rank bound $d_j \ge c L_j^a$, and budget decrement $d_j L_j^b \le D_j - D_{j+1}$ satisfies $c L_0^{a+b+1} \le (a+b+1) D_0$; specializing $(a,b)=(4,1)$ yields $c L_0^6 \le 6 D_0$. | Exact discrete Faulhaber barrier; proves unamortized rank-4 Sanders-type steps cannot breach exponent $1/6$ (`control_p1_unamortized_rank_blocks_behrend`). |
| `amortized_rank_necessary_for_behrend_half`, `killer_b_multiplicative_scale_collapse` | Under a Behrend $D_0 \le C L_0^2$ budget, any top-half iteration satisfies $(L_0/2)\sum_{j<m} d_j \le C L_0^2$, forcing average rank $O(L_0)$ (amortized rank); multiplicative shrinkage $B D_{j+1} \le D_j$ with $D_R \ge 1$ collapses steps to $B^R \le D_0$. | Unconditional structural necessity; does NOT construct an amortized $r_3(N)$ proof. |
| `constructive_fekete_guerra_toninelli_criterion` | For every subadditive $a:\mathbb{N}\to\mathbb{N}$ with $a(0)=0$ and every $k\ge 1, M\ge 1$, all $n \ge k M \max_{j<k} a(j)$ satisfy $k M a(n) \le n M a(k) + k n$. | Exact quantitative finite-scale Fekete/Guerra–Toninelli convergence rate with zero limits or reals. |

---

## Pillar 2 — Spectral-Positivity-Free `U^{2,2r}` / `U^{3,2r}` Sifting & Fractional Energy (`MetaFrontier/KelleyMekaU2rAndFractionalEnergy.lean`)

| Lean Declaration | Literal Mathematical Statement | Scope & Honest Boundary |
|---|---|---|
| `u2r_eq_gowers_u2_at_r1`, `u2r_moment_monotonicity` | Over every $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 1$), $\mathrm{u2rMoment}(N,1,f) = \mathrm{gowersU2}(N,f)$ identically, and for $r_1 \le r_2$, $\mathrm{u2rMoment}(N,r_1,f)^{r_2} \le N^{r_2-r_1} \mathrm{u2rMoment}(N,r_2,f)^{r_1}$. | Unconditional over all $\mathbb{Z}/N\mathbb{Z}$ (`N ≥ 1`), choice-free. |
| `leng_milicevic_u2r_3ap_sifting_all_r` | Over every odd $\mathbb{Z}/N\mathbb{Z}$ ($\gcd(2,N)=1$) and every $r \ge 1$, $\|T_3(f,1_B,1_C)\|^{4r} \le |B|^{2r} |C|^{4r-1} \mathrm{u2rMoment}(N,r,f)$ proved with zero Fourier analysis and zero spectral positivity (formalizing the physical-space sifting core of Leng–Milićević, `arXiv:2612.23392`). | Unconditional physical-space sifting inequality; does NOT formalize the full quasipolynomial $U^k$ inverse theorem of `arXiv:2612.23392`. |
| `u3r_eq_gowers_u3_at_r1`, `u3r_4ap_sifting_sharp_all_r` | Defines `u3rMoment N r f = ∑_k u2rMoment N r (Δ_k f)` (proving `u3rMoment N 1 f = gowersU3 N f`) and proves for every $\mathbb{Z}/N\mathbb{Z}$ with $\gcd(6,N)=1$ and every $r \ge 1$ the weighted-fiber 4-AP sifting bound $\|T_4(f,1_B,1_C,1_D)\|^{8r} \le |D|^{4r} |B|^{2r} |C|^{8r-2} \mathrm{u3rMoment}(N,r,f)$ via zero-division `nat_weighted_holder`. | New unconditional higher-order sifting inequality; asymptotic quasipolynomial $r_4(N)$ remains OPEN WORLDWIDE. |
| `yao_zhi_weighted_collision_cs`, `fractional_energy_log_convexity_all_rationals`, `double_popular_sum_core_truncation` | Weighted collision Cauchy–Schwarz; exact rational fractional-energy log-convexity $E_k(A,B)^{p+q} \le E_{k_1}(A,B)^p E_{k_2}(A,B)^q$ whenever $(p+q)k = p k_1 + q k_2$; and popular-sum core truncation $(|A||B|)^m \le 2^m |P_\tau|^{m-1} E_m(A,B)$ whenever $2\tau |A+B| \le |A||B|$ (Yao Zhi, `arXiv:2612.25515`). | Unconditional exact `Nat` inequalities over all $\mathbb{Z}/N\mathbb{Z}$, choice-free; asymptotic $r_3(N)$ constant optimization remains OPEN. |

---

## Pillar 3 — Diagonal Mixed van der Waerden Boundary (`MetaFrontier/MixedVanDerWaerdenBoundary.lean`)

| Lean Declaration | Literal Mathematical Statement | Scope & Honest Boundary |
|---|---|---|
| `kap_free_complement_bridge` | Exact biconditional `MixedVdWHolds k n ↔ (∀ A k-AP-free on [1,n], |A| + k ≤ n)`, proving $W(k) = w_2(k;k) = \min\{n : r_k(n) \le n - k\}$. | Exact literal equivalence for all $k, n \in \mathbb{N}$. |
| `diagonal_mixed_vdw_upper_all_k`, `diagonal_mixed_vdw_prime_exact` | Universal upper bound $W(k) \le k(k-1)+1$ ($\forall k \ge 2$) using only steps $d \in \{1, k\}$, and exact all-prime formula $W(p) = p(p-1)+1$ ($\forall$ prime $p$). | Unconditional for all $k \ge 2$ and all primes $p$. |
| `diagonal_mixed_vdw_composite_upper`, `diagonal_mixed_vdw_ceiling_iff_prime` | **NEW:** For every composite $k \ge 4$, $W(k) \le k(k-1)$; hence for every $k \ge 2$, $W(k) = k(k-1)+1 \iff \mathrm{IsPrime}(k)$, proved via `monotone_distinct_mod_classification` and discrete IVT. | Complete unconditional characterization of the quadratic ceiling across all $k \ge 2$. |
| `diagonal_mixed_vdw_shift_lower_all_k` | **NEW:** For every prime $p$ and every $k \ge p + 1$, $H = [p+1] \cup \{jp+2 : 1 \le j \le k-2\}$ hits every $k$-AP in $[1, (k-1)p+2]$, proving $W(k) \ge (k-1)p + 3$. | Unconditional for all primes $p$ and $k \ge p+1$. |
| `diagonal_mixed_vdw_composite_jump_k10`, `exact_W2_eq_3`..`exact_W6_eq_28` | **NEW:** Explicit witness `[10,19,24,29,38,46,47,51,60]` on $[1,68]$ proves $W(10) \ge 69 > 66 = 9\cdot 7 + 3$; pure-kernel exact values $W(2)=3, W(3)=7, W(4)=12, W(5)=21, W(6)=28$ (0 `native_decide`). | Closed-form $W(k)$ for general composite $k$ with prime gap $g \ge 3$ remains open. |

---

## Pillar 4 — Additive Flag Algebras, Ramsey Multiplicity & `FlagPSDCert` (`MetaFrontier/AdditiveFlagAlgebrasAndMultiplicity.lean`)

| Lean Declaration | Literal Mathematical Statement | Scope & Honest Boundary |
|---|---|---|
| `exact_2color_3ap_commonality_all_odd`, `dense_single_set_3ap_lower`, `exact_2color_schur_commonality_all_N`, `exact_2color_4ap_flag_identity` | Exact identities $4(M_3(A)+M_3(A^c)) = N^2 + 3(2|A|-N)^2$ ($\forall$ odd $N$), $M_3(A) \ge |A|(2|A|-N)$ (when $2|A| \ge N$), $4(\mathrm{Schur}(A)+\mathrm{Schur}(A^c)) = N^2 + 3(2|A|-N)^2$ ($\forall N \ge 1$), and $8(M_4(A)+M_4(A^c)) = N^2 + 6(2|A|-N)^2 + T_4(2\cdot 1_A - 1)$ ($\forall \gcd(6,N)=1$). | Exact finite-group identities; odd-modulus sharpness proven by `control_p2_even_modulus_3ap_obstruction` and `control_p4_schur_holds_at_even_N2_while_3ap_fails`. |
| `ap3Count_periodic_lift`, `ap4Count_periodic_lift`, `wolf_4ap_noncommonality_all_M`, `three_color_3ap_noncommonality_all_M` | Universal periodic lift $M_k(BM, A) = M^2 M_k(B, A)$ ($\forall M \ge 1$), yielding all-$M$ infinite disproofs of 2-color 4-AP commonality on $\mathbb{Z}/11M\mathbb{Z}$ ($1/11 < 1/8$ via $Q_{11}$) and 3-color 3-AP commonality on $\mathbb{Z}/19M\mathbb{Z}$ ($25/361 < 1/9$). | Exact all-$M$ infinite cyclic families (including trivial $d=0$ APs; note trivial APs contribute $O(1/N) \to 0$ as $M \to \infty$ while $M^2$ scaling preserves exact ratio). |
| `exact_3color_3ap_mono_rainbow_sos_identity`, `flag_sos_nonneg`, `flag_psd_dual_lower_bound`, `flag_cert_2color_3ap_goodman`, `flag_cert_3color_3ap_rainbow_bound` | **NEW:** Exact conservation law $2 M_3^{\mathrm{mono}} = R_3^{\mathrm{rainbow}} + (|C_0|-|C_1|)^2 + (|C_1|-|C_2|)^2 + (|C_2|-|C_0|)^2$ ($\forall$ odd $N$) plus reusable zero-Mathlib `FlagPSDCert` rational SOS/PSD verifier instantiated on 2-color Goodman (`1/4`) and 3-color rainbow (`R ≤ 2M`) bounds. | Reusable rational SOS verifier; general flag-algebra limit theory / optimal 4-AP Ramsey multiplicity constant remain OPEN. |

---

## Pillar 5 — Odd-$k=5$ Quartic-Norm Variety & Rudin Squares-in-AP Energy (`MetaFrontier/OddKGowersAndRudinSquaresEnergy.lean`)

| Lean Declaration | Literal Mathematical Statement | Scope & Honest Boundary |
|---|---|---|
| `quarticNorm_anisotropic`, `trilinear_base_count_exact`, `trilinearRec_closed_form`, `cardA5_closed_form` | For every odd prime $p$ with $\iota^2 \equiv -1 \pmod p$ ($p \equiv 1 \pmod 4$) and quadratic non-residue $g$, $N_4(u) \equiv 0 \pmod p \implies u = 0$ (sharpness at $p=3$ proven in `control_p5_quartic_norm_fails_p3mod4`); exact recurrence and closed-form $|A_5(p, m)| = p^{3m+3} - (p^3 - 1) p^m (2p - 1)^m$ for all $m \ge 1$. | Unconditional for all primes $p \equiv 1 \pmod 4$ and all $m \ge 1$. |
| `count_prodList_all_le`, `deg5AP_single_coord_le`, `degU2_single_coord_le`, `a5_5ap_forces_du_zero`, `a5_alpha8_product_scaling`, `a5_asymptotic_beats_alpha5_at_p5`, `a5_p5_m1_exact_oracle` | Proves 5-AP $d_u = 0$ collapse via 4th finite difference ($24 N_4(d_u) \equiv 0 \pmod p$ for $p \ge 5$), single-coordinate degenerate 5-AP ($\le 2p^3$) and $U^2$-energy ($\le 2p^5$) bounds, exponential $B^m$ product-locus lifting, $t$-fold direct-product $\alpha^8$ scaling, $>50\times$ asymptotic crossover at $(p=5, m=12)$, and exact pure-kernel oracle $|A_5(5,1)| = 10{,}045$, $\#\mathrm{5AP}(A_5(5,1)) = 11{,}785$ ($>18\times$ below random). | Formalizes every algebraic, fiber, degenerate-locus, scaling, and finite-oracle component of the $\alpha^8$ / $U^2$ separation; note the full explicit summation assembling the $m$-dimensional Gaussian non-degenerate fiber count for arbitrary symbolic $m$ is verified in the paper proof and concrete $(p=5, m=1)$ oracle rather than as a single symbolic finite-list sum over $\mathbb{F}_p^{6m+4}$. |
| `rudin_energy_to_cardinality_bridge`, `squares_diff_divisor_bound`, `squares_ap_energy_divisor_bound`, `rudin_small_length_witnesses` | Exact Cauchy–Schwarz bridge $|S|^4 \le (2N-1)E(S)$; exact difference-of-squares divisor bound $r_{A^2-A^2}(s) \le \tau(s)$ ($\forall s \ge 1$, sharpness at $s=0$ proven in `control_p5_rudin_nonvacuity_and_s0_counterexample`); energy-divisor bottleneck $E(A^2) \le (M+1)|A|^2$ & $|A|^2 \le (2N-1)(M+1)$; and exact Rudin witnesses on $1+24\cdot[0,8)$ ($Q(3)\ge 3, Q(6)\ge 4, Q(8)\ge 5$, $E=57$). | Unconditional finite-energy/divisor kernel (`arXiv:2612.27034` framework); Rudin's Conjecture $Q(N) = O(\sqrt{N})$ remains OPEN WORLDWIDE. |
