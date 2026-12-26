# palomar-erdos30-v2

Complete Palomar-ready Lean 4.36.0 + Mathlib formalization of **Paper 78**:
*Exact Continuous Renewal Bounds for Sidon Sets and gamma-Golomb Rulers: Sharp All-N Constants, Uniform Distribution, and Resolution of Two Conjectures of Carter-O'Bryant-Tao* (Nakul Tiruviluamala, December 2026).

This repository provides a standalone `Challenge.lean` / `Solution.lean` pair compatible with Lean 4.36.0's module system and Palomar's Comparator workflow, upgrading from the ingredients-only `v1` package to the **full end-to-end machine-checked formalization** of:
- **Theorems A and B**: universal all-`k` diameter bounds and universal all-`N` cardinality bounds for Sidon sets (Erdos Problem #30) and `gamma`-Golomb rulers;
- **Theorem D**: sharp universal lower bound `alpha * beta >= 8/9` (`2 * sqrt(alpha * beta) >= 4*sqrt(2)/3`) for every WT-triple (strong or signed with `E[w * w~] >= 0`, random or deterministic, symmetric or asymmetric), resolving Carter-O'Bryant-Tao Conjectures 5.2-5.3;
- **Theorem E(1)**: explicit deterministic (`K = 1`) strong WT-triple family and full end-to-end disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1 (`x_1 = 4*sqrt(2)/3`, `x_2 = 4*sqrt(2)/3`, `¬ (x_1 < x_2)`);
- **Theorem E(2)**: continuous and discrete `K`-atom symmetric boxcar mixture identities, explicit atomwise-symmetric strong WT-triple family and full end-to-end disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 2 under both atomwise symmetry and symmetry in expectation (`x_3 = 4*sqrt(2)/3`, `x_3_exp = 4*sqrt(2)/3`, `¬ (x_1 < x_3)`, `¬ (x_1 < x_3_exp)`), and explicit discrete symmetric Hou-Zhao certificates proving Akwei Open Question (i) affirmatively (`gamma*_sym = 2*sqrt(2)/3`).

## What the 15 Compared Lean Declarations Establish Directly

`Solution.lean` proves all 15 declarations listed in `comparator.json` without importing `Challenge.lean`, with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Theorem A (Universal All-`k` Diameter Bounds)**:
   - `Erdos30.paper78_erdos30_sidon_diameter_end_to_end`: `diam(A) > |A|^2 - (4*sqrt(2)/3) * |A|^(3/2)` for every nonempty Sidon set `A : Finset Nat`.
   - `Erdos30.paper78_gamma_golomb_diameter_end_to_end`: `diam(A) > (|A|^2 - (4*sqrt(2)/3) * |A|^(3/2)) / gamma` for every `gamma >= 1` and nonempty `gamma`-Golomb ruler `A : Finset Nat`.
2. **Theorem B (Universal All-`N` Cardinality Bounds)**:
   - `Erdos30.paper78_erdos30_sidon_end_to_end`: `|A| < sqrt(N) + (2*sqrt(2)/3) * N^(1/4) + 4/9` for every `N >= 1` and Sidon set `A <= {1, ..., N}`.
   - `Erdos30.paper78_gamma_golomb_cardinality_end_to_end`: `|A| < sqrt(gamma*N) + (2*sqrt(2)/3) * (gamma*N)^(1/4) + 4/9` for every `gamma >= 1`, `N >= 1`, and `gamma`-Golomb ruler `A <= {1, ..., N}`.
3. **Theorem D (Sharp Universal WT-Triple Lower Bound; COT Conjectures 5.2-5.3)**:
   - `Erdos30.theorem_D_wt_triple_lower_bound`: for every WT-triple `(upsilon, alpha, beta)` satisfying `IsWTTriple upsilon alpha beta`, `8/9 <= alpha * beta` and `4*sqrt(2)/3 <= 2*sqrt(alpha * beta)`.
4. **Theorem E(1) (Deterministic `K = 1` Strong WT-Triples & Disproof of COT Conjecture 7.1 Part 1)**:
   - `Erdos30.theorem_E1_deterministic_wt_witness`: for every integer `L >= 3`, there exists a deterministic (`K = 1`) strong WT-triple witness `IsStrongWTWitness L alpha (4/3) 1 sigma p w t` with `0 < alpha <= 2/3 + 4 * L * (1/2)^(L - 2)`.
   - `Erdos30.disproof_cot_conj_7_1_part1`: `x_1 = 4*sqrt(2)/3 /\ x_2 = 4*sqrt(2)/3 /\ ¬ (x_1 < x_2)`.
5. **Theorem E(2) (Boxcar Mixture Core, Atomwise-Symmetric Strong WT-Triples, Disproof of COT Conjecture 7.1 Part 2, and Akwei Open Question (i))**:
   - `Erdos30.theorem_E_boxcar_mixture_full`: `∫_0^1 4 * theta^3 * ((1 / theta) * max 0 (1 - |s| / theta)) dtheta = (2/3) * (1 - |s|)^2 * (2 + |s|)` for all `|s| <= 1`.
   - `Erdos30.theorem_E_discrete_weights_sum_Icc`: `∑_{j=1}^K discreteBoxcarWeight K j = 1` for every `K >= 1`.
   - `Erdos30.theorem_E_discrete_energy`: `discreteBoxcarR K 0 = 4 K^2 / (3 K^2 + 1)` for every `K >= 1`.
   - `Erdos30.theorem_E_discrete_pointwise_lb`: `(3 K^2 / (3 K^2 + 1)) * linAutocorr s <= discreteBoxcarR K s` for every `K >= 1` and `s in [0, 1]`.
   - `Erdos30.theorem_E_discrete_constant_tendsto`: convergence of `2 * sqrt((4 K^2 / (3 K^2 + 1)) * (2/3) * ((3 K^2 + 1) / (3 K^2))^2)` to `4*sqrt(2)/3` as `K -> infinity`.
   - `Erdos30.theorem_E2_symmetric_wt_witness`: for every `eps > 0`, there exists an explicit atomwise-symmetric strong `K`-atom boxcar WT-triple witness with `beta = 4 K^2 / (3 K^2 + 1)` and `2 * sqrt(alpha * beta) < 4*sqrt(2)/3 + eps`.
   - `Erdos30.disproof_cot_conj_7_1_part2`: `x_3 = 4*sqrt(2)/3 /\ x_3_exp = 4*sqrt(2)/3 /\ ¬ (x_1 < x_3) /\ ¬ (x_1 < x_3_exp)`.
   - `Erdos30.resolution_akwei_open_question_i`: every discrete symmetric Hou-Zhao certificate `(a, b)` satisfies `8/9 <= a * b` and `2*sqrt(2)/3 <= sqrt(a * b)`, and `gammaStarSym = 2*sqrt(2)/3`.

## Primary-Source References

- **[COT26]** D. Carter, K. O'Bryant, and T. Tao, *On the diameter and distribution of Sidon sets*, `arXiv:2610.36207v1`, October 26, 2026 (Definition 2.1, Conjectures 5.2-5.3, Conjecture 7.1).
- **[Akw26]** J. Akwei, *The limit of vector-valued smoothing for Sidon sets is `2*sqrt(2)/3`*, preprint, September/October 2026 (Theorem 4.4, Section 6.4, Open Question (i)).
- **[ET41]** P. Erdos and P. Turan, *On a problem of Sidon in additive number theory, and on some related problems*, J. London Math. Soc. 16 (1941), no. 4, 212-215 (`https://www.erdosproblems.com/30`).

## Proof Architecture

- `Challenge.lean`: Standalone Palomar challenge specification containing only `@[expose] public def` definitions and the 15 `public theorem` declarations.
- `Erdos30/Defs.lean`: Exact mirror of the public definitions in `Challenge.lean` (does not import `Challenge.lean`).
- `Erdos30/RenewalKernel.lean`: Exact continuous `U(0, 1)` renewal density `r(z)`, Volterra covering identity, 4-line contraction lemma (`|g(x)| <= (3 - e) 2^{-(n - 1)}`), conserved linear/quadratic quantities, and the continuous/discrete `K`-atom boxcar mixture core.
- `Erdos30/TheoremsAB.lean`: Proofs of Theorems A and B (universal Sidon and `gamma`-Golomb diameter and cardinality bounds).
- `Erdos30/RenewalAnalysis.lean`: `L^1`/`L^2` decay of `g`, polarized conserved-quantity proof of `A(t) = exp t - 2 t - 2/3` on `[0, 1]`, and the exact renewal kernel identity `H(s) = 8/3` on `[0, 1)` and `H(s) >= 8/3` for all `s >= 0`.
- `Erdos30/TheoremD.lean`: Exact 6-term `dual_quadratic_identity`, Paper 78 Proposition 4.2 (`prop_4_2_signed_dual_bound`) for finite mixtures of possibly signed windows, full proof of `theorem_D_wt_triple_lower_bound`, and the discrete Hou-Zhao lower bound `discrete_hz_cert_lower_bound`.
- `Erdos30/TheoremE1.lean`: Explicit deterministic `K = 1` shifted linear-window strong WT-triple family (`L >= 3`) and disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1.
- `Erdos30/TheoremE2.lean`: Open centered symmetric boxcars `symBoxcar`, exact autocorrelation `discreteBoxcarR`, truncated/repaired boundary profiles at horizon `L = K + 4` with cost bound `symB K <= 2/3 + 700 / K`, explicit atomwise-symmetric strong WT-triples disproving Carter-O'Bryant-Tao Conjecture 7.1 Part 2, and explicit cell-averaged discrete symmetric Hou-Zhao certificates at resolution `m = 2 K` resolving Akwei Open Question (i).
- `Solution.lean`: Standalone Palomar solution module exporting all 15 compared theorems without importing `Challenge.lean`.

## Verification

```bash
lake build Challenge Solution
```
