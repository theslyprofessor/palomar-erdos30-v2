module

public import Erdos30.Defs
import Erdos30.RenewalKernel
import Erdos30.TheoremsAB
import Erdos30.TheoremD
import Erdos30.TheoremE1
import Erdos30.TheoremE2

/-!
# Solution Module for Paper 78 (Erdos Problem #30, Carter-O'Bryant-Tao Conjecture 7.1, Akwei Open Question (i))

Proves all 15 compared theorems in `comparator.json` without importing `Challenge.lean`,
using only standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 admit`, `0 native_decide`, `0` custom axioms).
-/

open scoped BigOperators
open MeasureTheory Set Filter

namespace Erdos30

/-- **Paper 78 Theorem A (Sidon Set Diameter Bound, Erdos #30)**:
For every nonempty Sidon set `A : Finset ℕ`,
`diam(A) > |A|^2 - (4√2 / 3) |A|^(3/2)`. -/
public theorem paper78_erdos30_sidon_diameter_end_to_end
    {A : Finset ℕ} (hne : A.Nonempty) (hS : IsSidonSet A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      (A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ) :=
  paper78_erdos30_sidon_diameter_end_to_end_proof hne hS

/-- **Paper 78 Theorem A (Universal Elementary Diameter Bound for All `γ`-Golomb Rulers)**:
For every `γ ≥ 1` and every nonempty `γ`-Golomb ruler `A`,
`diam(A) > (|A|^2 - (4√2 / 3) |A|^(3/2)) / γ`. -/
public theorem paper78_gamma_golomb_diameter_end_to_end
    {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℕ} (hne : A.Nonempty) (hG : IsGammaGolomb γ A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      ((A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) :=
  paper78_gamma_golomb_diameter_end_to_end_proof hγ hne hG

/-- **Paper 78 Theorem B (Sidon Set Cardinality Bound, Erdos #30)**:
For every `N ≥ 1` and every Sidon set `A ⊆ Finset.Icc 1 N`,
`|A| < √N + (2√2 / 3) N^(1/4) + 4/9`. -/
public theorem paper78_erdos30_sidon_end_to_end
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidonSet A) :
    (A.card : ℝ) <
      Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 :=
  paper78_erdos30_sidon_end_to_end_proof hN hA hS

/-- **Paper 78 Theorem B (Universal Explicit Cardinality Bound for All `γ`-Golomb Rulers)**:
For every `γ ≥ 1`, every `N ≥ 1`, and every `γ`-Golomb ruler `A ⊆ Finset.Icc 1 N`,
`|A| < √(γ N) + (2√2 / 3) (γ N)^(1/4) + 4/9`. -/
public theorem paper78_gamma_golomb_cardinality_end_to_end
    {γ N : ℕ} (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hG : IsGammaGolomb γ A) :
    (A.card : ℝ) <
      Real.sqrt ((γ * N : ℕ) : ℝ) +
      (2 * Real.sqrt 2 / 3) * ((γ * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 :=
  paper78_gamma_golomb_cardinality_end_to_end_proof hγ hN hA hG

/-- **Paper 78 Theorem D (Sharp Universal Barrier for All WT-Triples, COT Conjectures 5.2-5.3)**:
Every WT-triple `(υ, α, β)` (strong or signed with `E[w * w̃] ≥ 0`, random or deterministic,
symmetric or asymmetric) satisfies `α * β ≥ 8 / 9` and `2 * √(α * β) ≥ 4 * √2 / 3`. -/
public theorem theorem_D_wt_triple_lower_bound {υ α β : ℝ} (h : IsWTTriple υ α β) :
    8 / 9 ≤ α * β ∧ 4 * Real.sqrt 2 / 3 ≤ 2 * Real.sqrt (α * β) :=
  theorem_D_wt_triple_lower_bound_proof h

/-- **Paper 78 Theorem E(1) (Explicit Deterministic `K = 1` Strong WT-Triple Family)**:
For every integer `L ≥ 3`, there exists an explicit deterministic (`K = 1`) strong WT-triple
with `υ = L`, `β = 4 / 3`, and `0 < α ≤ 2 / 3 + 4 * L * 2^{-(L - 2)}`. -/
public theorem theorem_E1_deterministic_wt_witness :
    ∀ L : ℕ, 3 ≤ L →
      ∃ (α σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
        0 < α ∧
        α ≤ 2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2) ∧
        IsStrongWTWitness (L : ℝ) α (4 / 3) 1 σ p w t :=
  theorem_E1_deterministic_wt_witness_proof

/-- **Paper 78 Theorem E(1) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1)**:
`x_1 = 4 * √2 / 3`, `x_2 = 4 * √2 / 3`, and `¬ (x_1 < x_2)`. -/
public theorem disproof_cot_conj_7_1_part1 :
    x_1 = 4 * Real.sqrt 2 / 3 ∧ x_2 = 4 * Real.sqrt 2 / 3 ∧ ¬ (x_1 < x_2) :=
  disproof_cot_conj_7_1_part1_proof

/-- **Paper 78 Theorem E (Full `[0, 1]` Continuous Symmetric Boxcar Mixture Identity)**:
`R_lin(s) = ∫_0^1 4 θ^3 * ((1/θ) * max 0 (1 - |s|/θ)) dθ` for all `|s| ≤ 1`. -/
public theorem theorem_E_boxcar_mixture_full (s : ℝ) (hs : |s| ≤ 1) :
    ∫ θ in Set.Icc (0 : ℝ) 1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) =
      (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) :=
  theorem_E_boxcar_mixture_full_proof s hs

/-- **Paper 78 Theorem E (Convex Weights Sum to 1)**:
`∑_{j=1}^K p_j = 1` for every `K ≥ 1`. -/
public theorem theorem_E_discrete_weights_sum_Icc {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, discreteBoxcarWeight K j = 1 :=
  theorem_E_discrete_weights_sum_Icc_proof hK

/-- **Paper 78 Theorem E (Exact Discrete Energy)**:
`R^{(K)}(0) = 4 K^2 / (3 K^2 + 1)` for every `K ≥ 1`. -/
public theorem theorem_E_discrete_energy {K : ℕ} (hK : 1 ≤ K) :
    discreteBoxcarR K 0 = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) :=
  theorem_E_discrete_energy_proof hK

/-- **Paper 78 Theorem E (Global Pointwise Lower Bound)**:
For every `K ≥ 1` and every `s ∈ [0, 1]`,
`(3 K^2 / (3 K^2 + 1)) * R_lin(s) ≤ R^{(K)}(s)`. -/
public theorem theorem_E_discrete_pointwise_lb {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s ≤ discreteBoxcarR K s :=
  theorem_E_discrete_pointwise_lb_proof hK hs0 hs1

/-- **Paper 78 Theorem E (Asymptotic Convergence of Leading Discrete Boxcar Constant)**:
The leading `K`-atom boxcar constant `2 * √(a_K * (2/3) * ((3 K^2 + 1) / (3 K^2))^2)`
converges to `4 * √2 / 3` as `K → ∞`. -/
public theorem theorem_E_discrete_constant_tendsto :
    Tendsto (fun K : ℕ =>
      2 * Real.sqrt ((4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) *
        ((2 / 3 : ℝ) * ((3 * (K : ℝ) ^ 2 + 1) / (3 * (K : ℝ) ^ 2)) ^ 2)))
      atTop (nhds (4 * Real.sqrt 2 / 3)) :=
  theorem_E_discrete_constant_tendsto_proof

/-- **Paper 78 Theorem E(2) (Explicit Atomwise-Symmetric `K`-Atom Boxcar Strong WT-Triple Family)**:
For every `ε > 0`, there exists an explicit atomwise-symmetric strong `K`-atom boxcar WT-triple
with `β = 4 K^2 / (3 K^2 + 1)` and `2 * √(α * β) < 4 * √2 / 3 + ε`. -/
public theorem theorem_E2_symmetric_wt_witness :
    ∀ ε : ℝ, 0 < ε →
      ∃ (K : ℕ) (υ α β σ : ℝ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        1 ≤ K ∧ 0 < υ ∧ 0 < α ∧ 0 < β ∧
        β = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) ∧
        IsStrongWTWitness υ α β K σ p w t ∧
        IsAtomwiseSymmetricWTWitness υ α β K σ p w t ∧
        2 * Real.sqrt (α * β) < 4 * Real.sqrt 2 / 3 + ε :=
  theorem_E2_symmetric_wt_witness_proof

/-- **Paper 78 Theorem E(2) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 2)**:
Under both atomwise symmetry and symmetry in expectation,
`x_3 = 4 * √2 / 3`, `x_3_exp = 4 * √2 / 3`, `¬ (x_1 < x_3)`, and `¬ (x_1 < x_3_exp)`. -/
public theorem disproof_cot_conj_7_1_part2 :
    x_3 = 4 * Real.sqrt 2 / 3 ∧
    x_3_exp = 4 * Real.sqrt 2 / 3 ∧
    ¬ (x_1 < x_3) ∧
    ¬ (x_1 < x_3_exp) :=
  disproof_cot_conj_7_1_part2_proof

/-- **Paper 78 Theorem E(2) (Affirmative Resolution of Akwei Open Question (i))**:
Every discrete symmetric Hou-Zhao certificate satisfies `a * b ≥ 8 / 9` and
`√(a * b) ≥ 2 * √2 / 3`, and the infimum `gammaStarSym` equals `2 * √2 / 3`. -/
public theorem resolution_akwei_open_question_i :
    (∀ a b : ℝ, IsDiscreteSymmetricHZCert a b →
      8 / 9 ≤ a * b ∧ 2 * Real.sqrt 2 / 3 ≤ Real.sqrt (a * b)) ∧
    gammaStarSym = 2 * Real.sqrt 2 / 3 :=
  resolution_akwei_open_question_i_proof

end Erdos30
