module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paper 78 (Erdos Problem #30): Complete Formalization of Exact Continuous Renewal Bounds, WT-Triple Barrier, Disproof of Carter-O'Bryant-Tao Conjecture 7.1, and Akwei Open Question (i)

This challenge declares the textbook predicates `IsSidonSet` and `IsGammaGolomb`, the
Carter-O'Bryant-Tao Definition 2.1 WT-triple framework (`IsWTWitness`, `IsStrongWTWitness`,
`IsAtomwiseSymmetricWTWitness`, `IsExpectationSymmetricWTWitness`, `IsWTTriple`,
`IsDeterministicWTTriple`, `IsSymmetricWTTriple`, `IsExpectationSymmetricWTTriple`, and the
infima `x_1`, `x_2`, `x_3`, `x_3_exp`), the linear-window autocorrelation `linAutocorr` and
discrete `K`-atom symmetric boxcar mixture (`discreteBoxcarWeight`, `discreteBoxcarR`), and
the discrete symmetric Hou-Zhao certificate predicate (`IsDiscreteSymmetricHZCert`, `gammaStarSym`),
together with all 15 main theorems of Paper 78:

- **Theorem A (Universal All-`k` Diameter Bounds)**:
  - `Erdos30.paper78_erdos30_sidon_diameter_end_to_end`
  - `Erdos30.paper78_gamma_golomb_diameter_end_to_end`
- **Theorem B (Universal All-`N` Cardinality Bounds)**:
  - `Erdos30.paper78_erdos30_sidon_end_to_end`
  - `Erdos30.paper78_gamma_golomb_cardinality_end_to_end`
- **Theorem D (Sharp Universal Barrier for All WT-Triples, COT Conjectures 5.2-5.3)**:
  - `Erdos30.theorem_D_wt_triple_lower_bound`
- **Theorem E(1) (Deterministic Strong WT-Triple Family and Disproof of COT Conjecture 7.1 Part 1)**:
  - `Erdos30.theorem_E1_deterministic_wt_witness`
  - `Erdos30.disproof_cot_conj_7_1_part1`
- **Theorem E(2) (Symmetric Boxcar Mixture, Atomwise-Symmetric Strong WT-Triples, Disproof of COT Conjecture 7.1 Part 2, and Affirmative Resolution of Akwei Open Question (i))**:
  - `Erdos30.theorem_E_boxcar_mixture_full`
  - `Erdos30.theorem_E_discrete_weights_sum_Icc`
  - `Erdos30.theorem_E_discrete_energy`
  - `Erdos30.theorem_E_discrete_pointwise_lb`
  - `Erdos30.theorem_E_discrete_constant_tendsto`
  - `Erdos30.theorem_E2_symmetric_wt_witness`
  - `Erdos30.disproof_cot_conj_7_1_part2`
  - `Erdos30.resolution_akwei_open_question_i`
-/

open scoped BigOperators
open MeasureTheory Set Filter

namespace Erdos30

/-- Exact textbook Sidon set predicate on `Finset ℕ`:
every sum `a₁ + a₂` (`a₁ ≤ a₂`, `a₁, a₂ ∈ A`) has a unique representation. -/
@[expose] public def IsSidonSet (A : Finset ℕ) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A,
    a₁ ≤ a₂ → b₁ ≤ b₂ → a₁ + a₂ = b₁ + b₂ → a₁ = b₁ ∧ a₂ = b₂

/-- Exact textbook `γ`-Golomb ruler predicate on `Finset ℕ`:
every nonzero integer `d` has at most `γ` ordered representations `d = a - b` (`a, b ∈ A`). -/
@[expose] public def IsGammaGolomb (γ : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d : ℤ, d ≠ 0 →
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)).card ≤ γ

/-- Exact autocorrelation of the one-sided linear window `W(y) = 2(1 - y) 1_{[0,1]}(y)`:
`R_lin(s) = (2/3) * (1 - |s|)^2 * (2 + |s|)` for `|s| ≤ 1`, and `0` otherwise. -/
@[expose] public noncomputable def linAutocorr (s : ℝ) : ℝ :=
  if |s| ≤ 1 then (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) else 0

/-- Exact discrete `K`-atom convex weights:
`p_j = 12 j^3 / (K^2 (3 K^2 + 1))` for `1 ≤ j < K`, and `p_K = (6 K - 2) / (3 K^2 + 1)`. -/
@[expose] public noncomputable def discreteBoxcarWeight (K j : ℕ) : ℝ :=
  if j < K then
    12 * (j : ℝ) ^ 3 / ((K : ℝ) ^ 2 * (3 * (K : ℝ) ^ 2 + 1))
  else if j = K then
    (6 * (K : ℝ) - 2) / (3 * (K : ℝ) ^ 2 + 1)
  else 0

/-- Discrete `K`-atom autocorrelation `R^{(K)}(s) = ∑_{j=1}^K p_j * (K/j) * max(0, 1 - |s| K / j)`. -/
@[expose] public noncomputable def discreteBoxcarR (K : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 K,
    discreteBoxcarWeight K j * (((K : ℝ) / j) * max 0 (1 - |s| * (K : ℝ) / j))

/-- Exact witness predicate for Carter-O'Bryant-Tao Definition 2.1 (`arXiv:2610.36207v1`):
a finite probability mixture of `K ≥ 1` integrable window functions `w_i` supported on `[0, υ]`
and integrable table functions `t_i` supported on `[-υ, σ]` (with `σ ≥ 2 υ`), with active atoms
square-integrable so all `L^2` energies are finite, satisfying:
- `(i)` `t_i(x) = 1` for `x ∈ (0, σ - υ)` and all `i`;
- `(ii)` `∫ w_i = 1` for all `i`;
- `(iii)` `∑_i p_i ‖t_i‖_2^2 ≤ σ + α`;
- `(iv)` `∑_i p_i ‖w_i‖_2^2 ≤ β`;
- `(v)` `∑_i p_i (w_i * w̃_i)(x) ≥ 0` for all `x ∈ ℝ`, where `(w_i * w̃_i)(x) = ∫ y, w_i(y) w_i(y - x)`;
- `(vi)` `∑_i p_i (w_i * t_i)(x) ≥ 1` for all `x ∈ (0, σ)`, where `(w_i * t_i)(x) = ∫ y, w_i(y) t_i(x - y)`. -/
@[expose] public def IsWTWitness (υ α β : ℝ) (K : ℕ) (σ : ℝ)
    (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) : Prop :=
  1 ≤ K ∧
  2 * υ ≤ σ ∧
  (∀ i, 0 ≤ p i) ∧
  (∑ i, p i = 1) ∧
  (∀ i, Integrable (w i) volume) ∧
  (∀ i, Integrable (t i) volume) ∧
  (∀ i, 0 < p i → Integrable (fun x => (w i x) ^ 2) volume) ∧
  (∀ i, 0 < p i → Integrable (fun x => (t i x) ^ 2) volume) ∧
  (∀ i x, x ∉ Set.Icc 0 υ → w i x = 0) ∧
  (∀ i x, x ∉ Set.Icc (-υ) σ → t i x = 0) ∧
  (∀ i x, x ∈ Set.Ioo 0 (σ - υ) → t i x = 1) ∧
  (∀ i, ∫ x, w i x = 1) ∧
  (∑ i, p i * (∫ x, (t i x) ^ 2) ≤ σ + α) ∧
  (∑ i, p i * (∫ x, (w i x) ^ 2) ≤ β) ∧
  (∀ x : ℝ, 0 ≤ ∑ i, p i * (∫ y, w i y * w i (y - x))) ∧
  (∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∑ i, p i * (∫ y, w i y * t i (x - y)))

/-- Strong WT-triple witness: every window `w_i` and every table `t_i` is pointwise nonnegative. -/
@[expose] public def IsStrongWTWitness (υ α β : ℝ) (K : ℕ) (σ : ℝ)
    (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) : Prop :=
  IsWTWitness υ α β K σ p w t ∧
  (∀ i x, 0 ≤ w i x) ∧
  (∀ i x, 0 ≤ t i x)

/-- Atomwise-symmetric WT-triple witness: every window `w_i` is symmetric around `υ / 2`
and every table `t_i` is symmetric around `(σ - υ) / 2`. -/
@[expose] public def IsAtomwiseSymmetricWTWitness (υ α β : ℝ) (K : ℕ) (σ : ℝ)
    (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) : Prop :=
  IsWTWitness υ α β K σ p w t ∧
  (∀ i x, w i (υ - x) = w i x) ∧
  (∀ i x, t i (σ - υ - x) = t i x)

/-- Expectation-symmetric WT-triple witness: the expected window `E[w]` is symmetric around `υ / 2`
and the expected table `E[t]` is symmetric around `(σ - υ) / 2`. -/
@[expose] public def IsExpectationSymmetricWTWitness (υ α β : ℝ) (K : ℕ) (σ : ℝ)
    (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) : Prop :=
  IsWTWitness υ α β K σ p w t ∧
  (∀ x, ∑ i, p i * w i (υ - x) = ∑ i, p i * w i x) ∧
  (∀ x, ∑ i, p i * t i (σ - υ - x) = ∑ i, p i * t i x)

/-- A triple of positive real numbers `(υ, α, β)` is a WT-triple (Carter-O'Bryant-Tao Definition 2.1). -/
@[expose] public def IsWTTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧
  ∃ (K : ℕ) (σ : ℝ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsWTWitness υ α β K σ p w t

/-- A WT-triple admitting a deterministic (`K = 1`) witness. -/
@[expose] public def IsDeterministicWTTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧
  ∃ (σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
    IsWTWitness υ α β 1 σ p w t

/-- A WT-triple admitting an atomwise-symmetric witness (`w_i` symmetric around `υ / 2`,
`t_i` symmetric around `(σ - υ) / 2`). -/
@[expose] public def IsSymmetricWTTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧
  ∃ (K : ℕ) (σ : ℝ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsAtomwiseSymmetricWTWitness υ α β K σ p w t

/-- A WT-triple admitting an expectation-symmetric witness. -/
@[expose] public def IsExpectationSymmetricWTTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧
  ∃ (K : ℕ) (σ : ℝ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsExpectationSymmetricWTWitness υ α β K σ p w t

/-- `x_1`: infimum of `2 * √(α β)` over all WT-triples (Carter-O'Bryant-Tao Conjecture 7.1). -/
@[expose] public noncomputable def x_1 : ℝ :=
  sInf { c : ℝ | ∃ υ α β, IsWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }

/-- `x_2`: infimum of `2 * √(α β)` over all deterministic (`K = 1`) WT-triples. -/
@[expose] public noncomputable def x_2 : ℝ :=
  sInf { c : ℝ | ∃ υ α β, IsDeterministicWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }

/-- `x_3`: infimum of `2 * √(α β)` over all atomwise-symmetric WT-triples. -/
@[expose] public noncomputable def x_3 : ℝ :=
  sInf { c : ℝ | ∃ υ α β, IsSymmetricWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }

/-- `x_3_exp`: infimum of `2 * √(α β)` over all expectation-symmetric WT-triples. -/
@[expose] public noncomputable def x_3_exp : ℝ :=
  sInf { c : ℝ | ∃ υ α β, IsExpectationSymmetricWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }

/-- Discrete symmetric Hou-Zhao vector-valued smoothing certificate (Akwei Section 6.4):
`K ≥ 1` probability-weighted symmetric nonnegative discrete kernels `kern j : Fin m → ℝ` at
resolution `m ≥ 1` (`∑_i kern j i = 1`, `kern j i.rev = kern j i`), together with nonnegative
boundary sequences `w j : ℕ → ℝ` equal to `1` for `q ≥ M` satisfying the discrete covering
inequality `∑_j p_j ∑_i kern j i * w j (q + i) ≥ 1` for every shift `q : ℕ`, with kernel
energy `a = m ∑_j p_j ∑_i (kern j i)^2` and boundary energy
`b = 1 + (2 / m) ∑_j p_j ∑_{q < M} ((w j q)^2 - 1)`. -/
@[expose] public def IsDiscreteSymmetricHZCert (a b : ℝ) : Prop :=
  ∃ (K m M : ℕ) (p : Fin K → ℝ) (kern : Fin K → Fin m → ℝ) (w : Fin K → ℕ → ℝ),
    1 ≤ K ∧ 1 ≤ m ∧
    (∀ j, 0 ≤ p j) ∧
    (∑ j, p j = 1) ∧
    (∀ j i, 0 ≤ kern j i) ∧
    (∀ j, ∑ i, kern j i = 1) ∧
    (∀ j i, kern j i.rev = kern j i) ∧
    (∀ j q, 0 ≤ w j q) ∧
    (∀ j q, M ≤ q → w j q = 1) ∧
    (∀ q : ℕ, 1 ≤ ∑ j, p j * ∑ i : Fin m, kern j i * w j (q + i.1)) ∧
    a = (m : ℝ) * ∑ j, p j * ∑ i : Fin m, (kern j i) ^ 2 ∧
    b = 1 + (2 / (m : ℝ)) * ∑ j, p j * ∑ q ∈ Finset.range M, ((w j q) ^ 2 - 1)

/-- `γ*_sym`: infimum of `√(a * b)` over all discrete symmetric Hou-Zhao certificates
(Akwei Open Question (i)). -/
@[expose] public noncomputable def gammaStarSym : ℝ :=
  sInf { c : ℝ | ∃ a b, IsDiscreteSymmetricHZCert a b ∧ c = Real.sqrt (a * b) }

/-- **Paper 78 Theorem A (Sidon Set Diameter Bound, Erdos #30)**:
For every nonempty Sidon set `A : Finset ℕ`,
`diam(A) > |A|^2 - (4√2 / 3) |A|^(3/2)`. -/
public theorem paper78_erdos30_sidon_diameter_end_to_end
    {A : Finset ℕ} (hne : A.Nonempty) (hS : IsSidonSet A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      (A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

/-- **Paper 78 Theorem A (Universal Elementary Diameter Bound for All `γ`-Golomb Rulers)**:
For every `γ ≥ 1` and every nonempty `γ`-Golomb ruler `A`,
`diam(A) > (|A|^2 - (4√2 / 3) |A|^(3/2)) / γ`. -/
public theorem paper78_gamma_golomb_diameter_end_to_end
    {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℕ} (hne : A.Nonempty) (hG : IsGammaGolomb γ A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      ((A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) := by
  sorry

/-- **Paper 78 Theorem B (Sidon Set Cardinality Bound, Erdos #30)**:
For every `N ≥ 1` and every Sidon set `A ⊆ Finset.Icc 1 N`,
`|A| < √N + (2√2 / 3) N^(1/4) + 4/9`. -/
public theorem paper78_erdos30_sidon_end_to_end
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidonSet A) :
    (A.card : ℝ) <
      Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 := by
  sorry

/-- **Paper 78 Theorem B (Universal Explicit Cardinality Bound for All `γ`-Golomb Rulers)**:
For every `γ ≥ 1`, every `N ≥ 1`, and every `γ`-Golomb ruler `A ⊆ Finset.Icc 1 N`,
`|A| < √(γ N) + (2√2 / 3) (γ N)^(1/4) + 4/9`. -/
public theorem paper78_gamma_golomb_cardinality_end_to_end
    {γ N : ℕ} (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hG : IsGammaGolomb γ A) :
    (A.card : ℝ) <
      Real.sqrt ((γ * N : ℕ) : ℝ) +
      (2 * Real.sqrt 2 / 3) * ((γ * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 := by
  sorry

/-- **Paper 78 Theorem D (Sharp Universal Barrier for All WT-Triples, COT Conjectures 5.2-5.3)**:
Every WT-triple `(υ, α, β)` (strong or signed with `E[w * w̃] ≥ 0`, random or deterministic,
symmetric or asymmetric) satisfies `α * β ≥ 8 / 9` and `2 * √(α * β) ≥ 4 * √2 / 3`. -/
public theorem theorem_D_wt_triple_lower_bound {υ α β : ℝ} (h : IsWTTriple υ α β) :
    8 / 9 ≤ α * β ∧ 4 * Real.sqrt 2 / 3 ≤ 2 * Real.sqrt (α * β) := by
  sorry

/-- **Paper 78 Theorem E(1) (Explicit Deterministic `K = 1` Strong WT-Triple Family)**:
For every integer `L ≥ 3`, there exists an explicit deterministic (`K = 1`) strong WT-triple
with `υ = L`, `β = 4 / 3`, and `0 < α ≤ 2 / 3 + 4 * L * 2^{-(L - 2)}`. -/
public theorem theorem_E1_deterministic_wt_witness :
    ∀ L : ℕ, 3 ≤ L →
      ∃ (α σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
        0 < α ∧
        α ≤ 2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2) ∧
        IsStrongWTWitness (L : ℝ) α (4 / 3) 1 σ p w t := by
  sorry

/-- **Paper 78 Theorem E(1) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1)**:
`x_1 = 4 * √2 / 3`, `x_2 = 4 * √2 / 3`, and `¬ (x_1 < x_2)`. -/
public theorem disproof_cot_conj_7_1_part1 :
    x_1 = 4 * Real.sqrt 2 / 3 ∧ x_2 = 4 * Real.sqrt 2 / 3 ∧ ¬ (x_1 < x_2) := by
  sorry

/-- **Paper 78 Theorem E (Full `[0, 1]` Continuous Symmetric Boxcar Mixture Identity)**:
`R_lin(s) = ∫_0^1 4 θ^3 * ((1/θ) * max 0 (1 - |s|/θ)) dθ` for all `|s| ≤ 1`. -/
public theorem theorem_E_boxcar_mixture_full (s : ℝ) (hs : |s| ≤ 1) :
    ∫ θ in Set.Icc (0 : ℝ) 1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) =
      (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) := by
  sorry

/-- **Paper 78 Theorem E (Convex Weights Sum to 1)**:
`∑_{j=1}^K p_j = 1` for every `K ≥ 1`. -/
public theorem theorem_E_discrete_weights_sum_Icc {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, discreteBoxcarWeight K j = 1 := by
  sorry

/-- **Paper 78 Theorem E (Exact Discrete Energy)**:
`R^{(K)}(0) = 4 K^2 / (3 K^2 + 1)` for every `K ≥ 1`. -/
public theorem theorem_E_discrete_energy {K : ℕ} (hK : 1 ≤ K) :
    discreteBoxcarR K 0 = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
  sorry

/-- **Paper 78 Theorem E (Global Pointwise Lower Bound)**:
For every `K ≥ 1` and every `s ∈ [0, 1]`,
`(3 K^2 / (3 K^2 + 1)) * R_lin(s) ≤ R^{(K)}(s)`. -/
public theorem theorem_E_discrete_pointwise_lb {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s ≤ discreteBoxcarR K s := by
  sorry

/-- **Paper 78 Theorem E (Asymptotic Convergence of Leading Discrete Boxcar Constant)**:
The leading `K`-atom boxcar constant `2 * √(a_K * (2/3) * ((3 K^2 + 1) / (3 K^2))^2)`
converges to `4 * √2 / 3` as `K → ∞`. -/
public theorem theorem_E_discrete_constant_tendsto :
    Tendsto (fun K : ℕ =>
      2 * Real.sqrt ((4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) *
        ((2 / 3 : ℝ) * ((3 * (K : ℝ) ^ 2 + 1) / (3 * (K : ℝ) ^ 2)) ^ 2)))
      atTop (nhds (4 * Real.sqrt 2 / 3)) := by
  sorry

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
        2 * Real.sqrt (α * β) < 4 * Real.sqrt 2 / 3 + ε := by
  sorry

/-- **Paper 78 Theorem E(2) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 2)**:
Under both atomwise symmetry and symmetry in expectation,
`x_3 = 4 * √2 / 3`, `x_3_exp = 4 * √2 / 3`, `¬ (x_1 < x_3)`, and `¬ (x_1 < x_3_exp)`. -/
public theorem disproof_cot_conj_7_1_part2 :
    x_3 = 4 * Real.sqrt 2 / 3 ∧
    x_3_exp = 4 * Real.sqrt 2 / 3 ∧
    ¬ (x_1 < x_3) ∧
    ¬ (x_1 < x_3_exp) := by
  sorry

/-- **Paper 78 Theorem E(2) (Affirmative Resolution of Akwei Open Question (i))**:
Every discrete symmetric Hou-Zhao certificate satisfies `a * b ≥ 8 / 9` and
`√(a * b) ≥ 2 * √2 / 3`, and the infimum `gammaStarSym` equals `2 * √2 / 3`. -/
public theorem resolution_akwei_open_question_i :
    (∀ a b : ℝ, IsDiscreteSymmetricHZCert a b →
      8 / 9 ≤ a * b ∧ 2 * Real.sqrt 2 / 3 ≤ Real.sqrt (a * b)) ∧
    gammaStarSym = 2 * Real.sqrt 2 / 3 := by
  sorry

end Erdos30
