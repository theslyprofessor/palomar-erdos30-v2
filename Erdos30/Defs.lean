module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shared Public Definitions for `palomar-erdos30-v2`

Exact mirror of the public definitions in `Challenge.lean` (without importing `Challenge`).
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

/-- Exact witness predicate for Carter-O'Bryant-Tao Definition 2.1 (`arXiv:2610.36207v1`). -/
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

/-- Discrete symmetric Hou-Zhao vector-valued smoothing certificate (Akwei Section 6.4). -/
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

end Erdos30
