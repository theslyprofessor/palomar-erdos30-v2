module

public import Erdos30.TheoremE1

/-!
# Paper 78 Theorem E(2): Atomwise-Symmetric `K`-Atom Boxcar Strong WT-Triples, Disproof of COT Conjecture 7.1 Part 2, and Affirmative Resolution of Akwei Open Question (i) (`Erdos30.TheoremE2`)

Constructs for every `K ≥ 1`:
1. The `K`-atom centered symmetric boxcar mixture `(symP K, symF K)` with exact autocorrelation
   `discreteBoxcarR K` and energy `a_K = 4 K^2 / (3 K^2 + 1)`.
2. Repaired nonnegative boundary profiles `hatOmega K j` on `[0, L]` (`L = K + 4`) satisfying
   exact covering for all `u ≥ 0` and cost `b_{K, L} ≤ 2 / 3 + C / K`.
3. Explicit atomwise-symmetric strong WT-triples (`theorem_E2_symmetric_wt_witness`), proving
   `x_3 = 4 * √2 / 3`, `x_3_exp = 4 * √2 / 3`, `¬ (x_1 < x_3)`, and `¬ (x_1 < x_3_exp)`
   (`disproof_cot_conj_7_1_part2`).
4. Explicit discrete symmetric Hou-Zhao certificates at resolution `m = 2 K` with zero interior
   discretization error and Jensen-bounded discrete boundary energy `b ≤ b_{K, L}`, proving
   `gammaStarSym = 2 * √2 / 3` (`resolution_akwei_open_question_i`).
-/

@[expose] public section

namespace Erdos30

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ## Section 1: Open Centered Symmetric Boxcars & Exact Autocorrelation -/

/-- Open centered symmetric boxcar of width `θ > 0` on `(0, 1)`:
`symBoxcar θ x = 1 / θ` on `((1 - θ)/2, (1 + θ)/2)` and `0` otherwise.
Satisfies exact pointwise symmetry `symBoxcar θ (1 - x) = symBoxcar θ x` and vanishes at `0` and `1`. -/
noncomputable def symBoxcar (θ x : ℝ) : ℝ :=
  if (1 - θ) / 2 < x ∧ x < (1 + θ) / 2 then 1 / θ else 0

/-- `K`-atom probability weight `p_j` indexed by `j : Fin K` (atom width `(j + 1) / K`). -/
noncomputable def symP (K : ℕ) (j : Fin K) : ℝ :=
  discreteBoxcarWeight K (j.1 + 1)

/-- `K`-atom centered symmetric boxcar `f_{(j + 1)/K}` on `(0, 1)`. -/
noncomputable def symF (K : ℕ) (j : Fin K) (x : ℝ) : ℝ :=
  symBoxcar (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) x

lemma symP_pos {K : ℕ} (hK : 1 ≤ K) (j : Fin K) : 0 < symP K j :=
  discreteBoxcarWeight_pos hK (by omega) (by omega)

lemma symP_nonneg {K : ℕ} (hK : 1 ≤ K) (j : Fin K) : 0 ≤ symP K j :=
  le_of_lt (symP_pos hK j)

lemma symP_sum {K : ℕ} (hK : 1 ≤ K) : ∑ j : Fin K, symP K j = 1 := by
  have hbij : ∑ j : Fin K, symP K j = ∑ m ∈ Finset.Icc 1 K, discreteBoxcarWeight K m := by
    refine Finset.sum_nbij (fun j : Fin K => j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; dsimp only at h; exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    · intro j _; rfl
  rw [hbij]
  exact theorem_E_discrete_weights_sum_Icc_proof hK

lemma symBoxcar_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ symBoxcar θ x := by
  unfold symBoxcar; split_ifs <;> positivity

lemma symBoxcar_sym (θ x : ℝ) : symBoxcar θ (1 - x) = symBoxcar θ x := by
  unfold symBoxcar
  have hiff : ((1 - θ) / 2 < 1 - x ∧ 1 - x < (1 + θ) / 2) ↔ ((1 - θ) / 2 < x ∧ x < (1 + θ) / 2) := by
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  simp [hiff]

lemma symBoxcar_supp {θ : ℝ} (hθ1 : θ ≤ 1) {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    symBoxcar θ x = 0 := by
  unfold symBoxcar
  have hnot : ¬ ((1 - θ) / 2 < x ∧ x < (1 + θ) / 2) := fun h =>
    hx ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [hnot]

lemma symBoxcar_measurable (θ : ℝ) : Measurable (symBoxcar θ) := by
  unfold symBoxcar
  exact Measurable.ite (measurableSet_Ioo : MeasurableSet (Set.Ioo ((1 - θ) / 2) ((1 + θ) / 2)))
    measurable_const measurable_const

lemma symBoxcar_integrable (θ : ℝ) :
    Integrable (symBoxcar θ) volume ∧ Integrable (fun x => (symBoxcar θ x) ^ 2) volume := by
  have heq1 : symBoxcar θ = Set.indicator (Set.Ioo ((1 - θ) / 2) ((1 + θ) / 2)) (fun _ => 1 / θ) := by
    ext x; by_cases h : (1 - θ) / 2 < x ∧ x < (1 + θ) / 2 <;> simp [symBoxcar, Set.mem_Ioo, h]
  have heq2 : (fun x => (symBoxcar θ x) ^ 2) =
      Set.indicator (Set.Ioo ((1 - θ) / 2) ((1 + θ) / 2)) (fun _ => (1 / θ) ^ 2) := by
    ext x; by_cases h : (1 - θ) / 2 < x ∧ x < (1 + θ) / 2 <;> simp [symBoxcar, Set.mem_Ioo, h]
  refine ⟨?_, ?_⟩
  · rw [heq1, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  · rw [heq2, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)

lemma symBoxcar_mass {θ : ℝ} (hθ : 0 < θ) : ∫ x, symBoxcar θ x = 1 := by
  have heq : symBoxcar θ = Set.indicator (Set.Ioo ((1 - θ) / 2) ((1 + θ) / 2)) (fun _ => 1 / θ) := by
    ext x; by_cases h : (1 - θ) / 2 < x ∧ x < (1 + θ) / 2 <;> simp [symBoxcar, Set.mem_Ioo, h]
  rw [heq, integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (by linarith)]
  field_simp [ne_of_gt hθ]; ring

lemma symBoxcar_energy {θ : ℝ} (hθ : 0 < θ) : ∫ x, (symBoxcar θ x) ^ 2 = 1 / θ := by
  have heq : (fun x => (symBoxcar θ x) ^ 2) =
      Set.indicator (Set.Ioo ((1 - θ) / 2) ((1 + θ) / 2)) (fun _ => (1 / θ) ^ 2) := by
    ext x; by_cases h : (1 - θ) / 2 < x ∧ x < (1 + θ) / 2 <;> simp [symBoxcar, Set.mem_Ioo, h]
  rw [heq, integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (by linarith)]
  field_simp [ne_of_gt hθ]; ring

lemma symF_meas (K : ℕ) (j : Fin K) : Measurable (symF K j) :=
  symBoxcar_measurable _

lemma symF_int (K : ℕ) (j : Fin K) :
    Integrable (symF K j) volume ∧ Integrable (fun x => (symF K j x) ^ 2) volume :=
  symBoxcar_integrable _

lemma symF_nonneg {K : ℕ} (hK : 1 ≤ K) (j : Fin K) (x : ℝ) : 0 ≤ symF K j x := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  exact symBoxcar_nonneg (by positivity) x

lemma symF_supp_Icc {K : ℕ} (hK : 1 ≤ K) (j : Fin K) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    symF K j x = 0 := by
  have hθ1 : ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < K by omega))]
    exact_mod_cast (show j.1 + 1 ≤ K by omega)
  exact symBoxcar_supp hθ1 (fun h => hx ⟨le_of_lt h.1, le_of_lt h.2⟩)

lemma symF_mass {K : ℕ} (hK : 1 ≤ K) (j : Fin K) : ∫ x, symF K j x = 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  exact symBoxcar_mass (by positivity)

lemma symF_energy {K : ℕ} (hK : 1 ≤ K) (j : Fin K) :
    ∫ x, (symF K j x) ^ 2 = 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  exact symBoxcar_energy (by positivity)

lemma symF_psiDual_int (K : ℕ) (j : Fin K) :
    IntegrableOn (psiDual 1 (symF K j)) (Set.Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun z => (psiDual 1 (symF K j) z) ^ 2) (Set.Ici (0 : ℝ)) volume :=
  psiDual_integrableOn_Ici (w := 1) (by norm_num) (symF_meas K j) (symF_int K j).1 (symF_int K j).2

lemma linAutocorr_measurable : Measurable linAutocorr := by
  unfold linAutocorr
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (by fun_prop : Continuous (fun s : ℝ => (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|))).measurable
    measurable_const

/-- Exact autocorrelation of the centered symmetric boxcar:
`autocorr (symBoxcar θ) s = (1 / θ) * max 0 (1 - |s| / θ)`. -/
lemma symBoxcar_autocorr {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    autocorr (symBoxcar θ) s = (1 / θ) * max 0 (1 - |s| / θ) := by
  have hθne : θ ≠ 0 := ne_of_gt hθ
  set lo : ℝ := max ((1 - θ) / 2) ((1 - θ) / 2 + s)
  set hi : ℝ := min ((1 + θ) / 2) ((1 + θ) / 2 + s)
  have hprod : (fun y => symBoxcar θ y * symBoxcar θ (y - s)) =
      Set.indicator (Set.Ioo lo hi) (fun _ => (1 / θ) ^ 2) := by
    ext y
    have hiff : (((1 - θ) / 2 < y ∧ y < (1 + θ) / 2) ∧ ((1 - θ) / 2 < y - s ∧ y - s < (1 + θ) / 2)) ↔
        (lo < y ∧ y < hi) := by
      dsimp only [lo, hi]
      rw [max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
    by_cases h : lo < y ∧ y < hi
    · have h' := hiff.mpr h
      simp [symBoxcar, Set.mem_Ioo, h, h'.1, h'.2, sq]
    · simp only [Set.indicator_of_notMem (show y ∉ Set.Ioo lo hi from h), symBoxcar]
      split_ifs with h1 h2
      · exfalso; exact h (hiff.mp ⟨h1, h2⟩)
      · simp
      · simp
      · simp
  unfold autocorr
  rw [hprod, integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const, smul_eq_mul]
  have hlen : hi - lo = θ - |s| := by
    dsimp only [lo, hi]
    rcases le_total s 0 with hs | hs
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos hs]; ring
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg hs]; ring
  rcases le_total lo hi with hle | hge
  · rw [Real.volume_real_Ioo_of_le hle, hlen]
    have hpos : 0 ≤ 1 - |s| / θ := by rw [sub_nonneg, div_le_one hθ]; linarith
    rw [max_eq_right hpos]
    field_simp [hθne]
  · rw [Set.Ioo_eq_empty (not_lt.mpr hge)]
    simp only [Measure.real, measure_empty, ENNReal.toReal_zero, zero_mul]
    have hneg : 1 - |s| / θ ≤ 0 := by rw [sub_nonpos, one_le_div hθ]; linarith
    rw [max_eq_left hneg, mul_zero]

lemma symF_mixed_autocorr {K : ℕ} (hK : 1 ≤ K) (s : ℝ) :
    ∑ j : Fin K, symP K j * autocorr (symF K j) s = discreteBoxcarR K s := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hbij : ∑ j : Fin K, symP K j * autocorr (symF K j) s =
      ∑ m ∈ Finset.Icc 1 K, discreteBoxcarWeight K m * (((K : ℝ) / m) * max 0 (1 - |s| * (K : ℝ) / m)) := by
    refine Finset.sum_nbij (fun j : Fin K => j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; dsimp only at h; exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    · intro j _
      have hθ : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
      change discreteBoxcarWeight K (j.1 + 1) * autocorr (symBoxcar (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) s = _
      rw [symBoxcar_autocorr hθ s]
      congr 1
      have h1 : 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) = (K : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hKr, show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have h2 : |s| / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) = |s| * (K : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hKr, show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [h1, h2]
  exact hbij

lemma symF_mixed_energy {K : ℕ} (hK : 1 ≤ K) :
    ∑ j : Fin K, symP K j * ∫ x, (symF K j x) ^ 2 = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
  have h := symF_mixed_autocorr hK 0
  simp_rw [autocorr_zero] at h
  rw [h]
  exact theorem_E_discrete_energy_proof hK

/-! ## Section 2: Pointwise Upper Error Bound `|R^{(K)}(s) - R_lin(s)| ≤ 1 / K^2` -/

lemma discreteBoxcarR_even (K : ℕ) (s : ℝ) : discreteBoxcarR K (-s) = discreteBoxcarR K s := by
  unfold discreteBoxcarR; simp [abs_neg]

lemma discreteBoxcarR_zero_of_abs_ge_one {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : 1 ≤ |s|) :
    discreteBoxcarR K s = 0 := by
  unfold discreteBoxcarR
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj.2
  have hle : 1 - |s| * (K : ℝ) / (j : ℝ) ≤ 0 := by
    rw [sub_nonpos, one_le_div hjr]; nlinarith
  rw [max_eq_left hle, mul_zero, mul_zero]

/-- Exact piecewise-linear interpolation error bound:
`|R^{(K)}(s) - R_lin(s)| ≤ 1 / K^2` for all `K ≥ 1` and all `s ∈ ℝ`. -/
lemma discreteBoxcarR_sub_linAutocorr_abs_le {K : ℕ} (hK : 1 ≤ K) (s : ℝ) :
    |discreteBoxcarR K s - linAutocorr s| ≤ 1 / (K : ℝ) ^ 2 := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  -- Reduce to `s ≥ 0` by evenness
  wlog hs0 : 0 ≤ s generalizing s
  · have h := this (-s) (by linarith)
    rwa [discreteBoxcarR_even, linAutocorr_even] at h
  by_cases hs1 : 1 ≤ s
  · rw [discreteBoxcarR_zero_of_abs_ge_one hK (by rwa [abs_of_nonneg hs0])]
    by_cases hseq : s = 1
    · subst hseq
      have hlin1 : linAutocorr 1 = 0 := by unfold linAutocorr; norm_num
      rw [hlin1, sub_zero, abs_zero]; positivity
    · have hgt : 1 < |s| := by rw [abs_of_nonneg hs0]; exact lt_of_le_of_ne hs1 (Ne.symm hseq)
      have hlin0 : linAutocorr s = 0 := by unfold linAutocorr; simp only [not_le.mpr hgt, ↓reduceIte]
      rw [hlin0, sub_zero, abs_zero]; positivity
  push Not at hs1
  -- `0 ≤ s < 1`: locate knot interval `[m/K, (m+1)/K]` with `m = ⌊K s⌋ < K`
  set m : ℕ := Nat.floor ((K : ℝ) * s)
  have hm_lt : m < K := by
    rw [Nat.floor_lt (mul_nonneg (le_of_lt hKpos) hs0)]; nlinarith
  have hm_le : (m : ℝ) ≤ (K : ℝ) * s := Nat.floor_le (mul_nonneg (le_of_lt hKpos) hs0)
  have hm_ub : (K : ℝ) * s < (m : ℝ) + 1 := Nat.lt_floor_add_one ((K : ℝ) * s)
  set t : ℝ := (K : ℝ) * s - (m : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  set a : ℝ := (m : ℝ) / (K : ℝ)
  set b : ℝ := ((m + 1 : ℕ) : ℝ) / (K : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [div_le_one hKpos]; exact_mod_cast (show m + 1 ≤ K by omega)
  have hs_aff : s = (1 - t) * a + t * b := by
    dsimp [a, b, t]; push_cast; field_simp [hKne]; ring
  -- `discreteBoxcarR K` is affine on `[a, b]`!
  have hR_aff : discreteBoxcarR K s = (1 - t) * discreteBoxcarR K a + t * discreteBoxcarR K b := by
    unfold discreteBoxcarR
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    rw [abs_of_nonneg hs0, abs_of_nonneg ha0, abs_of_nonneg (by positivity : 0 ≤ b)]
    by_cases hjm : j ≤ m
    · have h1 : 1 - s * (K : ℝ) / (j : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hjpos]
        have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        nlinarith
      have h2 : 1 - a * (K : ℝ) / (j : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hjpos]
        have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        dsimp [a]; field_simp [hKne]; linarith
      have h3 : 1 - b * (K : ℝ) / (j : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hjpos]
        have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        dsimp [b]; push_cast; field_simp [hKne]; linarith
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]; ring
    · push Not at hjm
      have h1 : 0 ≤ 1 - s * (K : ℝ) / (j : ℝ) := by
        rw [sub_nonneg, div_le_one hjpos]
        have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjm
        nlinarith
      have h2 : 0 ≤ 1 - a * (K : ℝ) / (j : ℝ) := by
        rw [sub_nonneg, div_le_one hjpos]
        have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjm
        dsimp [a]; field_simp [hKne]; linarith
      have h3 : 0 ≤ 1 - b * (K : ℝ) / (j : ℝ) := by
        rw [sub_nonneg, div_le_one hjpos]
        have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjm
        dsimp [b]; push_cast; field_simp [hKne]; linarith
      rw [max_eq_right h1, max_eq_right h2, max_eq_right h3, hs_aff]
      ring
  have hka := theorem_E_discrete_knot_exact hK (le_of_lt hm_lt)
  have hkb := theorem_E_discrete_knot_exact hK (show m + 1 ≤ K by omega)
  have hq : ∀ u ∈ Set.Icc (0 : ℝ) 1, linAutocorr u = 4 / 3 - 2 * u + (2 / 3 : ℝ) * u ^ 3 := by
    intro u hu; unfold linAutocorr
    simp only [abs_of_nonneg hu.1, hu.2, ↓reduceIte]; ring
  have hqa := hq a ⟨ha0, by linarith [hb1, show a ≤ b by dsimp [a, b]; push_cast; gcongr; linarith]⟩
  have hqb := hq b ⟨by positivity, hb1⟩
  have hqs := hq s ⟨hs0, le_of_lt hs1⟩
  have hcubic : (1 - t) * linAutocorr a + t * linAutocorr b - linAutocorr s =
      (2 / 3 : ℝ) * t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b) := by
    rw [hqa, hqb, hqs, hs_aff]; ring
  have hba : b - a = 1 / (K : ℝ) := by dsimp [a, b]; push_cast; field_simp [hKne]; ring
  have hinterp_ub : (1 - t) * linAutocorr a + t * linAutocorr b - linAutocorr s ≤ 1 / (2 * (K : ℝ) ^ 2) := by
    rw [hcubic, hba]
    have ht_prod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one hKpos]; exact_mod_cast le_of_lt hm_lt
    have hab_bd : (2 - t) * a + (1 + t) * b ≤ 3 := by nlinarith [ha0, ha1, hb1, ht0, ht1]
    have hnn1 : 0 ≤ (2 / 3 : ℝ) * t * (1 - t) * (1 / (K : ℝ)) ^ 2 := by positivity
    have hnn2 : 0 ≤ (2 - t) * a + (1 + t) * b :=
      add_nonneg (mul_nonneg (by linarith) ha0) (mul_nonneg (by linarith) hb0)
    have hstep1 : (2 / 3 : ℝ) * t * (1 - t) * (1 / (K : ℝ)) ^ 2 * ((2 - t) * a + (1 + t) * b) ≤
        (2 / 3 : ℝ) * t * (1 - t) * (1 / (K : ℝ)) ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hab_bd hnn1
    have hstep2 : (2 / 3 : ℝ) * t * (1 - t) * (1 / (K : ℝ)) ^ 2 * 3 = 2 * (t * (1 - t)) * (1 / (K : ℝ) ^ 2) := by
      field_simp [hKne]
    rw [hstep2] at hstep1
    have hstep3 : 2 * (t * (1 - t)) * (1 / (K : ℝ) ^ 2) ≤ 2 * (1 / 4) * (1 / (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [ht_prod]) (by positivity)
    have hstep4 : 2 * (1 / 4 : ℝ) * (1 / (K : ℝ) ^ 2) = 1 / (2 * (K : ℝ) ^ 2) := by
      field_simp [hKne]; norm_num
    linarith [hstep1, hstep3, hstep4]
  have hlb := theorem_E_discrete_pointwise_lb_proof hK hs0 (le_of_lt hs1)
  have hR_le : discreteBoxcarR K s ≤ (1 - t) * linAutocorr a + t * linAutocorr b := by
    rw [hR_aff, hka, hkb]
    have hfrac : 3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h1 : 0 ≤ (1 - t) * linAutocorr a := mul_nonneg (by linarith) (linAutocorr_nonneg a)
    have h2 : 0 ≤ t * linAutocorr b := mul_nonneg ht0 (linAutocorr_nonneg b)
    have hcomb : (1 - t) * (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) * linAutocorr a) +
        t * (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) * linAutocorr b) =
        (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * ((1 - t) * linAutocorr a + t * linAutocorr b) := by ring
    rw [hcomb]
    have hmul := mul_le_mul_of_nonneg_right hfrac (add_nonneg h1 h2)
    linarith [hmul]
  rw [abs_le]
  constructor
  · have hlin_le : linAutocorr s ≤ 4 / 3 := linAutocorr_le_four_thirds s
    have hdiff_lb : -(1 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s ≤ discreteBoxcarR K s - linAutocorr s := by
      have h1 : (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s - linAutocorr s =
          -(1 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s := by
        field_simp [show (3 * (K : ℝ) ^ 2 + 1) ≠ 0 by positivity]; ring
      linarith [hlb, h1]
    have hbound1 : -(1 / (K : ℝ) ^ 2) ≤ -(1 / (3 * (K : ℝ) ^ 2 + 1)) * (4 / 3) := by
      rw [neg_mul, neg_le_neg_iff]
      rw [show 1 / (3 * (K : ℝ) ^ 2 + 1) * (4 / 3) = 4 / (3 * (3 * (K : ℝ) ^ 2 + 1)) by
        field_simp [show (3 * (K : ℝ) ^ 2 + 1) ≠ 0 by positivity]]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hKsq : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hKr
      linarith [hKsq]
    have hbound2 : -(1 / (3 * (K : ℝ) ^ 2 + 1)) * (4 / 3) ≤ -(1 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s := by
      have hnn : (0 : ℝ) ≤ 1 / (3 * (K : ℝ) ^ 2 + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlin_le hnn
      linarith [hmul]
    linarith [hdiff_lb, hbound1, hbound2]
  · have hhalf : 1 / (2 * (K : ℝ) ^ 2) ≤ 1 / (K : ℝ) ^ 2 := by
      have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKpos 2
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hKsq) hKsq]
      linarith
    exact le_trans (sub_le_sub_right hR_le _) (le_trans hinterp_ub hhalf)

/-! ## Section 3: Raw Renewal Profiles `rawOmega`, Covering, and Cost Bound -/

/-- Raw nonnegative boundary profile `ω̃_j(z) = 1 + ψ_{1, f_j}(z) = (1/4)(μ_1 * f_j)(z)`. -/
noncomputable def rawOmega (K : ℕ) (j : Fin K) (z : ℝ) : ℝ :=
  1 + psiDual 1 (symF K j) z

/-- Exact convolution identity for `1 + psiDual 1 φ`:
for any measurable `φ ∈ L^1 ∩ L^2` supported on `[0, 1]` with `∫ φ = 1` and any `u ≥ 0`,
`∫_0^1 φ(x) (1 + psiDual 1 φ (u + x)) dx = (1/2) autocorr φ u + (1/2) ∫_{-1}^1 1_{s ≤ u} r(u - s) autocorr φ s ds`. -/
lemma rawOmega_covering_formula {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ volume)
    (hφ_sq : Integrable (fun x => (φ x) ^ 2) volume)
    (hφ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → φ x = 0)
    (hφ_mass : ∫ x, φ x = 1) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Set.Icc (0 : ℝ) 1, φ x * (1 + psiDual 1 φ (u + x))) =
      (1 / 2 : ℝ) * autocorr φ u +
      (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * autocorr φ s else 0) := by
  have hcongr : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      φ x * (1 + psiDual 1 φ (u + x)) =
      (1 / 2 : ℝ) * (φ x * φ (u + x)) +
      (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1, (if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0) := by
    intro x hx
    have h2 := two_mul_one_add_psiDual (w := 1) hφ_int hφ_supp hφ_mass (by linarith [hx.1] : 0 ≤ u + x)
    simp only [one_mul, div_one] at h2
    have h1 : 1 + psiDual 1 φ (u + x) =
        (1 / 2 : ℝ) * φ (u + x) +
        (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1, (if y ≤ u + x then renewalR (u + x - y) * φ y else 0) := by
      linarith
    rw [h1, mul_add, ← mul_assoc, ← mul_assoc, show φ x * (1 / 2 : ℝ) = (1 / 2 : ℝ) * φ x by ring,
      mul_assoc, mul_assoc, ← MeasureTheory.integral_const_mul]
    congr 2; congr 1; ext y; split_ifs <;> ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr]
  have hint1 : IntegrableOn (fun x => (1 / 2 : ℝ) * (φ x * φ (u + x))) (Set.Icc (0 : ℝ) 1) volume :=
    ((integrable_mul_of_sq_integrable hφ_int (hφ_int.comp_add_left u) hφ_sq (hφ_sq.comp_add_left u)).const_mul _).integrableOn
  have hprod : Integrable (fun p : ℝ × ℝ =>
        if p.2 ≤ u + p.1 then renewalR (u + p.1 - p.2) * φ p.1 * φ p.2 else 0)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    refine ((hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn).const_mul 3).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_snd (measurable_const.add measurable_fst))
        (((renewalR_measurable.comp ((measurable_const.add measurable_fst).sub measurable_snd)).mul
          (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp measurable_snd))
        measurable_const).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs]; split_ifs with hle
      · rw [abs_mul, abs_mul]
        have hR0 := renewalR_ge_one (by linarith : 0 ≤ u + p.1 - p.2)
        have hR3 := renewalR_le_three (by linarith : 0 ≤ u + p.1 - p.2)
        rw [abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2))]
      · rw [abs_zero]; positivity
  have hint2 : IntegrableOn (fun x => (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1,
        if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0) (Set.Icc (0 : ℝ) 1) volume :=
    hprod.integral_prod_left.const_mul (1 / 2)
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  congr 1
  · congr 1
    rw [autocorr_eq_shift]
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx, add_comm]
    · simp [hx, hφ_supp x hx]
  · congr 1
    -- Substitute `s = y - x` (`y = x + s`) in the inner integral and swap `x` and `s`!
    have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in Set.Icc (0 : ℝ) 1, if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0) =
        ∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * φ x * φ (x + s) else 0 := by
      intro x hx
      have hfull : (∫ y in Set.Icc (0 : ℝ) 1, if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0) =
          ∫ y, if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0 := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; ext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy, hφ_supp]
      rw [hfull]
      have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun y => if y ≤ u + x then renewalR (u + x - y) * φ x * φ y else 0) x
      rw [← htr, ← integral_indicator measurableSet_Icc]
      congr 1; ext s
      have hiff : x + s ≤ u + x ↔ s ≤ u := by constructor <;> intro h <;> linarith
      have hsub : u + x - (x + s) = u - s := by ring
      by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hs, hiff, hsub]
      · simp only [Set.indicator_of_notMem hs, hiff, hsub]
        split_ifs
        · have hxs : x + s ∉ Set.Icc (0 : ℝ) 1 := by
            intro hmem; exact hs ⟨by linarith [hmem.1, hx.2], by linarith [hmem.2, hx.1]⟩
          simp [hφ_supp (x + s) hxs]
        · rfl
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner]
    have hxs_prod : Integrable (fun p : ℝ × ℝ =>
          if p.2 ≤ u then renewalR (u - p.2) * φ p.1 * φ (p.1 + p.2) else 0)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
      rw [MeasureTheory.integrable_prod_iff]
      · refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
          refine ((hφ_int.abs.comp_add_left x).const_mul (3 * |φ x|)).integrableOn.mono' ?_ ?_
          · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
              (((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul measurable_const).mul
                (hφ_meas.comp (measurable_const.add measurable_id)))
              measurable_const).aestronglyMeasurable
          · filter_upwards with s
            rw [Real.norm_eq_abs]; split_ifs with hle
            · rw [abs_mul, abs_mul]
              have hR0 := renewalR_ge_one (by linarith : 0 ≤ u - s)
              have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
              rw [abs_of_nonneg (by linarith)]
              nlinarith [mul_nonneg (abs_nonneg (φ x)) (abs_nonneg (φ (x + s)))]
            · rw [abs_zero]; positivity
        · refine (hφ_int.abs.const_mul (3 * ∫ v, |φ v|)).integrableOn.mono' ?_ ?_
          · exact ((Measurable.ite (measurableSet_le measurable_snd measurable_const)
              (((renewalR_measurable.comp (measurable_const.sub measurable_snd)).mul
                (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp (measurable_fst.add measurable_snd)))
              measurable_const).norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
            have hle1 : ∫ s in Set.Icc (-1 : ℝ) 1, ‖if s ≤ u then renewalR (u - s) * φ x * φ (x + s) else 0‖ ≤
                ∫ s in Set.Icc (-1 : ℝ) 1, 3 * |φ x| * |φ (x + s)| := by
              refine MeasureTheory.setIntegral_mono_on ?_
                ((hφ_int.abs.comp_add_left x).const_mul (3 * |φ x|)).integrableOn measurableSet_Icc ?_
              · refine ((hφ_int.abs.comp_add_left x).const_mul (3 * |φ x|)).integrableOn.mono' ?_ ?_
                · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
                    (((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul measurable_const).mul
                      (hφ_meas.comp (measurable_const.add measurable_id)))
                    measurable_const).norm.aestronglyMeasurable
                · filter_upwards with s
                  rw [norm_norm, Real.norm_eq_abs]; split_ifs with hle
                  · rw [abs_mul, abs_mul]
                    have hR0 := renewalR_ge_one (by linarith : 0 ≤ u - s)
                    have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
                    rw [abs_of_nonneg (by linarith)]
                    nlinarith [mul_nonneg (abs_nonneg (φ x)) (abs_nonneg (φ (x + s)))]
                  · rw [abs_zero]; positivity
              · intro s _
                rw [Real.norm_eq_abs]; split_ifs with hle
                · rw [abs_mul, abs_mul]
                  have hR0 := renewalR_ge_one (by linarith : 0 ≤ u - s)
                  have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
                  rw [abs_of_nonneg (by linarith)]
                  nlinarith [mul_nonneg (abs_nonneg (φ x)) (abs_nonneg (φ (x + s)))]
                · rw [abs_zero]; positivity
            have hle2 : ∫ s in Set.Icc (-1 : ℝ) 1, 3 * |φ x| * |φ (x + s)| ≤ 3 * |φ x| * ∫ v, |φ v| := by
              rw [MeasureTheory.integral_const_mul]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc ∫ s in Set.Icc (-1 : ℝ) 1, |φ (x + s)|
                  ≤ ∫ s, |φ (x + s)| :=
                    MeasureTheory.setIntegral_le_integral (hφ_int.abs.comp_add_left x)
                      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                _ = ∫ v, |φ v| := MeasureTheory.integral_add_left_eq_self (μ := volume) (fun v => |φ v|) x
            linarith
      · exact (Measurable.ite (measurableSet_le measurable_snd measurable_const)
          (((renewalR_measurable.comp (measurable_const.sub measurable_snd)).mul
            (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp (measurable_fst.add measurable_snd)))
          measurable_const).aestronglyMeasurable
    rw [MeasureTheory.integral_integral_swap hxs_prod]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
    split_ifs with hsu
    · have hfac : (fun x => renewalR (u - s) * φ x * φ (x + s)) =
          fun x => renewalR (u - s) * (φ x * φ (x + s)) := by ext x; ring
      rw [hfac, MeasureTheory.integral_const_mul, autocorr_eq_shift]
      congr 1; rw [← integral_indicator measurableSet_Icc]
      congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hφ_supp]
    · simp

/-- Exact renewal covering identity for `linAutocorr`:
`(1/2) R_lin(u) + (1/2) ∫_{-1}^1 1_{s ≤ u} r(u - s) R_lin(s) ds = 1` for every `u ≥ 0`. -/
lemma linAutocorr_renewal_identity {u : ℝ} (hu : 0 ≤ u) :
    (1 / 2 : ℝ) * linAutocorr u +
    (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * linAutocorr s else 0) = 1 := by
  let ρL : ℝ → ℝ := fun x => if 0 ≤ x ∧ x ≤ 1 then 2 * x else 0
  have hρL_meas : Measurable ρL :=
    Measurable.ite (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
      (measurable_const.mul measurable_id) measurable_const
  have hρL_int : Integrable ρL volume := by
    have heq : ρL = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => 2 * x) := by
      ext x; by_cases h : 0 ≤ x ∧ x ≤ 1 <;> simp [ρL, Set.mem_Icc, h]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  have hρL_sq : Integrable (fun x => (ρL x) ^ 2) volume := by
    have heq : (fun x => (ρL x) ^ 2) = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => (2 * x) ^ 2) := by
      ext x; by_cases h : 0 ≤ x ∧ x ≤ 1 <;> simp [ρL, Set.mem_Icc, h]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact ((continuous_const.mul continuous_id).pow 2).continuousOn.integrableOn_Icc
  have hρL_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρL x = 0 := fun x hx => by
    simp [ρL, show ¬ (0 ≤ x ∧ x ≤ 1) from hx]
  have hρL_mass : ∫ x, ρL x = 1 := by
    have heq : ρL = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => 2 * x) := by
      ext x; by_cases h : 0 ≤ x ∧ x ≤ 1 <;> simp [ρL, Set.mem_Icc, h]
    rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      intro x _; convert hasDerivAt_pow 2 x using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hρL_auto : ∀ s : ℝ, autocorr ρL s = linAutocorr s := by
    intro s
    have hrev : (fun x => ρL (1 - x)) = linWindow := by
      ext x; unfold ρL linWindow
      have hiff : (0 ≤ 1 - x ∧ 1 - x ≤ 1) ↔ (0 ≤ x ∧ x ≤ 1) := by
        constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
      by_cases h : 0 ≤ x ∧ x ≤ 1
      · simp only [h, hiff.mpr h]
      · have h1 : ¬ (0 ≤ 1 - x ∧ 1 - x ≤ 1) := fun h' => h (hiff.mp h')
        simp only [h, h1, ↓reduceIte]
    rw [← autocorr_rev s, hrev]
    unfold autocorr
    have heq : (fun y => linWindow y * linWindow (y - s)) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun y => linWindow y * linWindow (y - s)) := by
      ext y; by_cases h : y ∈ Set.Icc (0 : ℝ) 1
      · simp [h]
      · simp [h, linWindow, show ¬ (0 ≤ y ∧ y ≤ 1) from h]
    rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact linWindow_autocorr_exact s
  -- Check `1 + psiDual 1 ρL z = renewalOmega z` for all `z ≥ 0` (except possibly `z = 1` of measure 0)!
  have hpsi_eq : ∀ z ≥ 0, z ≠ 1 → 1 + psiDual 1 ρL z = renewalOmega z := by
    intro z hz hz1
    have h2 := two_mul_one_add_psiDual (w := 1) hρL_int hρL_supp hρL_mass hz
    simp only [one_mul, div_one] at h2
    by_cases hzlt : z < 1
    · have hρz : ρL z = 2 * z := by simp [ρL, hz, le_of_lt hzlt]
      have hint : ∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ z then renewalR (z - x) * ρL x else 0) =
          ∫ x in (0 : ℝ)..z, Real.exp (z - x) * (2 * x) := by
        rw [intervalIntegral.integral_of_le hz, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
        congr 1; ext x
        by_cases hxz : x ∈ Set.Icc (0 : ℝ) z
        · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxz.1, by linarith [hxz.2]⟩
          simp only [Set.indicator_of_mem hx01, Set.indicator_of_mem hxz, hxz.2, ↓reduceIte, ρL,
            hx01.1, hx01.2, and_self]
          rw [renewalR_on_Ico_zero_one (by linarith [hxz.2]) (by linarith [hxz.1])]
        · simp only [Set.indicator_of_notMem hxz]
          by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
          · have hnot : ¬ x ≤ z := fun h => hxz ⟨hx01.1, h⟩
            simp [hx01, hnot]
          · simp [hx01]
      have hval : ∫ x in (0 : ℝ)..z, Real.exp (z - x) * (2 * x) = 2 * Real.exp z - 2 - 2 * z := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) z,
            HasDerivAt (fun t : ℝ => -2 * (t + 1) * Real.exp (z - t)) (Real.exp (z - x) * (2 * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => -2 * (t + 1)) (-2) x := by
            simpa using ((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))).const_mul (-2)
          have h2 : HasDerivAt (fun t : ℝ => Real.exp (z - t)) (-Real.exp (z - x)) x := by
            have hs : HasDerivAt (fun t : ℝ => z - t) (-1) x := by
              simpa [Pi.sub_def] using (hasDerivAt_const x z).sub (hasDerivAt_id' x)
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (z - x)).comp x hs
          have hmul := h1.mul h2
          rw [show -2 * Real.exp (z - x) + -2 * (x + 1) * -Real.exp (z - x) =
              Real.exp (z - x) * (2 * x) by ring] at hmul
          exact hmul
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous (fun x : ℝ => Real.exp (z - x) * (2 * x))).intervalIntegrable 0 z)]
        simp [sub_self, Real.exp_zero]; ring
      rw [hρz, hint, hval] at h2
      have hOm : renewalOmega z = Real.exp z - 1 := by
        simp [renewalOmega, renewalR_on_Ico_zero_one hz hzlt]
      linarith
    · have hzgt : 1 < z := lt_of_le_of_ne (not_lt.mp hzlt) (Ne.symm hz1)
      have hρz : ρL z = 0 := hρL_supp z (fun h => by linarith [h.2])
      have hint : ∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ z then renewalR (z - x) * ρL x else 0) =
          2 * ∫ v in (0 : ℝ)..1, (1 - v) * renewalR (z - 1 + v) := by
        have h1 : (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * ρL x else 0) =
            ∫ x in (0 : ℝ)..1, 2 * x * renewalR (z - x) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
          have hxz : x ≤ z := by linarith [hx.2]
          simp [hxz, ρL, hx.1, hx.2]; ring
        rw [h1]
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun v : ℝ => 2 * (1 - v) * renewalR (z - 1 + v)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero, sub_self] at hsub
        have harg : (fun x : ℝ => 2 * (1 - (1 - x)) * renewalR (z - 1 + (1 - x))) =
            fun x => 2 * x * renewalR (z - x) := by
          ext x
          rw [show 1 - (1 - x) = x by ring, show z - 1 + (1 - x) = z - x by ring]
        rw [harg] at hsub
        rw [hsub, ← intervalIntegral.integral_const_mul]
        congr 1; ext v; ring
      have hR_int : IntervalIntegrable (fun v : ℝ => renewalR (z - 1 + v)) volume 0 1 := by
        have := (renewalR_intervalIntegrable (by linarith : (0 : ℝ) ≤ z - 1) (by linarith : (0 : ℝ) ≤ z)).comp_add_left (z - 1)
        simpa using this
      have hvR_int : IntervalIntegrable (fun v : ℝ => v * renewalR (z - 1 + v)) volume 0 1 :=
        hR_int.continuousOn_mul continuous_id.continuousOn
      have hsplit : ∫ v in (0 : ℝ)..1, (1 - v) * renewalR (z - 1 + v) =
          (∫ v in (0 : ℝ)..1, renewalR (z - 1 + v)) - ∫ v in (0 : ℝ)..1, v * renewalR (z - 1 + v) := by
        have heq : (fun v : ℝ => (1 - v) * renewalR (z - 1 + v)) =
            fun v => renewalR (z - 1 + v) - v * renewalR (z - 1 + v) := by ext v; ring
        rw [heq, intervalIntegral.integral_sub hR_int hvR_int]
      have hvolt : ∫ v in (0 : ℝ)..1, renewalR (z - 1 + v) = renewalR z := by
        have htr := intervalIntegral.integral_comp_add_left (f := renewalR) (z - 1) (a := (0 : ℝ)) (b := 1)
        simp only [add_zero, sub_add_cancel] at htr
        rw [htr, ← renewalR_volterra_eq (le_of_lt hzgt)]
      have hcov : ∫ v in (0 : ℝ)..1, v * renewalR (z - 1 + v) = 1 := by
        have htr := intervalIntegral.integral_comp_add_left
          (f := fun t : ℝ => (t - (z - 1)) * renewalR t) (z - 1) (a := (0 : ℝ)) (b := 1)
        simp only [add_zero, add_sub_cancel_left] at htr
        rw [htr]
        exact renewalR_covering_aux (by linarith : (0 : ℝ) ≤ z - 1)
      rw [hρz, hint, hsplit, hvolt, hcov] at h2
      simp only [renewalOmega]
      linarith
  have hraw := rawOmega_covering_formula hρL_meas hρL_int hρL_sq hρL_supp hρL_mass hu
  simp_rw [hρL_auto] at hraw
  rw [← hraw]
  have hae : ∫ x in Set.Icc (0 : ℝ) 1, ρL x * (1 + psiDual 1 ρL (u + x)) =
      ∫ x in (0 : ℝ)..1, 2 * x * renewalOmega (u + x) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 - u := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with x hx hmem
    rw [hpsi_eq (u + x) (by linarith [hmem.1]) (by intro h; exact hx (by linarith))]
    simp [ρL, hmem.1, hmem.2]
  rw [hae]
  have hR_int : IntervalIntegrable (fun x : ℝ => x * renewalR (u + x)) volume 0 1 := by
    have := (renewalR_intervalIntegrable hu (by linarith : (0 : ℝ) ≤ u + 1)).comp_add_left u
    simpa using this.continuousOn_mul continuous_id.continuousOn
  have heq : (fun x : ℝ => 2 * x * renewalOmega (u + x)) = fun x => 2 * (x * renewalR (u + x)) - 2 * x := by
    ext x; simp [renewalOmega]; ring
  rw [heq, intervalIntegral.integral_sub (hR_int.const_mul 2)
      ((by fun_prop : Continuous (fun x : ℝ => 2 * x)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul]
  have hcov_u : ∫ x in (0 : ℝ)..1, x * renewalR (u + x) = 1 := by
    have htr := intervalIntegral.integral_comp_add_left
      (f := fun t : ℝ => (t - u) * renewalR t) u (a := (0 : ℝ)) (b := 1)
    simp only [add_zero, add_sub_cancel_left] at htr
    rw [htr]
    exact renewalR_covering_aux hu
  have h2x : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      intro x _; convert hasDerivAt_pow 2 x using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => 2 * x)).intervalIntegrable 0 1)]
    norm_num
  rw [hcov_u, h2x]; norm_num

/-! ## Section 4: Repaired Truncated Boundary Profile `hatOmega` & Uniform Cost Bound `O(1/K)` -/

/-- Truncation horizon `L(K) = K + 4 ≥ 5`. -/
def symL (K : ℕ) : ℕ := K + 4

/-- Scaling boost `ε_K = 1 / (3 K^2)`. -/
noncomputable def symEps (K : ℕ) : ℝ := 1 / (3 * (K : ℝ) ^ 2)

/-- Exponentially small truncation repair shift `η_K = ((3 - e) / 2) * 2^{-(K + 1)}`. -/
noncomputable def symEta (K : ℕ) : ℝ := ((3 - Real.exp 1) / 2) * (1 / 2 : ℝ) ^ (K + 1)

/-- Repaired nonnegative boundary profile on `[0, ∞)`:
`(1 + ε_K) * rawOmega K j z + η_K` on `[0, L(K)]`, and `1` for `z > L(K)`. -/
noncomputable def hatOmega (K : ℕ) (j : Fin K) (z : ℝ) : ℝ :=
  if 0 ≤ z ∧ z ≤ (symL K : ℝ) then (1 + symEps K) * rawOmega K j z + symEta K else 1

lemma rawOmega_nonneg {K : ℕ} (hK : 1 ≤ K) (j : Fin K) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ rawOmega K j z := by
  have h2 := two_mul_one_add_psiDual (w := 1) (symF_int K j).1
    (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j) hz
  simp only [one_mul, div_one] at h2
  have h1 : 0 ≤ symF K j z := symF_nonneg hK j z
  have hI : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0 := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun x _ => ?_)
    split_ifs with hxz
    · exact mul_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ z - x)]) (symF_nonneg hK j x)
    · rfl
  unfold rawOmega; linarith

lemma rawOmega_tail_bound {K : ℕ} (hK : 1 ≤ K) (j : Fin K) {z : ℝ} (hz : 2 ≤ z) :
    |rawOmega K j z - 1| ≤ ((3 - Real.exp 1) / 2) * (1 / 2 : ℝ) ^ (Nat.floor (z - 2)) := by
  have hsub : rawOmega K j z - 1 = (1 / 2 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 1, renewalG (z - x) * symF K j x := by
    unfold rawOmega psiDual psiF1 psiF2 psiF3
    have hfz : symF K j z = 0 := symF_supp_Icc hK j (fun h => by linarith [h.2])
    have hz1 : ¬ z ≤ 1 := by linarith
    simp only [add_sub_cancel_left, hfz, mul_zero, zero_add, hz1, ↓reduceIte, add_zero, div_one]
    congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    simp [show x ≤ z by linarith [hx.2]]
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  set B : ℝ := (3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (z - 2))
  have hB_nn : 0 ≤ B := by
    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    positivity
  have hint_g : IntegrableOn (fun x => renewalG (z - x) * symF K j x) (Set.Icc (0 : ℝ) 1) volume := by
    refine ((symF_int K j).1.abs.const_mul 1).integrableOn.mono'
      ((renewalG_measurable.comp (measurable_const.sub measurable_id)).mul (symF_meas K j)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := renewalG_abs_le_one (by linarith [hx.2] : 0 ≤ z - x)
    nlinarith [abs_nonneg (symF K j x)]
  have hle : |∫ x in Set.Icc (0 : ℝ) 1, renewalG (z - x) * symF K j x| ≤ B := by
    calc |∫ x in Set.Icc (0 : ℝ) 1, renewalG (z - x) * symF K j x|
        = ‖∫ x in Set.Icc (0 : ℝ) 1, renewalG (z - x) * symF K j x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖renewalG (z - x) * symF K j x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, B * symF K j x := by
          refine MeasureTheory.setIntegral_mono_on hint_g.norm ((symF_int K j).1.const_mul B).integrableOn
            measurableSet_Icc (fun x hx => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
          apply mul_le_mul_of_nonneg_right _ (symF_nonneg hK j x)
          have hd := renewalG_decay (by linarith [hx.2] : 1 ≤ z - x)
          have hfl_le : Nat.floor (z - 2) ≤ Nat.floor (z - x - 1) := Nat.floor_mono (by linarith [hx.2])
          have hpow : (1 / 2 : ℝ) ^ (Nat.floor (z - x - 1)) ≤ (1 / 2 : ℝ) ^ (Nat.floor (z - 2)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl_le
          have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
          exact le_trans hd (mul_le_mul_of_nonneg_left hpow h3e)
      _ = B * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x := MeasureTheory.integral_const_mul _ _
      _ = B := by
          have hmass : ∫ x in Set.Icc (0 : ℝ) 1, symF K j x = 1 := by
            rw [← integral_indicator measurableSet_Icc]
            have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (symF K j) = symF K j := by
              ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
              · exact Set.indicator_of_mem hx _
              · rw [Set.indicator_of_notMem hx, symF_supp_Icc hK j hx]
            rw [heq]; exact symF_mass hK j
          rw [hmass, mul_one]
  linarith

lemma hatOmega_nonneg {K : ℕ} (hK : 1 ≤ K) (j : Fin K) (z : ℝ) : 0 ≤ hatOmega K j z := by
  unfold hatOmega
  split_ifs with hz
  · have h1 := rawOmega_nonneg hK j hz.1
    have h2 : 0 ≤ symEps K := by unfold symEps; positivity
    have h3 : 0 ≤ symEta K := by
      unfold symEta
      have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
      positivity
    nlinarith
  · norm_num

/-- Exact covering of `hatOmega` for EVERY `u ≥ 0`! -/
lemma hatOmega_covering {K : ℕ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x) := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL_ge : (5 : ℝ) ≤ (symL K : ℝ) := by unfold symL; push_cast; linarith
  by_cases huL : u ≤ (symL K : ℝ) - 1
  · -- Case 1: `u ∈ [0, L - 1]`, so `u + x ∈ [0, L]` for all `x ∈ [0, 1]`!
    have hterm_ge : ∀ j : Fin K,
        (1 + symEps K) * (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) ≤
        ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x) := by
      intro j
      have hraw_int : IntegrableOn (fun x => symF K j x * rawOmega K j (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
        have hψ := symF_psiDual_int K j
        have htr : IntegrableOn (fun x => psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
          have h1 : IntegrableOn (psiDual 1 (symF K j)) (Set.Icc u (u + 1)) volume :=
            hψ.1.mono_set (fun z hz => le_trans hu hz.1)
          rw [← integrable_indicator_iff measurableSet_Icc]
          have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => psiDual 1 (symF K j) (u + x)) =
              fun x => Set.indicator (Set.Icc u (u + 1)) (psiDual 1 (symF K j)) (u + x) := by
            ext x
            have hiff : (u + x ∈ Set.Icc u (u + 1)) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
              constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
            by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
            · simp [hx, hiff.mpr hx]
            · simp [hx, show u + x ∉ Set.Icc u (u + 1) from fun h => hx (hiff.mp h)]
          rw [heq]
          exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).comp_add_left u
        have htr1 : IntegrableOn (fun x => rawOmega K j (u + x)) (Set.Icc (0 : ℝ) 1) volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).add htr
        refine (htr1.abs.const_mul (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))).mono'
          ((symF_meas K j).aestronglyMeasurable.mul htr1.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
        have hle : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
          dsimp [symF, symBoxcar]; split_ifs
          · exact le_refl _
          · positivity
        nlinarith [abs_nonneg (rawOmega K j (u + x))]
      have hhat_int : IntegrableOn (fun x => symF K j x * hatOmega K j (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
        refine IntegrableOn.congr_fun
          ((hraw_int.const_mul (1 + symEps K)).add ((symF_int K j).1.const_mul (symEta K)).integrableOn)
          (fun x hx => ?_) measurableSet_Icc
        have hmem : 0 ≤ u + x ∧ u + x ≤ (symL K : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp only [Pi.add_apply, hatOmega, hmem, and_self, ↓reduceIte]; ring
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hraw_int.const_mul (1 + symEps K)) hhat_int measurableSet_Icc (fun x hx => ?_)
      have hmem : 0 ≤ u + x ∧ u + x ≤ (symL K : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hatOmega, hmem, and_self, ↓reduceIte]
      have hfn : 0 ≤ symF K j x := symF_nonneg hK j x
      have heta : 0 ≤ symEta K := by
        unfold symEta
        have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
        positivity
      nlinarith
    have hsum_ge : (1 + symEps K) * (∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) ≤
        ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [show (1 + symEps K) * (symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) =
          symP K j * ((1 + symEps K) * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) by ring]
      exact mul_le_mul_of_nonneg_left (hterm_ge j) (symP_nonneg hK j)
    -- Evaluate `∑_j p_j ∫ f_j(x) rawOmega_j(u + x) dx` via `rawOmega_covering_formula`!
    have hraw_sum : ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x) =
        (1 / 2 : ℝ) * discreteBoxcarR K u +
        (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) := by
      have hterm : ∀ j : Fin K,
          symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x) =
          (1 / 2 : ℝ) * (symP K j * autocorr (symF K j) u) +
          (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * (symP K j * autocorr (symF K j) s) else 0) := by
        intro j
        have hf := rawOmega_covering_formula (symF_meas K j) (symF_int K j).1 (symF_int K j).2
          (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j) hu
        change symP K j * (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * (1 + psiDual 1 (symF K j) (u + x))) = _
        rw [hf, mul_add]
        congr 1
        · ring
        · rw [show symP K j * ((1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1,
              if s ≤ u then renewalR (u - s) * autocorr (symF K j) s else 0) =
            (1 / 2 : ℝ) * (symP K j * ∫ s in Set.Icc (-1 : ℝ) 1,
              if s ≤ u then renewalR (u - s) * autocorr (symF K j) s else 0) by ring,
            ← MeasureTheory.integral_const_mul]
          congr 2; ext s; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, symF_mixed_autocorr hK]
      congr 2
      rw [← integral_finset_sum']
      · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
        split_ifs
        · rw [← Finset.mul_sum, symF_mixed_autocorr hK]
        · simp
      · intro j _
        refine (integrableOn_const (C := 3 * symP K j * (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))))
          (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
            ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul
              (measurable_const.mul (autocorr_continuous (symF_int K j).1 (symF_int K j).2).measurable))
            measurable_const).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
          rw [Real.norm_eq_abs]; split_ifs with hsu
          · rw [abs_mul, abs_mul, abs_of_nonneg (symP_nonneg hK j)]
            have hR0 := renewalR_ge_one (by linarith : 0 ≤ u - s)
            have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
            rw [abs_of_nonneg (by linarith)]
            have hauto := autocorr_abs_le_energy (symF_int K j).1 (symF_int K j).2 s
            rw [symF_energy hK j] at hauto
            have h1 : symP K j * |autocorr (symF K j) s| ≤ symP K j * (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) :=
              mul_le_mul_of_nonneg_left hauto (symP_nonneg hK j)
            have h2 : renewalR (u - s) * (symP K j * |autocorr (symF K j) s|) ≤
                3 * (symP K j * (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))) :=
              mul_le_mul hR3 h1 (mul_nonneg (symP_nonneg hK j) (abs_nonneg _)) (by norm_num)
            linarith
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) (symP_nonneg hK j)) (by positivity)
    -- Compare `(1 + symEps K) * discreteBoxcarR K s ≥ linAutocorr s` for ALL `s ∈ ℝ`!
    have hdom_all : ∀ s : ℝ, linAutocorr s ≤ (1 + symEps K) * discreteBoxcarR K s := by
      intro s
      have hfac : (1 + symEps K) * (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) = 1 := by
        unfold symEps; field_simp [show (K : ℝ) ≠ 0 by positivity, show (3 * (K : ℝ) ^ 2 + 1) ≠ 0 by positivity]
      by_cases hs1 : |s| ≤ 1
      · have hlb := theorem_E_discrete_pointwise_lb_proof hK (abs_nonneg s) hs1
        have h1 : linAutocorr |s| = linAutocorr s := by unfold linAutocorr; simp [abs_abs]
        have h2 : discreteBoxcarR K |s| = discreteBoxcarR K s := by unfold discreteBoxcarR; simp [abs_abs]
        rw [h1, h2] at hlb
        have hmul := mul_le_mul_of_nonneg_left hlb (by unfold symEps; positivity : 0 ≤ 1 + symEps K)
        rw [← mul_assoc, hfac, one_mul] at hmul
        exact hmul
      · have h0 : linAutocorr s = 0 := by unfold linAutocorr; simp [hs1]
        rw [h0]
        refine mul_nonneg (by unfold symEps; positivity) ?_
        unfold discreteBoxcarR
        exact Finset.sum_nonneg (fun j hj => by
          rw [Finset.mem_Icc] at hj
          exact mul_nonneg (le_of_lt (discreteBoxcarWeight_pos hK hj.1 hj.2))
            (mul_nonneg (by positivity) (le_max_left _ _)))
    have hcov_ge_lin : (1 / 2 : ℝ) * linAutocorr u +
        (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * linAutocorr s else 0) ≤
        (1 + symEps K) * (∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) := by
      rw [hraw_sum, mul_add]
      have h1 : (1 / 2 : ℝ) * linAutocorr u ≤ (1 + symEps K) * ((1 / 2 : ℝ) * discreteBoxcarR K u) := by
        have := hdom_all u; linarith
      have h2 : (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * linAutocorr s else 0) ≤
          (1 + symEps K) * ((1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0)) := by
        rw [show (1 + symEps K) * ((1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1,
            if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) =
            (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1,
              (1 + symEps K) * (if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) by
              rw [MeasureTheory.integral_const_mul]; ring]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hintL : IntegrableOn (fun s => if s ≤ u then renewalR (u - s) * linAutocorr s else 0) (Set.Icc (-1 : ℝ) 1) volume := by
          refine (integrableOn_const (C := 4) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
          · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
              ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul linAutocorr_measurable)
              measurable_const).aestronglyMeasurable
          · filter_upwards with s
            rw [Real.norm_eq_abs]; split_ifs with hsu
            · rw [abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)]),
                abs_of_nonneg (linAutocorr_nonneg s)]
              have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
              have hL4 := linAutocorr_le_four_thirds s
              nlinarith [linAutocorr_nonneg s]
            · norm_num
        have hintR : IntegrableOn (fun s => (1 + symEps K) * (if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0))
            (Set.Icc (-1 : ℝ) 1) volume := by
          refine (integrableOn_const (C := (1 + symEps K) * 3 * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)))
            (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
          · have hRK_cont : Continuous (discreteBoxcarR K) := by
              unfold discreteBoxcarR
              exact continuous_finset_sum' _ (fun j _ => continuous_const.mul
                (continuous_const.mul (continuous_const.max (continuous_const.sub ((continuous_abs.mul continuous_const).div_const _)))))
            exact (measurable_const.mul (Measurable.ite (measurableSet_le measurable_id measurable_const)
              ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul hRK_cont.measurable)
              measurable_const)).aestronglyMeasurable
          · filter_upwards with s
            rw [Real.norm_eq_abs]; split_ifs with hsu
            · have hRK_nn : 0 ≤ discreteBoxcarR K s := by
                unfold discreteBoxcarR
                exact Finset.sum_nonneg (fun j hj => by
                  rw [Finset.mem_Icc] at hj
                  exact mul_nonneg (le_of_lt (discreteBoxcarWeight_pos hK hj.1 hj.2))
                    (mul_nonneg (by positivity) (le_max_left _ _)))
              have hRK_le : discreteBoxcarR K s ≤ 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
                rw [← theorem_E_discrete_energy_proof hK]
                unfold discreteBoxcarR
                refine Finset.sum_le_sum (fun j hj => ?_)
                rw [Finset.mem_Icc] at hj
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  (le_of_lt (discreteBoxcarWeight_pos hK hj.1 hj.2))
                simp only [abs_zero, zero_mul, zero_div, sub_zero]
                refine max_le_max_left 0 ?_
                have hnn : 0 ≤ |s| * (K : ℝ) / (j : ℝ) := by positivity
                linarith
              rw [abs_mul, abs_of_nonneg (by unfold symEps; positivity), abs_mul,
                abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)]),
                abs_of_nonneg hRK_nn]
              have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
              have h1 : renewalR (u - s) * discreteBoxcarR K s ≤ 3 * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) :=
                mul_le_mul hR3 hRK_le hRK_nn (by norm_num)
              have h2 := mul_le_mul_of_nonneg_left h1 (by unfold symEps; positivity : 0 ≤ 1 + symEps K)
              linarith
            · rw [mul_zero, abs_zero]; unfold symEps; positivity
        refine MeasureTheory.setIntegral_mono_on hintL hintR measurableSet_Icc (fun s _ => ?_)
        split_ifs with hsu
        · have hR_nn : 0 ≤ renewalR (u - s) := by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)]
          have hd := hdom_all s
          calc renewalR (u - s) * linAutocorr s
              ≤ renewalR (u - s) * ((1 + symEps K) * discreteBoxcarR K s) :=
                mul_le_mul_of_nonneg_left hd hR_nn
            _ = (1 + symEps K) * (renewalR (u - s) * discreteBoxcarR K s) := by ring
        · simp
      linarith
    rw [linAutocorr_renewal_identity hu] at hcov_ge_lin
    linarith
  · -- Case 2: `u > L - 1`, so `hatOmega K j (u + x) ≥ 1` pointwise for EVERY `x ∈ [0, 1]`!
    push Not at huL
    have hpt : ∀ j : Fin K, ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ hatOmega K j (u + x) := by
      intro j x hx
      unfold hatOmega
      split_ifs with hmem
      · have hz_ge : (symL K : ℝ) - 1 ≤ u + x := by linarith [hx.1]
        have hz2 : 2 ≤ u + x := by linarith
        have htail := rawOmega_tail_bound hK j hz2
        have hfl_ge : K + 1 ≤ Nat.floor (u + x - 2) := by
          rw [Nat.le_floor_iff (by linarith)]
          have hsub : ((K + 1 : ℕ) : ℝ) = (symL K : ℝ) - 3 := by unfold symL; push_cast; ring
          linarith
        have hpow : (1 / 2 : ℝ) ^ (Nat.floor (u + x - 2)) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl_ge
        have h3e : 0 ≤ (3 - Real.exp 1) / 2 := by linarith [exp_one_lt]
        have hraw_ge : 1 - symEta K ≤ rawOmega K j (u + x) := by
          have h1 := (abs_le.mp htail).1
          have h2 : ((3 - Real.exp 1) / 2) * (1 / 2 : ℝ) ^ (Nat.floor (u + x - 2)) ≤ symEta K :=
            mul_le_mul_of_nonneg_left hpow h3e
          linarith
        have hraw_nn := rawOmega_nonneg hK j hmem.1
        have heps_nn : 0 ≤ symEps K := by unfold symEps; positivity
        nlinarith
      · exact le_refl 1
    calc (1 : ℝ) = ∑ j : Fin K, symP K j * 1 := by simp [symP_sum hK]
      _ ≤ ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x) := by
          refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (symP_nonneg hK j))
          have hθ : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
          have hθ1 : ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (show j.1 + 1 ≤ K by omega)
          have hmass : ∫ x in Set.Icc (0 : ℝ) 1, symF K j x = 1 := by
            rw [← integral_indicator measurableSet_Icc]
            have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (symF K j) = symF K j := by
              ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
              · exact Set.indicator_of_mem hx _
              · rw [Set.indicator_of_notMem hx, symF_supp_Icc hK j hx]
            rw [heq]; exact symF_mass hK j
          have hhat_int : IntegrableOn (fun x => symF K j x * hatOmega K j (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
            have hψ := symF_psiDual_int K j
            have htr : IntegrableOn (fun x => rawOmega K j (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
              have h1 : IntegrableOn (psiDual 1 (symF K j)) (Set.Icc u (u + 1)) volume :=
                hψ.1.mono_set (fun z hz => le_trans hu hz.1)
              have h2 : IntegrableOn (fun x => psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
                rw [← integrable_indicator_iff measurableSet_Icc]
                have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => psiDual 1 (symF K j) (u + x)) =
                    fun x => Set.indicator (Set.Icc u (u + 1)) (psiDual 1 (symF K j)) (u + x) := by
                  ext x
                  have hiff : (u + x ∈ Set.Icc u (u + 1)) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
                    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
                  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
                  · simp [hx, hiff.mpr hx]
                  · simp [hx, show u + x ∉ Set.Icc u (u + 1) from fun h => hx (hiff.mp h)]
                rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).comp_add_left u
              exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).add h2
            have hdom : IntegrableOn (fun x => (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) *
                ((1 + symEps K) * |rawOmega K j (u + x)| + symEta K + 1)) (Set.Icc (0 : ℝ) 1) volume :=
              (((htr.abs.const_mul (1 + symEps K)).add (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
                (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul _
            refine hdom.mono' ?_ ?_
            · have hhat_meas : AEStronglyMeasurable (fun x => hatOmega K j (u + x)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
                have heq : (fun x => hatOmega K j (u + x)) =
                    Set.piecewise {x | 0 ≤ u + x ∧ u + x ≤ (symL K : ℝ)}
                      ((fun x => (1 + symEps K) * rawOmega K j (u + x)) + fun _ => symEta K) (fun _ => 1) := by
                  ext x; simp [hatOmega, Set.piecewise]
                rw [heq]
                have hms : MeasurableSet {x : ℝ | 0 ≤ u + x ∧ u + x ≤ (symL K : ℝ)} :=
                  (measurableSet_le measurable_const (measurable_const.add measurable_id)).inter
                    (measurableSet_le (measurable_const.add measurable_id) measurable_const)
                exact (((htr.aestronglyMeasurable.const_mul (1 + symEps K)).add
                    (aestronglyMeasurable_const (b := symEta K))).restrict).piecewise
                  hms.nullMeasurableSet aestronglyMeasurable_const
              exact (symF_meas K j).aestronglyMeasurable.mul hhat_meas
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x),
                abs_of_nonneg (hatOmega_nonneg hK j (u + x))]
              have hf_le : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
                dsimp [symF, symBoxcar]; split_ifs
                · exact le_refl _
                · positivity
              have hhat_le : hatOmega K j (u + x) ≤ (1 + symEps K) * |rawOmega K j (u + x)| + symEta K + 1 := by
                unfold hatOmega; split_ifs
                · have h1 := le_abs_self (rawOmega K j (u + x))
                  have h2 : 0 ≤ 1 + symEps K := by unfold symEps; positivity
                  nlinarith
                · have h2 : 0 ≤ 1 + symEps K := by unfold symEps; positivity
                  have h3 : 0 ≤ symEta K := by
                    unfold symEta
                    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
                    positivity
                  nlinarith [abs_nonneg (rawOmega K j (u + x))]
              exact mul_le_mul hf_le hhat_le (hatOmega_nonneg hK j (u + x)) (by positivity)
          calc (1 : ℝ) = ∫ x in Set.Icc (0 : ℝ) 1, symF K j x := hmass.symm
            _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x) := by
                refine MeasureTheory.setIntegral_mono_on (symF_int K j).1.integrableOn hhat_int
                  measurableSet_Icc (fun x hx => ?_)
                have hfn := symF_nonneg hK j x
                nlinarith [hpt j x hx]

/-- Reusable `L^1` and `L^2` integrability of `hatOmega K j` on `[0, symL K]`. -/
lemma hatOmega_integrableOn_Icc (K : ℕ) (j : Fin K) :
    IntegrableOn (hatOmega K j) (Set.Icc (0 : ℝ) (symL K : ℝ)) volume ∧
    IntegrableOn (fun z => (hatOmega K j z) ^ 2) (Set.Icc (0 : ℝ) (symL K : ℝ)) volume := by
  have hψ := symF_psiDual_int K j
  have hraw1 : IntegrableOn (rawOmega K j) (Set.Icc (0 : ℝ) (symL K : ℝ)) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
      (hψ.1.mono_set (fun z hz => hz.1))
  have hraw2 : IntegrableOn (fun z => (rawOmega K j z) ^ 2) (Set.Icc (0 : ℝ) (symL K : ℝ)) volume := by
    have heq : (fun z => (rawOmega K j z) ^ 2) =
        fun z => 1 + 2 * psiDual 1 (symF K j) z + (psiDual 1 (symF K j) z) ^ 2 := by
      ext z; unfold rawOmega; ring
    rw [heq]
    exact ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
      (IntegrableOn.mono_set (hψ.1.const_mul 2) (fun z hz => hz.1))).add
      (hψ.2.mono_set (fun z hz => hz.1))
  refine ⟨IntegrableOn.congr_fun
      ((hraw1.const_mul (1 + symEps K)).add (integrableOn_const (C := symEta K) (hs := measure_Icc_lt_top.ne)))
      (fun z hz => by simp only [Pi.add_apply, hatOmega, hz.1, hz.2, and_self, ↓reduceIte]) measurableSet_Icc,
    IntegrableOn.congr_fun
      (((hraw2.const_mul ((1 + symEps K) ^ 2)).add
        (hraw1.const_mul (2 * (1 + symEps K) * symEta K))).add
        (integrableOn_const (C := (symEta K) ^ 2) (hs := measure_Icc_lt_top.ne)))
      (fun z hz => by simp only [Pi.add_apply, hatOmega, hz.1, hz.2, and_self, ↓reduceIte]; ring) measurableSet_Icc⟩

/-- Exact boundary cost `b_{K, L} = 1 + 2 ∑_j p_j ∫_0^L (hatOmega_j^2 - 1) dz`. -/
noncomputable def symB (K : ℕ) : ℝ :=
  1 + 2 * ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) (symL K : ℝ), ((hatOmega K j z) ^ 2 - 1)

/-- Residual covering defect `δ_K(u)` between the `K`-atom boxcar mixture and `linAutocorr`. -/
noncomputable def symDelta (K : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (discreteBoxcarR K u - linAutocorr u) +
  (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0)

lemma symDelta_eq {K : ℕ} (hK : 1 ≤ K) (u : ℝ) (hu : 0 ≤ u) :
    ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x) = symDelta K u := by
  have hsub1 : ∀ j : Fin K,
      ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x) =
      (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x)) - 1 := by
    intro j
    have hmass : ∫ x in Set.Icc (0 : ℝ) 1, symF K j x = 1 := by
      rw [← integral_indicator measurableSet_Icc]
      have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (symF K j) = symF K j := by
        ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, symF_supp_Icc hK j hx]
      rw [heq]; exact symF_mass hK j
    have hψ := symF_psiDual_int K j
    have htr : IntegrableOn (fun x => psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
      have h1 : IntegrableOn (psiDual 1 (symF K j)) (Set.Icc u (u + 1)) volume :=
        hψ.1.mono_set (fun z hz => le_trans hu hz.1)
      rw [← integrable_indicator_iff measurableSet_Icc]
      have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => psiDual 1 (symF K j) (u + x)) =
          fun x => Set.indicator (Set.Icc u (u + 1)) (psiDual 1 (symF K j)) (u + x) := by
        ext x
        have hiff : (u + x ∈ Set.Icc u (u + 1)) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [hx, hiff.mpr hx]
        · simp [hx, show u + x ∉ Set.Icc u (u + 1) from fun h => hx (hiff.mp h)]
      rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).comp_add_left u
    have hmul_int : IntegrableOn (fun x => symF K j x * psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
      refine (htr.abs.const_mul (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))).mono'
        ((symF_meas K j).aestronglyMeasurable.mul htr.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
      have hle : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
        dsimp [symF, symBoxcar]; split_ifs
        · exact le_refl _
        · positivity
      nlinarith [abs_nonneg (psiDual 1 (symF K j) (u + x))]
    have hexp : (fun x => symF K j x * rawOmega K j (u + x)) =
        fun x => symF K j x + symF K j x * psiDual 1 (symF K j) (u + x) := by
      ext x; unfold rawOmega; ring
    rw [hexp, MeasureTheory.integral_add (symF_int K j).1.integrableOn hmul_int, hmass]
    ring
  simp_rw [hsub1, mul_sub, mul_one, Finset.sum_sub_distrib, symP_sum hK]
  -- Use `rawOmega_covering_formula` and `linAutocorr_renewal_identity`!
  have hraw_s : ∑ j : Fin K, symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x) =
      (1 / 2 : ℝ) * discreteBoxcarR K u +
      (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) := by
    have hterm : ∀ j : Fin K,
        symP K j * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * rawOmega K j (u + x) =
        (1 / 2 : ℝ) * (symP K j * autocorr (symF K j) u) +
        (1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * (symP K j * autocorr (symF K j) s) else 0) := by
      intro j
      have hf := rawOmega_covering_formula (symF_meas K j) (symF_int K j).1 (symF_int K j).2
        (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j) hu
      change symP K j * (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * (1 + psiDual 1 (symF K j) (u + x))) = _
      rw [hf, mul_add]
      congr 1
      · ring
      · rw [show symP K j * ((1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1,
            if s ≤ u then renewalR (u - s) * autocorr (symF K j) s else 0) =
          (1 / 2 : ℝ) * (symP K j * ∫ s in Set.Icc (-1 : ℝ) 1,
            if s ≤ u then renewalR (u - s) * autocorr (symF K j) s else 0) by ring,
          ← MeasureTheory.integral_const_mul]
        congr 2; ext s; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, symF_mixed_autocorr hK]
    congr 2
    rw [← integral_finset_sum']
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
      split_ifs
      · rw [← Finset.mul_sum, symF_mixed_autocorr hK]
      · simp
    · intro j _
      refine (integrableOn_const (C := 3 * symP K j * (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))))
        (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
          ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul
            (measurable_const.mul (autocorr_continuous (symF_int K j).1 (symF_int K j).2).measurable))
          measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        rw [Real.norm_eq_abs]; split_ifs with hsu
        · rw [abs_mul, abs_mul, abs_of_nonneg (symP_nonneg hK j)]
          have hR0 := renewalR_ge_one (by linarith : 0 ≤ u - s)
          have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
          rw [abs_of_nonneg (by linarith)]
          have hauto := autocorr_abs_le_energy (symF_int K j).1 (symF_int K j).2 s
          rw [symF_energy hK j] at hauto
          have h1 : symP K j * |autocorr (symF K j) s| ≤ symP K j * (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hauto (symP_nonneg hK j)
          have h2 := mul_le_mul hR3 h1 (mul_nonneg (symP_nonneg hK j) (abs_nonneg _)) (by norm_num)
          linarith
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (symP_nonneg hK j)) (by positivity)
  have hlin1 := linAutocorr_renewal_identity hu
  rw [hraw_s]
  dsimp only [symDelta]
  have hRK_cont : Continuous (discreteBoxcarR K) := by
    unfold discreteBoxcarR
    exact continuous_finset_sum' _ (fun j _ => continuous_const.mul
      (continuous_const.mul (continuous_const.max (continuous_const.sub ((continuous_abs.mul continuous_const).div_const _)))))
  have hintR : IntegrableOn (fun s => if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) (Set.Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const (C := 3 * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1))) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
        ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul hRK_cont.measurable)
        measurable_const).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs]; split_ifs with hsu
      · have hRK_nn : 0 ≤ discreteBoxcarR K s := by
          unfold discreteBoxcarR
          exact Finset.sum_nonneg (fun j hj => by
            rw [Finset.mem_Icc] at hj
            exact mul_nonneg (le_of_lt (discreteBoxcarWeight_pos hK hj.1 hj.2))
              (mul_nonneg (by positivity) (le_max_left _ _)))
        have hRK_le : discreteBoxcarR K s ≤ 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
          rw [← theorem_E_discrete_energy_proof hK]; unfold discreteBoxcarR
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [Finset.mem_Icc] at hj
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (le_of_lt (discreteBoxcarWeight_pos hK hj.1 hj.2))
          simp only [abs_zero, zero_mul, zero_div, sub_zero]
          refine max_le_max_left 0 ?_
          have hnn : 0 ≤ |s| * (K : ℝ) / (j : ℝ) := by positivity
          linarith
        rw [abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)]), abs_of_nonneg hRK_nn]
        exact mul_le_mul (renewalR_le_three (by linarith : 0 ≤ u - s)) hRK_le hRK_nn (by norm_num)
      · rw [abs_zero]; positivity
  have hintL : IntegrableOn (fun s => if s ≤ u then renewalR (u - s) * linAutocorr s else 0) (Set.Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const (C := 4) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
        ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul linAutocorr_measurable)
        measurable_const).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs]; split_ifs with hsu
      · rw [abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)]),
          abs_of_nonneg (linAutocorr_nonneg s)]
        nlinarith [renewalR_le_three (by linarith : 0 ≤ u - s), linAutocorr_le_four_thirds s, linAutocorr_nonneg s]
      · norm_num
  have hsub_I : (∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * discreteBoxcarR K s else 0) -
      (∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * linAutocorr s else 0) =
      ∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0 := by
    rw [← MeasureTheory.integral_sub hintR hintL]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
    split_ifs <;> ring
  linarith [hsub_I, hlin1]

lemma symDelta_bound {K : ℕ} (hK : 1 ≤ K) (u : ℝ) (hu : 0 ≤ u) :
    |symDelta K u| ≤ (if u ≤ 2 then 7 / (2 * (K : ℝ) ^ 2) else (4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) := by
  have hΔ_zero_int : ∫ s in Set.Icc (-1 : ℝ) 1, (discreteBoxcarR K s - linAutocorr s) = 0 := by
    have h1 : ∫ s in Set.Icc (-1 : ℝ) 1, discreteBoxcarR K s = 1 := by
      have heq : ∀ j : Fin K, ∫ s in Set.Icc (-1 : ℝ) 1, autocorr (symF K j) s = 1 := by
        intro j
        have hθ : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
        have hθ1 : ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (show j.1 + 1 ≤ K by omega)
        have hhalf := autocorr_integral_half (symF_int K j).1 (symF_int K j).2
          (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j)
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hc := autocorr_continuous (symF_int K j).1 (symF_int K j).2
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
        have hneg : ∫ s in (-1 : ℝ)..0, autocorr (symF K j) s = ∫ s in (0 : ℝ)..1, autocorr (symF K j) s := by
          have hcomp := intervalIntegral.integral_comp_neg (f := autocorr (symF K j)) (a := (0 : ℝ)) (b := 1)
          simp only [neg_zero] at hcomp
          have hev : (fun s => autocorr (symF K j) (-s)) = autocorr (symF K j) := by ext s; exact autocorr_even s
          rw [hev] at hcomp; exact hcomp.symm
        rw [hneg, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, hhalf]
        norm_num
      have hrew : (fun s => discreteBoxcarR K s) = fun s => ∑ j : Fin K, symP K j * autocorr (symF K j) s := by
        ext s; exact (symF_mixed_autocorr hK s).symm
      rw [hrew, integral_finset_sum']
      · simp_rw [MeasureTheory.integral_const_mul, heq, mul_one, symP_sum hK]
      · intro j _
        exact ((autocorr_continuous (symF_int K j).1 (symF_int K j).2).const_mul _).continuousOn.integrableOn_Icc
    have h2 : ∫ s in Set.Icc (-1 : ℝ) 1, linAutocorr s = 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact linAutocorr_integral_eq_one
    have hRK_cont : Continuous (discreteBoxcarR K) := by
      unfold discreteBoxcarR
      exact continuous_finset_sum' _ (fun j _ => continuous_const.mul
        (continuous_const.mul (continuous_const.max (continuous_const.sub ((continuous_abs.mul continuous_const).div_const _)))))
    have hL_int : IntegrableOn linAutocorr (Set.Icc (-1 : ℝ) 1) volume := by
      refine (integrableOn_const (C := 4 / 3) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
      · exact linAutocorr_measurable.aestronglyMeasurable
      · filter_upwards with s
        rw [Real.norm_eq_abs, abs_of_nonneg (linAutocorr_nonneg s)]; exact linAutocorr_le_four_thirds s
    rw [MeasureTheory.integral_sub hRK_cont.continuousOn.integrableOn_Icc hL_int, h1, h2, sub_self]
  have hΔ_bd := discreteBoxcarR_sub_linAutocorr_abs_le hK
  have hRK_cont : Continuous (discreteBoxcarR K) := by
    unfold discreteBoxcarR
    exact continuous_finset_sum' _ (fun j _ => continuous_const.mul
      (continuous_const.mul (continuous_const.max (continuous_const.sub ((continuous_abs.mul continuous_const).div_const _)))))
  have hΔ_meas : Measurable (fun s => discreteBoxcarR K s - linAutocorr s) :=
    hRK_cont.measurable.sub linAutocorr_measurable
  split_ifs with hu2
  · dsimp only [symDelta]
    have h1 : |(1 / 2 : ℝ) * (discreteBoxcarR K u - linAutocorr u)| ≤ 1 / (2 * (K : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := hΔ_bd u
      have : (1 / 2 : ℝ) * (1 / (K : ℝ) ^ 2) = 1 / (2 * (K : ℝ) ^ 2) := by ring
      linarith
    have hint : IntegrableOn (fun s => if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0)
        (Set.Icc (-1 : ℝ) 1) volume := by
      refine (integrableOn_const (C := 3 / (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
          ((renewalR_measurable.comp (measurable_const.sub measurable_id)).mul hΔ_meas)
          measurable_const).aestronglyMeasurable
      · filter_upwards with s
        rw [Real.norm_eq_abs]; split_ifs with hsu
        · rw [abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)])]
          have hR3 := renewalR_le_three (by linarith : 0 ≤ u - s)
          have hd := hΔ_bd s
          have hmul := mul_le_mul hR3 hd (abs_nonneg _) (by norm_num)
          linarith [show 3 * (1 / (K : ℝ) ^ 2) = 3 / (K : ℝ) ^ 2 by ring]
        · rw [abs_zero]; positivity
    have h2 : |∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0| ≤
        6 / (K : ℝ) ^ 2 := by
      calc |∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0|
          = ‖∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Set.Icc (-1 : ℝ) 1, ‖if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (3 / (K : ℝ) ^ 2) := by
            refine MeasureTheory.setIntegral_mono_on hint.norm (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (fun s _ => ?_)
            rw [Real.norm_eq_abs]; split_ifs with hsu
            · rw [abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one (by linarith : 0 ≤ u - s)])]
              have hmul := mul_le_mul (renewalR_le_three (by linarith : 0 ≤ u - s)) (hΔ_bd s) (abs_nonneg _) (by norm_num)
              linarith [show 3 * (1 / (K : ℝ) ^ 2) = 3 / (K : ℝ) ^ 2 by ring]
            · rw [abs_zero]; positivity
        _ = 6 / (K : ℝ) ^ 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    have htri := abs_add_le ((1 / 2 : ℝ) * (discreteBoxcarR K u - linAutocorr u))
      ((1 / 2 : ℝ) * ∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    have hsum : 1 / (2 * (K : ℝ) ^ 2) + (1 / 2 : ℝ) * (6 / (K : ℝ) ^ 2) = 7 / (2 * (K : ℝ) ^ 2) := by ring
    have hhalf2 : (1 / 2 : ℝ) * |∫ s in Set.Icc (-1 : ℝ) 1, if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0| ≤
        (1 / 2 : ℝ) * (6 / (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h1' : (1 / 2 : ℝ) * |discreteBoxcarR K u - linAutocorr u| ≤ 1 / (2 * (K : ℝ) ^ 2) := by
      simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h1
    linarith [htri, h1', hhalf2, hsum]
  · push Not at hu2
    dsimp only [symDelta]
    have hu1 : 1 ≤ |u| := by rw [abs_of_nonneg hu]; linarith
    have h0_RK : discreteBoxcarR K u = 0 := discreteBoxcarR_zero_of_abs_ge_one hK hu1
    have h0_L : linAutocorr u = 0 := by
      unfold linAutocorr; rw [abs_of_nonneg hu]; simp [show ¬ u ≤ 1 by linarith]
    rw [h0_RK, h0_L, sub_self, mul_zero, zero_add]
    have hcongr : ∫ s in Set.Icc (-1 : ℝ) 1, (if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0) =
        ∫ s in Set.Icc (-1 : ℝ) 1, renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s) := by
      have hΔ_int : IntegrableOn (fun s => discreteBoxcarR K s - linAutocorr s) (Set.Icc (-1 : ℝ) 1) volume :=
        (integrableOn_const (C := 1 / (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hΔ_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact hΔ_bd s))
      have hg_int : IntegrableOn (fun s => renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)) (Set.Icc (-1 : ℝ) 1) volume :=
        (integrableOn_const (C := 1 / (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
          ((renewalG_measurable.comp (measurable_const.sub measurable_id)).mul hΔ_meas).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := renewalG_abs_le_one (by linarith [hs.2] : 0 ≤ u - s)
              have h2 := hΔ_bd s
              have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num); linarith)
      have hrew : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          (if s ≤ u then renewalR (u - s) * (discreteBoxcarR K s - linAutocorr s) else 0) =
          2 * (discreteBoxcarR K s - linAutocorr s) + renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s) := by
        intro s hs
        simp only [show s ≤ u by linarith [hs.2], ↓reduceIte, renewalG]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hrew,
        MeasureTheory.integral_add (hΔ_int.const_mul 2) hg_int, MeasureTheory.integral_const_mul,
        hΔ_zero_int, mul_zero, zero_add]
    rw [hcongr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hg_int : IntegrableOn (fun s => renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)) (Set.Icc (-1 : ℝ) 1) volume :=
      (integrableOn_const (C := 1 / (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        ((renewalG_measurable.comp (measurable_const.sub measurable_id)).mul hΔ_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := renewalG_abs_le_one (by linarith [hs.2] : 0 ≤ u - s)
            have hmul := mul_le_mul h1 (hΔ_bd s) (abs_nonneg _) (by norm_num); linarith)
    have hle : |∫ s in Set.Icc (-1 : ℝ) 1, renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)| ≤
        (8 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by
      calc |∫ s in Set.Icc (-1 : ℝ) 1, renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)|
          = ‖∫ s in Set.Icc (-1 : ℝ) 1, renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Set.Icc (-1 : ℝ) 1, ‖renewalG (u - s) * (discreteBoxcarR K s - linAutocorr s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, ((4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) := by
            refine MeasureTheory.setIntegral_mono_on hg_int.norm (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (fun s hs => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hge := renewalG_exp_bound (by linarith [hs.2] : 0 ≤ u - s)
            have hexp : Real.exp (-(Real.log 2) * (u - s)) ≤ 2 * Real.exp (-(Real.log 2) * u) := by
              have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have h1 : Real.exp (-(Real.log 2) * (u - s)) = Real.exp (Real.log 2 * s) * Real.exp (-(Real.log 2) * u) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [h1]
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
              calc Real.exp (Real.log 2 * s) ≤ Real.exp (Real.log 2 * 1) :=
                    Real.exp_le_exp.mpr (by nlinarith [hs.2])
                _ = 2 := by rw [mul_one, Real.exp_log (by norm_num)]
            have hg4 : |renewalG (u - s)| ≤ 4 * Real.exp (-(Real.log 2) * u) := by linarith
            have hmul := mul_le_mul hg4 (hΔ_bd s) (abs_nonneg _) (by positivity)
            linarith [show 4 * Real.exp (-(Real.log 2) * u) * (1 / (K : ℝ) ^ 2) =
              (4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) by ring]
        _ = (8 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    have h4eq : (1 / 2 : ℝ) * ((8 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) =
        (4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by ring
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2), h4eq]

lemma symB_cross_eq {K : ℕ} (hK : 1 ≤ K) :
    ∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), 2 * psiDual 1 (symF K j) z * rawOmega K j z =
    symDelta K 0 + ∫ u in Set.Ici (0 : ℝ), renewalR u * symDelta K u := by
  -- For each `j`, expand `2 * rawOmega K j z = symF K j z + ∫_{x ∈ [0,1]} 1_{x ≤ z} r(z - x) symF K j x`
  -- and swap `z ∈ Ici 0` and `x ∈ Icc 0 1`!
  have hterm_j : ∀ j : Fin K,
      ∫ z in Set.Ici (0 : ℝ), 2 * psiDual 1 (symF K j) z * rawOmega K j z =
      (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (0 + x)) +
      ∫ u in Set.Ici (0 : ℝ), renewalR u * (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)) := by
    intro j
    have hψ := symF_psiDual_int K j
    have hcongr : ∀ z ∈ Set.Ici (0 : ℝ),
        2 * psiDual 1 (symF K j) z * rawOmega K j z =
        symF K j z * psiDual 1 (symF K j) z +
        psiDual 1 (symF K j) z * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0) := by
      intro z hz
      have h2 := two_mul_one_add_psiDual (w := 1) (symF_int K j).1
        (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j) hz
      simp only [one_mul, div_one] at h2
      unfold rawOmega
      calc 2 * psiDual 1 (symF K j) z * (1 + psiDual 1 (symF K j) z)
          = psiDual 1 (symF K j) z * (2 * (1 + psiDual 1 (symF K j) z)) := by ring
        _ = psiDual 1 (symF K j) z * (symF K j z + ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0) := by rw [h2]
        _ = symF K j z * psiDual 1 (symF K j) z + psiDual 1 (symF K j) z * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0) := by ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici hcongr]
    -- Measurable representative of `psiDual 1 (symF K j)` on `Ici 0`
    have hψ_meas : Measurable (psiDual 1 (symF K j)) := by
      unfold psiDual psiF1 psiF2 psiF3
      have hm1 : Measurable (fun t => (1 / 2 : ℝ) * symF K j t) := measurable_const.mul (symF_meas K j)
      have hm2 : Measurable (fun t => (1 / 2 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / 1) * symF K j x else 0) :=
        measurable_const.mul ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((renewalG_measurable.comp ((measurable_fst.sub measurable_snd).div_const 1)).mul
            ((symF_meas K j).comp measurable_snd)) measurable_const).stronglyMeasurable.integral_prod_right).measurable
      have hm3 : Measurable (fun t => if t ≤ 1 then -(∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then symF K j x else 0) else 0) :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          (((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
            ((symF_meas K j).comp measurable_snd) measurable_const).stronglyMeasurable.integral_prod_right).measurable.neg)
          measurable_const
      exact (hm1.add hm2).add hm3
    have ht1_int : IntegrableOn (fun z => symF K j z * psiDual 1 (symF K j) z) (Set.Ici (0 : ℝ)) volume := by
      refine (hψ.1.abs.const_mul (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))).mono'
        ((symF_meas K j).mul hψ_meas).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j z)]
      have hle : symF K j z ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
        dsimp [symF, symBoxcar]; split_ifs
        · exact le_refl _
        · positivity
      nlinarith [abs_nonneg (psiDual 1 (symF K j) z)]
    have hzx_prod : Integrable (fun p : ℝ × ℝ =>
          if p.2 ≤ p.1 then psiDual 1 (symF K j) p.1 * renewalR (p.1 - p.2) * symF K j p.2 else 0)
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      refine ((hψ.1.abs.mul_prod (symF_int K j).1.abs.integrableOn).const_mul 3).mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (((hψ_meas.comp measurable_fst).mul (renewalR_measurable.comp (measurable_fst.sub measurable_snd))).mul
            ((symF_meas K j).comp measurable_snd)) measurable_const).aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs]
        split_ifs with hle
        · have hR_nn : 0 ≤ renewalR (p.1 - p.2) := by linarith [renewalR_ge_one (by linarith : 0 ≤ p.1 - p.2)]
          rw [abs_mul, abs_mul, abs_of_nonneg hR_nn]
          have hR3 := renewalR_le_three (by linarith : 0 ≤ p.1 - p.2)
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR3 (abs_nonneg (psiDual 1 (symF K j) p.1)))
            (abs_nonneg (symF K j p.2))
          linarith [hmul]
        · rw [abs_zero]; positivity
    have ht2_int : IntegrableOn (fun z => psiDual 1 (symF K j) z *
          ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0) (Set.Ici (0 : ℝ)) volume := by
      refine hzx_prod.integral_prod_left.congr (Filter.Eventually.of_forall (fun z => ?_))
      dsimp only; symm
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => by split_ifs <;> ring)
    rw [MeasureTheory.integral_add ht1_int ht2_int]
    congr 1
    · simp only [zero_add]
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx.1), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hx0 : 0 ≤ x
        · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx0), symF_supp_Icc hK j hx, zero_mul]
        · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx0)]
    · have hrew : (∫ z in Set.Ici (0 : ℝ), psiDual 1 (symF K j) z *
          ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ z then renewalR (z - x) * symF K j x else 0) =
          ∫ z in Set.Ici (0 : ℝ), ∫ x in Set.Icc (0 : ℝ) 1,
            if x ≤ z then psiDual 1 (symF K j) z * renewalR (z - x) * symF K j x else 0 := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun z _ => ?_)
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => by split_ifs <;> ring)
      rw [hrew, MeasureTheory.integral_integral_swap hzx_prod]
      -- Substitute `u = z - x` (`z = u + x`) in inner `z`-integral!
      have hinner_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (∫ z in Set.Ici (0 : ℝ), if x ≤ z then psiDual 1 (symF K j) z * renewalR (z - x) * symF K j x else 0) =
          ∫ u in Set.Ici (0 : ℝ), renewalR u * (symF K j x * psiDual 1 (symF K j) (u + x)) := by
        intro x hx
        rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
        have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun z => Set.indicator (Set.Ici (0 : ℝ))
            (fun z => if x ≤ z then psiDual 1 (symF K j) z * renewalR (z - x) * symF K j x else 0) z) x
        rw [← htr]; congr 1; ext u
        have hiff : x ≤ u + x ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
        by_cases hu0 : 0 ≤ u
        · have hux0 : 0 ≤ u + x := by linarith [hx.1]
          rw [Set.indicator_of_mem (show u + x ∈ Set.Ici (0 : ℝ) from hux0),
            Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu0)]
          simp only [hiff.mpr hu0, ↓reduceIte, add_sub_cancel_right]
          ring
        · rw [Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu0)]
          by_cases hux0 : 0 ≤ u + x
          · rw [Set.indicator_of_mem (show u + x ∈ Set.Ici (0 : ℝ) from hux0)]
            simp only [show ¬ x ≤ u + x from fun h => hu0 (hiff.mp h), ↓reduceIte]
          · rw [Set.indicator_of_notMem (show u + x ∉ Set.Ici (0 : ℝ) from hux0)]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner_u]
      -- Swap `x ∈ Icc 0 1` and `u ∈ Ici 0`!
      have hxu_prod : Integrable (fun p : ℝ × ℝ => renewalR p.2 * (symF K j p.1 * psiDual 1 (symF K j) (p.2 + p.1)))
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
        rw [MeasureTheory.integrable_prod_iff]
        · refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            have hψ_tr : IntegrableOn (fun u => psiDual 1 (symF K j) (u + x)) (Set.Ici (0 : ℝ)) volume := by
              have hsub : Set.Ici x ⊆ Set.Ici (0 : ℝ) := fun z hz => le_trans hx.1 hz
              have h1 := hψ.1.mono_set hsub
              rw [← integrable_indicator_iff measurableSet_Ici]
              have heq : Set.indicator (Set.Ici (0 : ℝ)) (fun u => psiDual 1 (symF K j) (u + x)) =
                  fun u => Set.indicator (Set.Ici x) (psiDual 1 (symF K j)) (u + x) := by
                ext u
                have hiff : x ≤ u + x ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
                by_cases hu0 : 0 ≤ u
                · rw [Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu0),
                    Set.indicator_of_mem (show u + x ∈ Set.Ici x from hiff.mpr hu0)]
                · rw [Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu0),
                    Set.indicator_of_notMem (show u + x ∉ Set.Ici x from fun h => hu0 (hiff.mp h))]
              rw [heq]; exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).comp_add_right x
            refine (hψ_tr.abs.const_mul (3 * |symF K j x|)).mono' ?_ ?_
            · exact (renewalR_measurable.mul (measurable_const.mul (hψ_meas.comp (measurable_id.add measurable_const)))).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu0
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one hu0])]
              nlinarith [renewalR_le_three hu0, mul_nonneg (abs_nonneg (symF K j x)) (abs_nonneg (psiDual 1 (symF K j) (u + x)))]
          · refine ((symF_int K j).1.abs.const_mul (3 * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z|)).integrableOn.mono' ?_ ?_
            · exact ((renewalR_measurable.comp measurable_snd).mul
                (((symF_meas K j).comp measurable_fst).mul
                  (hψ_meas.comp (measurable_snd.add measurable_fst)))).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
              have hψ_tr : IntegrableOn (fun u => psiDual 1 (symF K j) (u + x)) (Set.Ici (0 : ℝ)) volume := by
                have hsub : Set.Ici x ⊆ Set.Ici (0 : ℝ) := fun z hz => le_trans hx.1 hz
                have h1 := hψ.1.mono_set hsub
                rw [← integrable_indicator_iff measurableSet_Ici]
                have heq : Set.indicator (Set.Ici (0 : ℝ)) (fun u => psiDual 1 (symF K j) (u + x)) =
                    fun u => Set.indicator (Set.Ici x) (psiDual 1 (symF K j)) (u + x) := by
                  ext u
                  have hiff : x ≤ u + x ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
                  by_cases hu0 : 0 ≤ u
                  · rw [Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu0),
                      Set.indicator_of_mem (show u + x ∈ Set.Ici x from hiff.mpr hu0)]
                  · rw [Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu0),
                      Set.indicator_of_notMem (show u + x ∉ Set.Ici x from fun h => hu0 (hiff.mp h))]
                rw [heq]; exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).comp_add_right x
              have hle1 : ∫ u in Set.Ici (0 : ℝ), ‖renewalR u * (symF K j x * psiDual 1 (symF K j) (u + x))‖ ≤
                  ∫ u in Set.Ici (0 : ℝ), 3 * |symF K j x| * |psiDual 1 (symF K j) (u + x)| := by
                refine MeasureTheory.setIntegral_mono_on ?_ (hψ_tr.abs.const_mul (3 * |symF K j x|)) measurableSet_Ici ?_
                · refine (hψ_tr.abs.const_mul (3 * |symF K j x|)).mono'
                    (renewalR_measurable.mul (measurable_const.mul (hψ_meas.comp (measurable_id.add measurable_const)))).norm.aestronglyMeasurable ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu0
                  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one hu0])]
                  nlinarith [renewalR_le_three hu0, mul_nonneg (abs_nonneg (symF K j x)) (abs_nonneg (psiDual 1 (symF K j) (u + x)))]
                · intro u hu0
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one hu0])]
                  nlinarith [renewalR_le_three hu0, mul_nonneg (abs_nonneg (symF K j x)) (abs_nonneg (psiDual 1 (symF K j) (u + x)))]
              have hle2 : ∫ u in Set.Ici (0 : ℝ), 3 * |symF K j x| * |psiDual 1 (symF K j) (u + x)| ≤
                  3 * |symF K j x| * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z| := by
                rw [MeasureTheory.integral_const_mul]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hshift : ∫ u in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) (u + x)| =
                    ∫ z in Set.Ici x, |psiDual 1 (symF K j) z| := by
                  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
                  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
                    (fun z => Set.indicator (Set.Ici x) (fun z => |psiDual 1 (symF K j) z|) z) x
                  rw [← h1]; congr 1; ext u
                  have hiff : x ≤ u + x ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
                  by_cases hu0 : 0 ≤ u
                  · simp [show u ∈ Set.Ici (0 : ℝ) from hu0, show u + x ∈ Set.Ici x from hiff.mpr hu0]
                  · simp [show u ∉ Set.Ici (0 : ℝ) from hu0, show u + x ∉ Set.Ici x from fun h => hu0 (hiff.mp h)]
                rw [hshift]
                exact MeasureTheory.setIntegral_mono_set hψ.1.abs
                  (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                  (Filter.Eventually.of_forall (fun z (hz : x ≤ z) => le_trans hx.1 hz))
              linarith
        · exact ((renewalR_measurable.comp measurable_snd).mul
            (((symF_meas K j).comp measurable_fst).mul
              (hψ_meas.comp (measurable_snd.add measurable_fst)))).aestronglyMeasurable
      rw [MeasureTheory.integral_integral_swap hxu_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun u _ => ?_)
      rw [MeasureTheory.integral_const_mul]
  simp_rw [hterm_j, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact symDelta_eq hK 0 (le_refl 0)
  · have hpull_p : ∀ j : Fin K,
        symP K j * ∫ u in Set.Ici (0 : ℝ), renewalR u * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x) =
        ∫ u in Set.Ici (0 : ℝ), symP K j * (renewalR u * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)) :=
      fun j => (MeasureTheory.integral_const_mul _ _).symm
    simp_rw [hpull_p]
    rw [← integral_finset_sum']
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
      rw [← symDelta_eq hK u hu, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    · intro j _
      have hψ := symF_psiDual_int K j
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdom : IntegrableOn (fun u : ℝ =>
          symP K j * (3 * (if u ≤ 2 then (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z|
            else 2 * Real.exp (-(Real.log 2) * (u - 2))))) (Set.Ici (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun u : ℝ => Set.indicator (Set.Icc (0 : ℝ) 2)
            (fun _ => (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z|) u) (Set.Ici 0) volume :=
          ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
        have h2 : IntegrableOn (fun u : ℝ => 2 * Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * u)) (Set.Ici 0) volume :=
          (integrableOn_Ici_iff_integrableOn_Ioi).mpr
            ((integrableOn_exp_mul_Ioi (a := -Real.log 2) (by linarith) 0).const_mul _)
        refine ((h1.add h2).const_mul (symP K j * 3)).mono' ?_ ?_
        · exact (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.mul
            (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
              (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))))).aestronglyMeasurable))
        · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu0
          rw [Real.norm_eq_abs]
          have hnn_int : 0 ≤ (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z| :=
            mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))
          split_ifs with hu2
          · have hmem : u ∈ Set.Icc (0 : ℝ) 2 := ⟨hu0, hu2⟩
            simp only [Pi.add_apply]
            rw [abs_of_nonneg (mul_nonneg (symP_nonneg hK j) (mul_nonneg (by norm_num) hnn_int)), Set.indicator_of_mem hmem]
            have h2nn : 0 ≤ 2 * Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * u) := by positivity
            have h3 : 0 ≤ symP K j * 3 := mul_nonneg (symP_nonneg hK j) (by norm_num)
            nlinarith
          · simp only [Pi.add_apply]
            rw [abs_of_nonneg (mul_nonneg (symP_nonneg hK j) (by positivity)),
              Set.indicator_of_notMem (show u ∉ Set.Icc (0 : ℝ) 2 from fun h => hu2 h.2), zero_add]
            have hexp : Real.exp (-(Real.log 2) * (u - 2)) = Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * u) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; linarith [show symP K j * (3 * (2 * (Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * u)))) =
              symP K j * 3 * (2 * Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * u)) by ring]
      refine hdom.mono' ?_ ?_
      · have hψ_meas : Measurable (psiDual 1 (symF K j)) := by
          unfold psiDual psiF1 psiF2 psiF3
          exact ((measurable_const.mul (symF_meas K j)).add
            (measurable_const.mul ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
              ((renewalG_measurable.comp ((measurable_fst.sub measurable_snd).div_const 1)).mul
                ((symF_meas K j).comp measurable_snd)) measurable_const).stronglyMeasurable.integral_prod_right).measurable)).add
            (Measurable.ite (measurableSet_le measurable_id measurable_const)
              (((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
                ((symF_meas K j).comp measurable_snd) measurable_const).stronglyMeasurable.integral_prod_right).measurable.neg)
              measurable_const)
        have hinner_meas : StronglyMeasurable (fun u : ℝ => ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)) := by
          have hm : Measurable (Function.uncurry (fun u x : ℝ => symF K j x * psiDual 1 (symF K j) (u + x))) :=
            ((symF_meas K j).comp measurable_snd).mul (hψ_meas.comp (measurable_fst.add measurable_snd))
          exact hm.stronglyMeasurable.integral_prod_right
        exact (aestronglyMeasurable_const.mul (renewalR_measurable.aestronglyMeasurable.mul hinner_meas.aestronglyMeasurable))
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu0
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symP_nonneg hK j), abs_mul,
          abs_of_nonneg (by linarith [renewalR_ge_one hu0])]
        apply mul_le_mul_of_nonneg_left _ (symP_nonneg hK j)
        apply mul_le_mul (renewalR_le_three hu0) _ (abs_nonneg _) (by norm_num)
        split_ifs with hu2
        · -- Bound `|∫_{Icc 0 1} f_j(x) ψ_j(u + x) dx| ≤ (1/θ) ∫_{Ici 0} |ψ_j|`
          have htr : IntegrableOn (fun x => psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
            have h1 := hψ.1.mono_set (fun z (hz : z ∈ Set.Icc u (u + 1)) => le_trans hu0 hz.1)
            rw [← integrable_indicator_iff measurableSet_Icc]
            have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => psiDual 1 (symF K j) (u + x)) =
                fun x => Set.indicator (Set.Icc u (u + 1)) (psiDual 1 (symF K j)) (u + x) := by
              ext x
              have hiff : (u + x ∈ Set.Icc u (u + 1)) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
                constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
              by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
              · simp [hx, hiff.mpr hx]
              · simp [hx, show u + x ∉ Set.Icc u (u + 1) from fun h => hx (hiff.mp h)]
            rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).comp_add_left u
          have hfψ_int : IntegrableOn (fun x => symF K j x * psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume :=
            (htr.abs.const_mul (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))).mono'
              ((symF_meas K j).aestronglyMeasurable.mul htr.aestronglyMeasurable)
              (Filter.Eventually.of_forall (fun x => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
                have hle : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
                  dsimp [symF, symBoxcar]; split_ifs
                  · exact le_refl _
                  · positivity
                nlinarith [abs_nonneg (psiDual 1 (symF K j) (u + x))]))
          calc |∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)|
              = ‖∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖symF K j x * psiDual 1 (symF K j) (u + x)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * |psiDual 1 (symF K j) (u + x)| := by
                refine MeasureTheory.setIntegral_mono_on hfψ_int.norm (htr.abs.const_mul _) measurableSet_Icc (fun x _ => ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
                have hle : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
                  dsimp [symF, symBoxcar]; split_ifs
                  · exact le_refl _
                  · positivity
                nlinarith [abs_nonneg (psiDual 1 (symF K j) (u + x))]
            _ = (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * ∫ x in Set.Icc (0 : ℝ) 1, |psiDual 1 (symF K j) (u + x)| :=
                MeasureTheory.integral_const_mul _ _
            _ ≤ (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) * ∫ z in Set.Ici (0 : ℝ), |psiDual 1 (symF K j) z| := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hsh : ∫ x in Set.Icc (0 : ℝ) 1, |psiDual 1 (symF K j) (u + x)| =
                    ∫ z in Set.Icc u (u + 1), |psiDual 1 (symF K j) z| := by
                  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
                  have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
                    (fun z => Set.indicator (Set.Icc u (u + 1)) (fun z => |psiDual 1 (symF K j) z|) z) u
                  rw [← h1]; congr 1; ext x
                  have hiff : (u + x ∈ Set.Icc u (u + 1)) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
                    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
                  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
                  · simp [hx, hiff.mpr hx]
                  · simp [hx, show u + x ∉ Set.Icc u (u + 1) from fun h => hx (hiff.mp h)]
                rw [hsh]
                exact MeasureTheory.setIntegral_mono_set hψ.1.abs
                  (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                  (Filter.Eventually.of_forall (fun z hz => le_trans hu0 hz.1))
        · -- For `u > 2`, `|ψ_j(u + x)| = |rawOmega_j(u + x) - 1| ≤ ((3 - e)/2) * 2^{-⌊u - 2⌋} ≤ 2 * exp(-log 2 * (u - 2))`!
          push Not at hu2
          have hpt_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |psiDual 1 (symF K j) (u + x)| ≤ 2 * Real.exp (-(Real.log 2) * (u - 2)) := by
            intro x hx
            have htail := rawOmega_tail_bound hK j (by linarith [hx.1] : 2 ≤ u + x)
            have heq : rawOmega K j (u + x) - 1 = psiDual 1 (symF K j) (u + x) := by unfold rawOmega; ring
            rw [heq] at htail
            set n := Nat.floor (u + x - 2)
            have hn : u - 2 < (n : ℝ) + 1 := by linarith [Nat.lt_floor_add_one (u + x - 2), hx.1]
            have hpow_eq : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2) * (n : ℝ)) := by
              rw [show -(Real.log 2) * (n : ℝ) = (n : ℝ) * (-Real.log 2) by ring,
                Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
            have hexp_le : Real.exp (-(Real.log 2) * (n : ℝ)) ≤ 2 * Real.exp (-(Real.log 2) * (u - 2)) := by
              have h1 : Real.exp (-(Real.log 2) * (n : ℝ)) ≤ Real.exp (-(Real.log 2) * (u - 3)) :=
                Real.exp_le_exp.mpr (by
                  have hm := mul_le_mul_of_nonneg_left (show u - 3 ≤ (n : ℝ) by linarith) (le_of_lt hlog2)
                  linarith [hm])
              have h2 : Real.exp (-(Real.log 2) * (u - 3)) = 2 * Real.exp (-(Real.log 2) * (u - 2)) := by
                rw [show -(Real.log 2) * (u - 3) = Real.log 2 + -(Real.log 2) * (u - 2) by ring,
                  Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              linarith [h1, h2]
            have h3e : (3 - Real.exp 1) / 2 ≤ 1 := by linarith [exp_one_gt]
            have h3e0 : 0 ≤ (3 - Real.exp 1) / 2 := by linarith [exp_one_lt]
            have hexp0 : 0 ≤ Real.exp (-(Real.log 2) * (u - 2)) := le_of_lt (Real.exp_pos _)
            calc |psiDual 1 (symF K j) (u + x)| ≤ ((3 - Real.exp 1) / 2) * (1 / 2 : ℝ) ^ n := htail
              _ = ((3 - Real.exp 1) / 2) * Real.exp (-(Real.log 2) * (n : ℝ)) := by rw [hpow_eq]
              _ ≤ ((3 - Real.exp 1) / 2) * (2 * Real.exp (-(Real.log 2) * (u - 2))) := mul_le_mul_of_nonneg_left hexp_le h3e0
              _ ≤ 1 * (2 * Real.exp (-(Real.log 2) * (u - 2))) :=
                  mul_le_mul_of_nonneg_right h3e (mul_nonneg (by norm_num) hexp0)
              _ = 2 * Real.exp (-(Real.log 2) * (u - 2)) := one_mul _
          have hfψ_int : IntegrableOn (fun x => symF K j x * psiDual 1 (symF K j) (u + x)) (Set.Icc (0 : ℝ) 1) volume := by
            have hψ_meas : Measurable (psiDual 1 (symF K j)) := by
              unfold psiDual psiF1 psiF2 psiF3
              exact ((measurable_const.mul (symF_meas K j)).add
                (measurable_const.mul ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
                  ((renewalG_measurable.comp ((measurable_fst.sub measurable_snd).div_const 1)).mul
                    ((symF_meas K j).comp measurable_snd)) measurable_const).stronglyMeasurable.integral_prod_right).measurable)).add
                (Measurable.ite (measurableSet_le measurable_id measurable_const)
                  (((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
                    ((symF_meas K j).comp measurable_snd) measurable_const).stronglyMeasurable.integral_prod_right).measurable.neg)
                  measurable_const)
            refine ((symF_int K j).1.const_mul (2 * Real.exp (-(Real.log 2) * (u - 2)))).integrableOn.mono'
              ((symF_meas K j).mul (hψ_meas.comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
            have hm := mul_le_mul_of_nonneg_left (hpt_bd x hx) (symF_nonneg hK j x)
            linarith [hm]
          calc |∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)|
              = ‖∫ x in Set.Icc (0 : ℝ) 1, symF K j x * psiDual 1 (symF K j) (u + x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖symF K j x * psiDual 1 (symF K j) (u + x)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, (2 * Real.exp (-(Real.log 2) * (u - 2))) * symF K j x := by
                refine MeasureTheory.setIntegral_mono_on hfψ_int.norm ((symF_int K j).1.const_mul _).integrableOn
                  measurableSet_Icc (fun x hx => ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
                have hm := mul_le_mul_of_nonneg_left (hpt_bd x hx) (symF_nonneg hK j x)
                linarith [hm]
            _ = (2 * Real.exp (-(Real.log 2) * (u - 2))) * ∫ x in Set.Icc (0 : ℝ) 1, symF K j x :=
                MeasureTheory.integral_const_mul _ _
            _ = 2 * Real.exp (-(Real.log 2) * (u - 2)) := by
                have hmass : ∫ x in Set.Icc (0 : ℝ) 1, symF K j x = 1 := by
                  rw [← integral_indicator measurableSet_Icc]
                  have heq : Set.indicator (Set.Icc (0 : ℝ) 1) (symF K j) = symF K j := by
                    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
                    · exact Set.indicator_of_mem hx _
                    · rw [Set.indicator_of_notMem hx, symF_supp_Icc hK j hx]
                  rw [heq]; exact symF_mass hK j
                rw [hmass, mul_one]

/-- Step 1 of `symB_upper_bound`: exact raw infinite-horizon energy bound
`1 + 2 ∑_j p_j ∫_{Ici 0} (rawOmega_j^2 - 1) ≤ 2 / 3 + 100 / K^2`. -/
lemma symB_raw_energy_ub {K : ℕ} (hK : 1 ≤ K) :
    1 + 2 * ∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1) ≤
    2 / 3 + 100 / (K : ℝ) ^ 2 := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hsplit_j : ∀ j : Fin K,
      ∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1) =
      (∫ z in Set.Ici (0 : ℝ), 2 * psiDual 1 (symF K j) z * rawOmega K j z) -
      (∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2) := by
    intro j
    have hψ := symF_psiDual_int K j
    have h1 : IntegrableOn (fun z => 2 * psiDual 1 (symF K j) z * rawOmega K j z) (Set.Ici (0 : ℝ)) volume := by
      have heq : (fun z => 2 * psiDual 1 (symF K j) z * rawOmega K j z) =
          fun z => 2 * psiDual 1 (symF K j) z + 2 * (psiDual 1 (symF K j) z) ^ 2 := by
        ext z; unfold rawOmega; ring
      rw [heq]; exact (hψ.1.const_mul 2).add (hψ.2.const_mul 2)
    rw [← MeasureTheory.integral_sub h1 hψ.2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun z _ => ?_)
    unfold rawOmega; ring
  simp_rw [hsplit_j]
  have hsum_split :
      1 + 2 * ∑ j : Fin K, symP K j *
        ((∫ z in Set.Ici (0 : ℝ), 2 * psiDual 1 (symF K j) z * rawOmega K j z) -
         (∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2)) =
      (∑ j : Fin K, symP K j * (1 - 2 * ∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2)) +
      2 * (∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), 2 * psiDual 1 (symF K j) z * rawOmega K j z) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, symP_sum hK]
    have h1 : ∑ j : Fin K, symP K j * (2 * ∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2) =
        2 * ∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  -- Part A: Exact dual identity at `w = 1` gives `4/3 - (1/2) a_K = 2/3 + 2 / (3 (3 K^2 + 1))`!
  have hpartA : ∑ j : Fin K, symP K j * (1 - 2 * ∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2) =
      4 / 3 - (1 / 2 : ℝ) * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) := by
    have hterm : ∀ j : Fin K,
        1 - 2 * ∫ z in Set.Ici (0 : ℝ), (psiDual 1 (symF K j) z) ^ 2 =
        4 / 3 - (1 / 2 : ℝ) * autocorr (symF K j) 0 := by
      intro j
      have hd := dual_quadratic_identity (w := 1) (symF_meas K j) (symF_int K j).1 (symF_int K j).2
        (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j) (by norm_num)
      have hsym : (fun x => symF K j (1 - x)) = symF K j := by ext x; exact symBoxcar_sym _ x
      rw [hsym] at hd
      have hH_val : ∫ s in Set.Ioo (0 : ℝ) 1, 1 * renewalH (s / 1) * autocorr (symF K j) s = 4 / 3 := by
        have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            1 * renewalH (s / 1) * autocorr (symF K j) s = (8 / 3 : ℝ) * autocorr (symF K j) s := by
          intro s hs
          rw [one_mul, div_one, renewalH_eq_eight_thirds (le_of_lt hs.1) hs.2]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
          autocorr_integral_half (symF_int K j).1 (symF_int K j).2
            (fun x hx => symF_supp_Icc hK j hx) (symF_mass hK j)]
        ring
      rw [hH_val] at hd; linarith
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, symP_sum hK, one_mul]
    congr 1
    rw [← symF_mixed_energy hK, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [autocorr_zero]; ring)
  -- Bound `|symDelta K 0 + ∫_{Ici 0} r(u) δ(u) du| ≤ 19 / K^2`!
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he1 : Real.exp 1 < 4 := by linarith [exp_one_lt]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hδ0 : symDelta K 0 ≤ 7 / (2 * (K : ℝ) ^ 2) := by
    have h := (abs_le.mp (symDelta_bound hK 0 (le_refl 0))).2
    simpa using h
  have hδ_int_ub : ∫ u in Set.Ici (0 : ℝ), renewalR u * symDelta K u ≤ 45 / (K : ℝ) ^ 2 := by
    have hdom1 : IntegrableOn (fun u => Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => 21 / (2 * (K : ℝ) ^ 2)) u) (Set.Ici 0) volume :=
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
    have hdom2 : IntegrableOn (fun u => (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (a := -Real.log 2) (by linarith) 0).const_mul _)
    have hδ_int : IntegrableOn (fun u => renewalR u * symDelta K u) (Set.Ici (0 : ℝ)) volume := by
      have hRK_cont : Continuous (discreteBoxcarR K) := by
        unfold discreteBoxcarR
        exact continuous_finset_sum' _ (fun j _ => continuous_const.mul
          (continuous_const.mul (continuous_const.max (continuous_const.sub ((continuous_abs.mul continuous_const).div_const _)))))
      have hΔ_meas : Measurable (fun s => discreteBoxcarR K s - linAutocorr s) :=
        hRK_cont.measurable.sub linAutocorr_measurable
      have hδ_meas : Measurable (symDelta K) := by
        unfold symDelta
        exact (measurable_const.mul hΔ_meas).add (measurable_const.mul
          ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            ((renewalR_measurable.comp (measurable_fst.sub measurable_snd)).mul (hΔ_meas.comp measurable_snd))
            measurable_const).stronglyMeasurable.integral_prod_right).measurable)
      refine (hdom1.add hdom2).mono' (renewalR_measurable.mul hδ_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [renewalR_ge_one hu0])]
      simp only [Pi.add_apply]
      have hR3 := renewalR_le_three hu0
      have hb := symDelta_bound hK u hu0
      by_cases hu2 : u ≤ 2
      · simp only [hu2, ↓reduceIte] at hb
        rw [Set.indicator_of_mem (show u ∈ Set.Icc (0 : ℝ) 2 from ⟨hu0, hu2⟩)]
        have h2nn : 0 ≤ (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by positivity
        have hmul : renewalR u * |symDelta K u| ≤ 3 * (7 / (2 * (K : ℝ) ^ 2)) :=
          mul_le_mul hR3 hb (abs_nonneg _) (by norm_num)
        have h21 : (3 : ℝ) * (7 / (2 * (K : ℝ) ^ 2)) = 21 / (2 * (K : ℝ) ^ 2) := by ring
        linarith [hmul, h21, h2nn]
      · simp only [hu2, ↓reduceIte] at hb
        rw [Set.indicator_of_notMem (show u ∉ Set.Icc (0 : ℝ) 2 from fun h => hu2 h.2), zero_add]
        have hmul : renewalR u * |symDelta K u| ≤ 3 * ((4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) :=
          mul_le_mul hR3 hb (abs_nonneg _) (by norm_num)
        have h12 : (3 : ℝ) * ((4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) =
            (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by ring
        linarith [hmul, h12]
    have hle : ∫ u in Set.Ici (0 : ℝ), renewalR u * symDelta K u ≤
        (∫ u in Set.Ici (0 : ℝ), Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => 21 / (2 * (K : ℝ) ^ 2)) u) +
        (∫ u in Set.Ici (0 : ℝ), (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) := by
      rw [← MeasureTheory.integral_add hdom1 hdom2]
      refine MeasureTheory.setIntegral_mono_on hδ_int (hdom1.add hdom2) measurableSet_Ici (fun u hu0 => ?_)
      have hR0 := renewalR_ge_one hu0
      have hR3 := renewalR_le_three hu0
      have hb := symDelta_bound hK u hu0
      have h1 : renewalR u * symDelta K u ≤ renewalR u * |symDelta K u| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      by_cases hu2 : u ≤ 2
      · simp only [hu2, ↓reduceIte] at hb
        rw [Set.indicator_of_mem (show u ∈ Set.Icc (0 : ℝ) 2 from ⟨hu0, hu2⟩)]
        have h2nn : 0 ≤ (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by positivity
        have hmul : renewalR u * |symDelta K u| ≤ 3 * (7 / (2 * (K : ℝ) ^ 2)) :=
          mul_le_mul hR3 hb (abs_nonneg _) (by norm_num)
        have h21 : (3 : ℝ) * (7 / (2 * (K : ℝ) ^ 2)) = 21 / (2 * (K : ℝ) ^ 2) := by ring
        linarith [h1, hmul, h21, h2nn]
      · simp only [hu2, ↓reduceIte] at hb
        rw [Set.indicator_of_notMem (show u ∉ Set.Icc (0 : ℝ) 2 from fun h => hu2 h.2), zero_add]
        have hmul : renewalR u * |symDelta K u| ≤ 3 * ((4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) :=
          mul_le_mul hR3 hb (abs_nonneg _) (by norm_num)
        have h12 : (3 : ℝ) * ((4 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u)) =
            (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) := by ring
        linarith [h1, hmul, h12]
    have hval1 : ∫ u in Set.Ici (0 : ℝ), Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => 21 / (2 * (K : ℝ) ^ 2)) u =
        21 / (K : ℝ) ^ 2 := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc,
        show Set.Ici (0 : ℝ) ∩ Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) 2 by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩,
        MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    have hval2 : ∫ u in Set.Ici (0 : ℝ), (12 / (K : ℝ) ^ 2) * Real.exp (-(Real.log 2) * u) ≤ 24 / (K : ℝ) ^ 2 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (by linarith : -Real.log 2 < 0) (0 : ℝ)]
      simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
      have hinv : (Real.log 2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlog2 (by norm_num)]; linarith
      have hnn : 0 ≤ 12 / (K : ℝ) ^ 2 := by positivity
      calc (12 / (K : ℝ) ^ 2) * (1 / Real.log 2) = (12 / (K : ℝ) ^ 2) * (Real.log 2)⁻¹ := by ring
        _ ≤ (12 / (K : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hinv hnn
        _ = 24 / (K : ℝ) ^ 2 := by ring
    have h45 : 21 / (K : ℝ) ^ 2 + 24 / (K : ℝ) ^ 2 = 45 / (K : ℝ) ^ 2 := by ring
    linarith [hle, hval1, hval2, h45]
  -- Combine `hsum_split`, `hpartA`, `symB_cross_eq hK`, `hδ0`, `hδ_int_ub`!
  have hpartA_ub : 4 / 3 - (1 / 2 : ℝ) * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) ≤ 2 / 3 + 1 / (K : ℝ) ^ 2 := by
    have hdiff : (4 / 3 - (1 / 2 : ℝ) * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1))) - 2 / 3 =
        2 / (3 * (3 * (K : ℝ) ^ 2 + 1)) := by
      field_simp [show (3 * (K : ℝ) ^ 2 + 1) ≠ 0 by positivity]; ring
    have hle : 2 / (3 * (3 * (K : ℝ) ^ 2 + 1)) ≤ 1 / (K : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  rw [hsum_split, hpartA, symB_cross_eq hK]
  have h97 : 2 * (7 / (2 * (K : ℝ) ^ 2) + 45 / (K : ℝ) ^ 2) = 97 / (K : ℝ) ^ 2 := by ring
  have h100 : 1 / (K : ℝ) ^ 2 + 97 / (K : ℝ) ^ 2 + 2 * (1 / (K : ℝ) ^ 2) = 100 / (K : ℝ) ^ 2 := by ring
  have hposK : 0 ≤ 1 / (K : ℝ) ^ 2 := by positivity
  linarith [hpartA_ub, hδ0, hδ_int_ub, h97, h100, hposK]

/-- Explicit uniform upper bound on `symB K`: `symB K ≤ 2 / 3 + 700 / K` for all `K ≥ 1`. -/
theorem symB_upper_bound {K : ℕ} (hK : 1 ≤ K) :
    symB K ≤ 2 / 3 + 700 / (K : ℝ) := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  set L : ℝ := (symL K : ℝ)
  have hL_eq : L = (K : ℝ) + 4 := by dsimp [L, symL]; push_cast; ring
  have hL5 : 5 ≤ L := by linarith
  have hraw_energy_ub := symB_raw_energy_ub hK
  -- Step 2: Elementary bound `symEta K ≤ 1 / K^2` for all `K ≥ 1`
  have hpow_le_inv_sq : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 / (K : ℝ) ^ 2 := by
    have hnat : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ m ih =>
        rcases m with _ | _ | _ | k
        · norm_num
        · norm_num
        · norm_num
        · have ih' : ((k : ℝ) + 3) ^ 2 ≤ (2 : ℝ) ^ (k + 4) := by
            have hcast1 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
            rw [← hcast1]; exact ih
          have hpow : (2 : ℝ) ^ (k + 3 + 1 + 1) = 2 * (2 : ℝ) ^ (k + 4) := by
            rw [show k + 3 + 1 + 1 = (k + 4) + 1 by omega, pow_succ']
          have hcast : ((k + 3 + 1 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
          rw [hcast, hpow]
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
          nlinarith [ih', hk0]
    have h1 := hnat K
    rw [one_div, inv_pow, div_eq_mul_inv, one_mul]
    exact inv_anti₀ (by positivity) h1
  have heta_ub : symEta K ≤ 1 / (K : ℝ) ^ 2 := by
    unfold symEta
    have h3e0 : 0 ≤ (3 - Real.exp 1) / 2 := by linarith [exp_one_lt]
    have h3e1 : (3 - Real.exp 1) / 2 ≤ 1 := by linarith [exp_one_gt]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
    nlinarith
  have heta_nn : 0 ≤ symEta K := by
    unfold symEta
    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    positivity
  -- Step 3: Truncation tail bound: `∫_{Icc 0 L} (rawOmega_j^2 - 1) ≤ ∫_{Ici 0} (rawOmega_j^2 - 1) + 4 / K^2`
  have htrunc_j : ∀ j : Fin K,
      ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1) ≤
      (∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1)) + 4 / (K : ℝ) ^ 2 := by
    intro j
    have hψ := symF_psiDual_int K j
    have hraw_int : IntegrableOn (fun z => (rawOmega K j z) ^ 2 - 1) (Set.Ici (0 : ℝ)) volume := by
      have heq : (fun z => (rawOmega K j z) ^ 2 - 1) =
          fun z => 2 * psiDual 1 (symF K j) z + (psiDual 1 (symF K j) z) ^ 2 := by
        ext z; unfold rawOmega; ring
      rw [heq]; exact (hψ.1.const_mul 2).add hψ.2
    have hsplit : ∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1) =
        (∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
        (∫ z in Set.Ioi L, ((rawOmega K j z) ^ 2 - 1)) := by
      have hunion : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) L ∪ Set.Ioi L := by
        ext z; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
        constructor
        · intro hz; by_cases h : z ≤ L; exact Or.inl ⟨hz, h⟩; exact Or.inr (not_le.mp h)
        · rintro (⟨hz, _⟩ | hz); exact hz; linarith
      have hdisj : Disjoint (Set.Icc (0 : ℝ) L) (Set.Ioi L) :=
        Set.disjoint_left.mpr (fun z h1 h2 => not_lt.mpr h1.2 h2)
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hraw_int.mono_set (fun z hz => hz.1))
        (hraw_int.mono_set (fun z hz => by show 0 ≤ z; have hzL : L < z := hz; linarith [hL5, hzL]))]
    -- Lower bound `∫_{Ioi L} ((rawOmega_j)^2 - 1) ≥ - 4 / K^2`!
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      have he1 : Real.exp 1 < 4 := by linarith [exp_one_lt]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have htail_dom : IntegrableOn (fun z : ℝ => -(2 * Real.exp (3 * Real.log 2)) * Real.exp (-(Real.log 2) * z))
        (Set.Ioi L) volume :=
      (integrableOn_exp_mul_Ioi (a := -Real.log 2) (by linarith) L).const_mul _
    have htail_lb : ∫ z in Set.Ioi L, (-(2 * Real.exp (3 * Real.log 2)) * Real.exp (-(Real.log 2) * z)) ≤
        ∫ z in Set.Ioi L, ((rawOmega K j z) ^ 2 - 1) := by
      refine MeasureTheory.setIntegral_mono_on htail_dom
        (hraw_int.mono_set (fun z hz => by show 0 ≤ z; have hzL : L < z := hz; linarith [hL5, hzL]))
        measurableSet_Ioi (fun z hz => ?_)
      have hzL : L < z := hz
      have hz2 : 2 ≤ z := by linarith [hL5, hzL]
      have htb := rawOmega_tail_bound hK j hz2
      set n := Nat.floor (z - 2)
      have hn_lt : z - 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z - 2)
      have hpow_eq : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2) * (n : ℝ)) := by
        rw [show -(Real.log 2) * (n : ℝ) = (n : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hexp_le : Real.exp (-(Real.log 2) * (n : ℝ)) ≤ Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h3e : (3 - Real.exp 1) / 2 ≤ 1 := by linarith [exp_one_gt]
      have h3e0 : 0 ≤ (3 - Real.exp 1) / 2 := by linarith [exp_one_lt]
      have hdiff_bd : |rawOmega K j z - 1| ≤ Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z) := by
        calc |rawOmega K j z - 1| ≤ ((3 - Real.exp 1) / 2) * (1 / 2 : ℝ) ^ n := htb
          _ = ((3 - Real.exp 1) / 2) * Real.exp (-(Real.log 2) * (n : ℝ)) := by rw [hpow_eq]
          _ ≤ ((3 - Real.exp 1) / 2) * (Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z)) :=
              mul_le_mul_of_nonneg_left hexp_le h3e0
          _ ≤ 1 * (Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z)) :=
              mul_le_mul_of_nonneg_right h3e (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
          _ = Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z) := one_mul _
      have hge1 : -(Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * z)) ≤ rawOmega K j z - 1 :=
        (abs_le.mp hdiff_bd).1
      have hsq : (rawOmega K j z) ^ 2 - 1 = 2 * (rawOmega K j z - 1) + (rawOmega K j z - 1) ^ 2 := by ring
      have hsq_nn : 0 ≤ (rawOmega K j z - 1) ^ 2 := sq_nonneg _
      linarith [hsq, hsq_nn, hge1]
    have htail_val : -(4 / (K : ℝ) ^ 2) ≤
        ∫ z in Set.Ioi L, (-(2 * Real.exp (3 * Real.log 2)) * Real.exp (-(Real.log 2) * z)) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -Real.log 2 < 0) L]
      have hexp_comb : Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * L) = (1 / 2 : ℝ) ^ (K + 1) := by
        rw [← Real.exp_add, show 3 * Real.log 2 + -(Real.log 2) * L = ((K + 1 : ℕ) : ℝ) * (-Real.log 2) by
          rw [hL_eq]; push_cast; ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hrew : -(2 * Real.exp (3 * Real.log 2)) * (-Real.exp (-Real.log 2 * L) / -Real.log 2) =
          -(2 / Real.log 2) * (Real.exp (3 * Real.log 2) * Real.exp (-(Real.log 2) * L)) := by
        field_simp [ne_of_gt hlog2]
      rw [hrew, hexp_comb]
      have hinv : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hlog2]; linarith
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      have h1 : (2 / Real.log 2) * (1 / 2 : ℝ) ^ (K + 1) ≤ 4 * (1 / (K : ℝ) ^ 2) :=
        mul_le_mul hinv hpow_le_inv_sq hnn (by norm_num)
      have h4eq : 4 * (1 / (K : ℝ) ^ 2) = 4 / (K : ℝ) ^ 2 := by ring
      linarith [h1, h4eq]
    linarith
  -- Step 4: Expand `(hatOmega_j)^2 - 1` on `[0, L]` and combine!
  have htrunc_sum : 1 + 2 * ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1) ≤
      2 / 3 + 108 / (K : ℝ) ^ 2 := by
    have h1 : ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1) ≤
        (∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1)) + 4 / (K : ℝ) ^ 2 := by
      calc ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)
          ≤ ∑ j : Fin K, symP K j * ((∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1)) + 4 / (K : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (htrunc_j j) (symP_nonneg hK j))
        _ = (∑ j : Fin K, symP K j * ∫ z in Set.Ici (0 : ℝ), ((rawOmega K j z) ^ 2 - 1)) + 4 / (K : ℝ) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, symP_sum hK, one_mul]
    have h108eq : 100 / (K : ℝ) ^ 2 + 2 * (4 / (K : ℝ) ^ 2) = 108 / (K : ℝ) ^ 2 := by ring
    linarith [hraw_energy_ub, h1, h108eq]
  have hraw_sq_sum : ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2 ≤ 60 * (K : ℝ) := by
    have haddL : ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2 =
        L + ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1) := by
      have hterm : ∀ j : Fin K, ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2 =
          L + ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1) := by
        intro j
        have hψ := symF_psiDual_int K j
        have hint : IntegrableOn (fun z => (rawOmega K j z) ^ 2 - 1) (Set.Icc (0 : ℝ) L) volume := by
          have heq : (fun z => (rawOmega K j z) ^ 2 - 1) = fun z => 2 * psiDual 1 (symF K j) z + (psiDual 1 (symF K j) z) ^ 2 := by
            ext z; unfold rawOmega; ring
          rw [heq]; exact IntegrableOn.mono_set ((hψ.1.const_mul 2).add hψ.2) (fun z hz => hz.1)
        have h1 : (∫ z in Set.Icc (0 : ℝ) L, (1 : ℝ)) = L := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]; ring
        have hadd := MeasureTheory.integral_add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) hint
        rw [h1] at hadd
        rw [← hadd]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun z _ => by ring)
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, symP_sum hK, one_mul]
    rw [haddL]
    have hK2 : 1 / (K : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h108 : 108 / (K : ℝ) ^ 2 ≤ 108 := by
      have : 108 / (K : ℝ) ^ 2 = 108 * (1 / (K : ℝ) ^ 2) := by ring
      linarith
    linarith
  have hhat_diff_j : ∀ j : Fin K,
      ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) ≤
      (∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
      (1 / (K : ℝ) ^ 2) * (∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
      (3 / (K : ℝ) ^ 2) * (L + ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
      (1 / (K : ℝ) ^ 4) * L := by
    intro j
    have hψ := symF_psiDual_int K j
    have hraw1 : IntegrableOn (rawOmega K j) (Set.Icc (0 : ℝ) L) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hψ.1.mono_set (fun z hz => hz.1))
    have hraw2 : IntegrableOn (fun z => (rawOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume := by
      have heq : (fun z => (rawOmega K j z) ^ 2) = fun z => 1 + 2 * psiDual 1 (symF K j) z + (psiDual 1 (symF K j) z) ^ 2 := by
        ext z; unfold rawOmega; ring
      rw [heq]
      exact ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
        (IntegrableOn.mono_set (hψ.1.const_mul 2) (fun z hz => hz.1))).add
        (hψ.2.mono_set (fun z hz => hz.1))
    have hhat2_int : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - 1) (Set.Icc (0 : ℝ) L) volume :=
      (hatOmega_integrableOn_Icc K j).2.sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
    have heps_bd : 2 * symEps K + (symEps K) ^ 2 ≤ 1 / (K : ℝ) ^ 2 := by
      unfold symEps
      have h1 : 1 / (3 * (K : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have hsq : (1 / (3 * (K : ℝ) ^ 2)) ^ 2 ≤ 1 / (3 * (K : ℝ) ^ 2) := by
        have hnn : 0 ≤ 1 / (3 * (K : ℝ) ^ 2) := by positivity
        nlinarith [h1, hnn]
      have h3 : 3 * (1 / (3 * (K : ℝ) ^ 2)) = 1 / (K : ℝ) ^ 2 := by field_simp [hKne]
      linarith
    have hcross_bd : 2 * (1 + symEps K) * symEta K ≤ 3 / (K : ℝ) ^ 2 := by
      have heps1 : symEps K ≤ 1 / 3 := by unfold symEps; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h1 : 2 * (1 + symEps K) ≤ 3 := by linarith
      have hmul := mul_le_mul h1 heta_ub heta_nn (by norm_num)
      have h3eq : 3 * (1 / (K : ℝ) ^ 2) = 3 / (K : ℝ) ^ 2 := by ring
      linarith [hmul, h3eq]
    have heta2_bd : (symEta K) ^ 2 ≤ 1 / (K : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ heta_nn heta_ub 2
      rw [div_pow, one_pow, show ((K : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 4 by ring] at h1
      exact h1
    have hrhs_int : IntegrableOn (fun z =>
        ((rawOmega K j z) ^ 2 - 1) + (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2 +
        (3 / (K : ℝ) ^ 2) * (1 + (rawOmega K j z) ^ 2) + (1 / (K : ℝ) ^ 4)) (Set.Icc (0 : ℝ) L) volume :=
      (((hraw2.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))).add (hraw2.const_mul _)).add
        (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hraw2).const_mul _)).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hle := MeasureTheory.setIntegral_mono_on hhat2_int hrhs_int measurableSet_Icc (fun z hz => by
      have hz' : 0 ≤ z ∧ z ≤ (symL K : ℝ) := hz
      simp only [hatOmega, hz', and_self, ↓reduceIte]
      have hraw_nn := rawOmega_nonneg hK j hz.1
      have hraw_le : rawOmega K j z ≤ 1 + (rawOmega K j z) ^ 2 := by nlinarith [sq_nonneg (rawOmega K j z - 1 / 2)]
      have hexp : ((1 + symEps K) * rawOmega K j z + symEta K) ^ 2 - 1 =
          ((rawOmega K j z) ^ 2 - 1) + (2 * symEps K + (symEps K) ^ 2) * (rawOmega K j z) ^ 2 +
          (2 * (1 + symEps K) * symEta K) * rawOmega K j z + (symEta K) ^ 2 := by ring
      rw [hexp]
      have h1 : (2 * symEps K + (symEps K) ^ 2) * (rawOmega K j z) ^ 2 ≤ (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2 :=
        mul_le_mul_of_nonneg_right heps_bd (sq_nonneg _)
      have h2 : (2 * (1 + symEps K) * symEta K) * rawOmega K j z ≤ (3 / (K : ℝ) ^ 2) * (1 + (rawOmega K j z) ^ 2) :=
        mul_le_mul hcross_bd hraw_le hraw_nn (by positivity)
      linarith)
    have hLval : ∫ _ in Set.Icc (0 : ℝ) L, (1 : ℝ) = L := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]; ring
    have hrhs_eval : ∫ z in Set.Icc (0 : ℝ) L,
        (((rawOmega K j z) ^ 2 - 1) + (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2 +
         (3 / (K : ℝ) ^ 2) * (1 + (rawOmega K j z) ^ 2) + (1 / (K : ℝ) ^ 4)) =
        (∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
        (1 / (K : ℝ) ^ 2) * (∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
        (3 / (K : ℝ) ^ 2) * (L + ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
        (1 / (K : ℝ) ^ 4) * L := by
      have ha1 : IntegrableOn (fun z => (rawOmega K j z) ^ 2 - 1) (Set.Icc (0 : ℝ) L) volume :=
        hraw2.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have ha2 : IntegrableOn (fun z => (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume :=
        hraw2.const_mul _
      have ha12 : IntegrableOn (fun z => ((rawOmega K j z) ^ 2 - 1) + (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2)
          (Set.Icc (0 : ℝ) L) volume := ha1.add ha2
      have ha3a : IntegrableOn (fun z => 1 + (rawOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hraw2
      have ha3 : IntegrableOn (fun z => (3 / (K : ℝ) ^ 2) * (1 + (rawOmega K j z) ^ 2)) (Set.Icc (0 : ℝ) L) volume :=
        ha3a.const_mul _
      have ha123 : IntegrableOn (fun z => ((rawOmega K j z) ^ 2 - 1) + (1 / (K : ℝ) ^ 2) * (rawOmega K j z) ^ 2 +
          (3 / (K : ℝ) ^ 2) * (1 + (rawOmega K j z) ^ 2)) (Set.Icc (0 : ℝ) L) volume := ha12.add ha3
      have hI_add : ∀ {u v : ℝ → ℝ}, IntegrableOn u (Set.Icc (0 : ℝ) L) volume → IntegrableOn v (Set.Icc (0 : ℝ) L) volume →
          ∫ z in Set.Icc (0 : ℝ) L, (u z + v z) = (∫ z in Set.Icc (0 : ℝ) L, u z) + (∫ z in Set.Icc (0 : ℝ) L, v z) :=
        fun hu hv => MeasureTheory.integral_add hu hv
      rw [hI_add ha123 (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        hI_add ha12 ha3, hI_add ha1 ha2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hI_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hraw2,
        hLval, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    linarith
  -- Sum `hhat_diff_j` over `j` with weights `symP K j`!
  unfold symB
  have hsum_le : ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) ≤
      (∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
      (4 / (K : ℝ) ^ 2) * (∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
      (3 / (K : ℝ) ^ 2) * L + (1 / (K : ℝ) ^ 4) * L := by
    calc ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1)
        ≤ ∑ j : Fin K, symP K j * ((∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
            (4 / (K : ℝ) ^ 2) * (∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
            ((3 / (K : ℝ) ^ 2) * L + (1 / (K : ℝ) ^ 4) * L)) := by
          refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (symP_nonneg hK j))
          have h13 : (1 / (K : ℝ) ^ 2) * (∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
              (3 / (K : ℝ) ^ 2) * (L + ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) =
              (4 / (K : ℝ) ^ 2) * (∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) + (3 / (K : ℝ) ^ 2) * L := by ring
          linarith [hhat_diff_j j, h13]
      _ = (∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((rawOmega K j z) ^ 2 - 1)) +
          (4 / (K : ℝ) ^ 2) * (∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) +
          (3 / (K : ℝ) ^ 2) * L + (1 / (K : ℝ) ^ 4) * L := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, symP_sum hK, one_mul]
          have hpull : ∑ j : Fin K, symP K j * ((4 / (K : ℝ) ^ 2) * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) =
              (4 / (K : ℝ) ^ 2) * ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hpull]; ring
  have hterm1 : (4 / (K : ℝ) ^ 2) * (∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (rawOmega K j z) ^ 2) ≤ 240 / (K : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hraw_sq_sum (by positivity : (0 : ℝ) ≤ 4 / (K : ℝ) ^ 2)
    have hsimp : (4 / (K : ℝ) ^ 2) * (60 * (K : ℝ)) = 240 / (K : ℝ) := by field_simp [hKne]; ring
    linarith
  have hL_le : L ≤ 5 * (K : ℝ) := by linarith
  have hterm2 : (3 / (K : ℝ) ^ 2) * L ≤ 15 / (K : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ 3 / (K : ℝ) ^ 2)
    have hsimp : (3 / (K : ℝ) ^ 2) * (5 * (K : ℝ)) = 15 / (K : ℝ) := by field_simp [hKne]; ring
    linarith
  have hterm3 : (1 / (K : ℝ) ^ 4) * L ≤ 5 / (K : ℝ) := by
    have h1 : (1 / (K : ℝ) ^ 4) * L ≤ (1 / (K : ℝ) ^ 4) * (5 * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    have h2 : (1 / (K : ℝ) ^ 4) * (5 * (K : ℝ)) ≤ 5 / (K : ℝ) := by
      have : (1 / (K : ℝ) ^ 4) * (5 * (K : ℝ)) = 5 / (K : ℝ) ^ 3 := by field_simp [hKne]
      rw [this, div_le_div_iff₀ (by positivity) hKpos]; nlinarith [sq_nonneg ((K : ℝ) - 1)]
    linarith
  have h108_K : 108 / (K : ℝ) ^ 2 ≤ 108 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
  have h700 : 108 / (K : ℝ) + 2 * (240 / (K : ℝ) + 15 / (K : ℝ) + 5 / (K : ℝ)) ≤ 700 / (K : ℝ) := by
    have hsum : 108 / (K : ℝ) + 2 * (240 / (K : ℝ) + 15 / (K : ℝ) + 5 / (K : ℝ)) = 628 / (K : ℝ) := by ring
    rw [hsum, div_le_div_iff₀ hKpos hKpos]; linarith
  linarith

/-! ## Section 5: Atomwise-Symmetric Strong WT-Triple Family & Disproof of COT Conjecture 7.1 Part 2 -/

/-- Centered atomwise-symmetric window `w_j(y) = f_{(j+1)/K}(y - d)` with `d = symL K - 1`. -/
noncomputable def symW (K : ℕ) (j : Fin K) (y : ℝ) : ℝ :=
  symF K j (y - ((symL K : ℝ) - 1))

/-- Atomwise-symmetric strong table `t_j` on `[-υ, 2 υ]` with `υ = 2 * symL K - 1`. -/
noncomputable def symT (K : ℕ) (j : Fin K) (y : ℝ) : ℝ :=
  let L : ℝ := (symL K : ℝ)
  let υ : ℝ := 2 * L - 1
  if -L ≤ y ∧ y ≤ 0 then hatOmega K j (y + L)
  else if 0 < y ∧ y < υ then 1
  else if υ ≤ y ∧ y ≤ υ + L then hatOmega K j (υ + L - y)
  else 0

lemma symB_pos {K : ℕ} (hK : 1 ≤ K) : 0 < symB K := by
  -- Immediate from Proposition 4.2 applied to `(symP K, symF K, hatOmega - 1)`!
  set L : ℝ := (symL K : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L, symL]; push_cast; linarith
  let e : Fin K → ℝ → ℝ := fun j z => if z ∈ Set.Icc (0 : ℝ) L then hatOmega K j z - 1 else 0
  have he_int : ∀ j : Fin K, Integrable (e j) volume := fun j => by
    have hψ := symF_psiDual_int K j
    have hraw1 : IntegrableOn (rawOmega K j) (Set.Icc (0 : ℝ) L) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hψ.1.mono_set (fun z hz => hz.1))
    have heq : e j = Set.indicator (Set.Icc (0 : ℝ) L) (fun z => (1 + symEps K) * rawOmega K j z + (symEta K - 1)) := by
      ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) L
      · have hz' : 0 ≤ z ∧ z ≤ (symL K : ℝ) := hz
        rw [Set.indicator_of_mem hz]; simp only [e, hz, hatOmega, hz', and_self, ↓reduceIte]; ring
      · rw [Set.indicator_of_notMem hz]; simp only [e, hz, ↓reduceIte]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (hraw1.const_mul _).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have he_sq : ∀ j : Fin K, Integrable (fun z => (e j z) ^ 2) volume := fun j => by
    have hψ := symF_psiDual_int K j
    have hraw1 : IntegrableOn (rawOmega K j) (Set.Icc (0 : ℝ) L) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hψ.1.mono_set (fun z hz => hz.1))
    have hraw2 : IntegrableOn (fun z => (rawOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume := by
      have heq : (fun z => (rawOmega K j z) ^ 2) = fun z => 1 + 2 * psiDual 1 (symF K j) z + (psiDual 1 (symF K j) z) ^ 2 := by
        ext z; unfold rawOmega; ring
      rw [heq]
      exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (IntegrableOn.mono_set (hψ.1.const_mul 2) (fun z hz => hz.1))).add
        (hψ.2.mono_set (fun z hz => hz.1))
    have heq : (fun z => (e j z) ^ 2) = Set.indicator (Set.Icc (0 : ℝ) L)
        (fun z => (1 + symEps K) ^ 2 * (rawOmega K j z) ^ 2 +
          (2 * (1 + symEps K) * (symEta K - 1)) * rawOmega K j z + (symEta K - 1) ^ 2) := by
      ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) L
      · have hz' : 0 ≤ z ∧ z ≤ (symL K : ℝ) := hz
        rw [Set.indicator_of_mem hz]; simp only [e, hz, hatOmega, hz', and_self, ↓reduceIte]; ring
      · rw [Set.indicator_of_notMem hz]; simp only [e, hz, ↓reduceIte, zero_pow two_ne_zero]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact ((hraw2.const_mul _).add (hraw1.const_mul _)).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hcov : ∀ u ∈ Set.Icc (0 : ℝ) L, 0 ≤ ∑ j : Fin K, symP K j * ∫ x, symF K j x * e j (u + x) := by
    intro u hu
    have hterm : ∀ j : Fin K, ∫ x, symF K j x * e j (u + x) =
        (∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j (u + x)) - 1 := by
      intro j
      have h1 : ∫ x, symF K j x * e j (u + x) = (∫ x, symF K j x * (1 + e j (u + x))) - 1 := by
        have hadd : (fun x => symF K j x * (1 + e j (u + x))) = fun x => symF K j x + symF K j x * e j (u + x) := by
          ext x; ring
        rw [hadd, integral_add (symF_int K j).1
          (integrable_mul_of_sq_integrable (symF_int K j).1 ((he_int j).comp_add_left u)
            (symF_int K j).2 ((he_sq j).comp_add_left u)), symF_mass hK j]
        ring
      rw [h1]; congr 1
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, e]
        by_cases hmem : u + x ∈ Set.Icc (0 : ℝ) L
        · simp [hmem]
        · have hnot : ¬ (0 ≤ u + x ∧ u + x ≤ (symL K : ℝ)) := hmem
          simp only [hmem, ↓reduceIte, add_zero, mul_one, hatOmega, hnot]
      · rw [Set.indicator_of_notMem hx, symF_supp_Icc hK j hx, zero_mul]
    simp_rw [hterm, mul_sub, mul_one, Finset.sum_sub_distrib, symP_sum hK]
    linarith [hatOmega_covering hK hu.1]
  have hprop := prop_4_2_signed_dual_bound hL1 (symP_nonneg hK) (symP_sum hK)
    (ρ := symF K) (e := e) (e' := e)
    (fun j _ => (symF_int K j).1)
    (fun j _ => (symF_int K j).2)
    (fun j _ x hx => symF_supp_Icc hK j hx)
    (fun j _ => symF_mass hK j)
    (fun j _ => he_int j) (fun j _ => he_sq j) (fun j _ t ht => by simp only [e, ht, ↓reduceIte])
    (fun j _ => he_int j) (fun j _ => he_sq j) (fun j _ t ht => by simp only [e, ht, ↓reduceIte])
    (fun s => Finset.sum_nonneg (fun j _ => mul_nonneg (symP_nonneg hK j)
      (integral_nonneg (fun y => mul_nonneg (symF_nonneg hK j _) (symF_nonneg hK j _)))))
    hcov
    (fun u hu => by
      have hsym : ∀ j x, symF K j (1 - x) = symF K j x := fun j x => symBoxcar_sym _ x
      simp_rw [hsym]; exact hcov u hu)
  have hb_match : 1 + ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, (2 * e j z + (e j z) ^ 2 + 2 * e j z + (e j z) ^ 2) =
      symB K := by
    unfold symB; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have heq : EqOn (fun z => 2 * e j z + (e j z) ^ 2 + 2 * e j z + (e j z) ^ 2)
        (fun z => 2 * ((hatOmega K j z) ^ 2 - 1)) (Set.Icc (0 : ℝ) L) := by
      intro z hz; simp only [e, hz, ↓reduceIte]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq, MeasureTheory.integral_const_mul]; ring
  rw [hb_match, symF_mixed_energy hK] at hprop
  have ha_pos : (0 : ℝ) < 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  by_contra hle; push Not at hle
  have : (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * symB K ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) hle
  linarith

/-- Explicit atomwise-symmetric strong `K`-atom WT-triple witness for every `K ≥ 1`. -/
lemma sym_wt_witness_of_K {K : ℕ} (hK : 1 ≤ K) :
    let L : ℝ := (symL K : ℝ)
    let υ : ℝ := 2 * L - 1
    let β : ℝ := 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)
    0 < υ ∧ 0 < symB K ∧ 0 < β ∧
    IsStrongWTWitness υ (symB K) β K (2 * υ) (symP K) (symW K) (symT K) ∧
    IsAtomwiseSymmetricWTWitness υ (symB K) β K (2 * υ) (symP K) (symW K) (symT K) := by
  intro L υ β
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL5 : 5 ≤ L := by dsimp [L, symL]; push_cast; linarith
  have hυ_pos : 0 < υ := by dsimp [υ]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hB_pos : 0 < symB K := symB_pos hK
  have hhat_int : ∀ j : Fin K, IntegrableOn (hatOmega K j) (Set.Icc (0 : ℝ) L) volume ∧
      IntegrableOn (fun z => (hatOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume :=
    fun j => hatOmega_integrableOn_Icc K j
  have hT_eval : ∀ j y, symT K j y =
      if -L ≤ y ∧ y ≤ 0 then hatOmega K j (y + L)
      else if 0 < y ∧ y < υ then 1
      else if υ ≤ y ∧ y ≤ υ + L then hatOmega K j (υ + L - y)
      else 0 := fun _ _ => rfl
  have hT_split : ∀ j : Fin K, symT K j =
      Set.indicator (Set.Icc (-L) 0) (fun y => hatOmega K j (y + L)) +
      Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ)) +
      Set.indicator (Set.Icc υ (υ + L)) (fun y => hatOmega K j (υ + L - y)) := by
    intro j; ext y; simp only [Pi.add_apply]; rw [hT_eval]
    by_cases h1 : -L ≤ y ∧ y ≤ 0
    · have h2 : ¬ (0 < y ∧ y < υ) := fun h => by linarith [h1.2, h.1]
      have h3 : ¬ (υ ≤ y ∧ y ≤ υ + L) := fun h => by linarith [h1.2, h.1]
      simp only [h1, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc (-L) 0 from h1),
        Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
        Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), add_zero]
    · by_cases h2 : 0 < y ∧ y < υ
      · have h3 : ¬ (υ ≤ y ∧ y ≤ υ + L) := fun h => by linarith [h2.2, h.1]
        simp only [h1, h2, and_self, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
          Set.indicator_of_mem (show y ∈ Set.Ioo 0 υ from h2),
          Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), zero_add, add_zero]
      · by_cases h3 : υ ≤ y ∧ y ≤ υ + L
        · simp only [h1, h2, h3, and_self, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
            Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
            Set.indicator_of_mem (show y ∈ Set.Icc υ (υ + L) from h3), zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
            Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
            Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), add_zero]
  have hT_sq_split : ∀ j : Fin K, (fun y => (symT K j y) ^ 2) =
      Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) +
      Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ)) +
      Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) := by
    intro j; ext y; simp only [Pi.add_apply]; rw [hT_eval]
    by_cases h1 : -L ≤ y ∧ y ≤ 0
    · have h2 : ¬ (0 < y ∧ y < υ) := fun h => by linarith [h1.2, h.1]
      have h3 : ¬ (υ ≤ y ∧ y ≤ υ + L) := fun h => by linarith [h1.2, h.1]
      simp only [h1, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc (-L) 0 from h1),
        Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
        Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), add_zero]
    · by_cases h2 : 0 < y ∧ y < υ
      · have h3 : ¬ (υ ≤ y ∧ y ≤ υ + L) := fun h => by linarith [h2.2, h.1]
        simp only [h1, h2, and_self, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
          Set.indicator_of_mem (show y ∈ Set.Ioo 0 υ from h2),
          Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), zero_add, add_zero, one_pow]
      · by_cases h3 : υ ≤ y ∧ y ≤ υ + L
        · simp only [h1, h2, h3, and_self, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
            Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
            Set.indicator_of_mem (show y ∈ Set.Icc υ (υ + L) from h3), zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc (-L) 0 from h1),
            Set.indicator_of_notMem (show y ∉ Set.Ioo 0 υ from h2),
            Set.indicator_of_notMem (show y ∉ Set.Icc υ (υ + L) from h3), add_zero, zero_pow two_ne_zero]
  have hT_pieces_int : ∀ j : Fin K,
      Integrable (Set.indicator (Set.Icc (-L) 0) (fun y => hatOmega K j (y + L))) volume ∧
      Integrable (Set.indicator (Set.Icc υ (υ + L)) (fun y => hatOmega K j (υ + L - y))) volume ∧
      Integrable (Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2)) volume ∧
      Integrable (Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2)) volume := by
    intro j
    have ⟨h1, h2⟩ := hhat_int j
    have htr1 : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc (0 : ℝ) L) volume →
        Integrable (Set.indicator (Set.Icc (-L) 0) (fun y => f (y + L))) volume := by
      intro f hf
      have heq : Set.indicator (Set.Icc (-L) 0) (fun y => f (y + L)) =
          fun y => Set.indicator (Set.Icc (0 : ℝ) L) f (y + L) := by
        ext y
        have hiff : (y + L ∈ Set.Icc (0 : ℝ) L) ↔ (y ∈ Set.Icc (-L) 0) := by
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        by_cases hy : y ∈ Set.Icc (-L) 0
        · simp [hy, hiff.mpr hy]
        · simp [hy, show y + L ∉ Set.Icc (0 : ℝ) L from fun h => hy (hiff.mp h)]
      rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr hf).comp_add_right L
    have htr2 : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc (0 : ℝ) L) volume →
        Integrable (Set.indicator (Set.Icc υ (υ + L)) (fun y => f (υ + L - y))) volume := by
      intro f hf
      have heq : Set.indicator (Set.Icc υ (υ + L)) (fun y => f (υ + L - y)) =
          fun y => Set.indicator (Set.Icc (0 : ℝ) L) f (υ + L - y) := by
        ext y
        have hiff : (υ + L - y ∈ Set.Icc (0 : ℝ) L) ↔ (y ∈ Set.Icc υ (υ + L)) := by
          constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
        by_cases hy : y ∈ Set.Icc υ (υ + L)
        · simp [hy, hiff.mpr hy]
        · simp [hy, show υ + L - y ∉ Set.Icc (0 : ℝ) L from fun h => hy (hiff.mp h)]
      rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr hf).comp_sub_left (υ + L)
    exact ⟨htr1 _ h1, htr2 _ h1, htr1 _ h2, htr2 _ h2⟩
  -- Symmetry of `symW` and `symT`
  have hW_sym : ∀ j y, symW K j (υ - y) = symW K j y := fun j y => by
    unfold symW
    have harg : υ - y - (L - 1) = 1 - (y - (L - 1)) := by dsimp [υ]; ring
    rw [harg]; exact symBoxcar_sym _ _
  have hT_sym : ∀ j y, symT K j (2 * υ - υ - y) = symT K j y := fun j y => by
    have hsub : 2 * υ - υ - y = υ - y := by ring
    rw [hsub, hT_eval, hT_eval]
    by_cases h1 : -L ≤ y ∧ y ≤ 0
    · have ha : ¬ (-L ≤ υ - y ∧ υ - y ≤ 0) := fun h => by linarith [h1.2, h.2, hυ_pos]
      have hb : ¬ (0 < υ - y ∧ υ - y < υ) := fun h => by linarith [h1.2, h.2]
      have hc : υ ≤ υ - y ∧ υ - y ≤ υ + L := ⟨by linarith [h1.2], by linarith [h1.1]⟩
      simp only [h1, ha, hb, hc, and_self, ↓reduceIte]
      congr 1; ring
    · by_cases h2 : 0 < y ∧ y < υ
      · have ha : ¬ (-L ≤ υ - y ∧ υ - y ≤ 0) := fun h => by linarith [h2.2, h.2]
        have hb : 0 < υ - y ∧ υ - y < υ := ⟨by linarith [h2.2], by linarith [h2.1]⟩
        simp only [h1, h2, ha, hb, and_self, ↓reduceIte]
      · by_cases h3 : υ ≤ y ∧ y ≤ υ + L
        · have ha : -L ≤ υ - y ∧ υ - y ≤ 0 := ⟨by linarith [h3.2], by linarith [h3.1]⟩
          simp only [h1, h2, h3, ha, and_self, ↓reduceIte]
          congr 1; ring
        · have ha : ¬ (-L ≤ υ - y ∧ υ - y ≤ 0) := fun h => h3 ⟨by linarith [h.2], by linarith [h.1]⟩
          have hb : ¬ (0 < υ - y ∧ υ - y < υ) := fun h => h2 ⟨by linarith [h.2], by linarith [h.1]⟩
          have hc : ¬ (υ ≤ υ - y ∧ υ - y ≤ υ + L) := fun h => h1 ⟨by linarith [h.2], by linarith [h.1]⟩
          simp only [h1, h2, h3, ha, hb, hc, ↓reduceIte]
  -- Core WT-triple witness proof
  have hWT : IsWTWitness υ (symB K) β K (2 * υ) (symP K) (symW K) (symT K) := by
    refine ⟨hK, le_refl _, symP_nonneg hK, symP_sum hK,
      fun j => (symF_int K j).1.comp_sub_right (L - 1),
      fun j => by
        rw [hT_split j]
        exact ((hT_pieces_int j).1.add
          ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (hs := measure_Ioo_lt_top.ne)))).add
          (hT_pieces_int j).2.1,
      fun j _ => (symF_int K j).2.comp_sub_right (L - 1),
      fun j _ => by
        rw [hT_sq_split j]
        exact ((hT_pieces_int j).2.2.1.add
          ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (hs := measure_Ioo_lt_top.ne)))).add
          (hT_pieces_int j).2.2.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Support of `symW` in `[0, υ]`
      intro j y hy; unfold symW
      exact symF_supp_Icc hK j (fun h => hy ⟨by linarith [h.1], by dsimp [υ]; linarith [h.2]⟩)
    · -- Support of `symT` in `[-υ, 2 υ]`
      intro j y hy; rw [hT_eval]
      have h1 : ¬ (-L ≤ y ∧ y ≤ 0) := fun h => hy ⟨by dsimp [υ]; linarith [h.1], by linarith [h.2]⟩
      have h2 : ¬ (0 < y ∧ y < υ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have h3 : ¬ (υ ≤ y ∧ y ≤ υ + L) := fun h => hy ⟨by linarith [h.1], by dsimp [υ]; linarith [h.2]⟩
      simp only [h1, h2, h3, ↓reduceIte]
    · -- `symT = 1` on `(0, 2 υ - υ) = (0, υ)`
      intro j x hx; rw [hT_eval]
      have hx2 : 0 < x ∧ x < υ := ⟨hx.1, by linarith [hx.2]⟩
      have h1 : ¬ (-L ≤ x ∧ x ≤ 0) := fun h => by linarith [hx2.1, h.2]
      simp only [h1, hx2, and_self, ↓reduceIte]
    · -- `∫ symW = 1`
      intro j; unfold symW
      rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (symF K j) (L - 1)]
      exact symF_mass hK j
    · -- Energy bound (iii): `∑ p_j ∫ (symT j)^2 = 2 υ + symB K`
      have hT_energy : ∀ j : Fin K, ∫ y, (symT K j y) ^ 2 =
          2 * υ + 1 + 2 * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) := by
        intro j
        have hmid_int : Integrable (Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        have h12_int : Integrable
            (Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) +
              Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ))) volume :=
          (hT_pieces_int j).2.2.1.add hmid_int
        have hstep_add : ∫ y, (symT K j y) ^ 2 =
            (∫ y, Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) y) +
            (∫ y, Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ)) y) +
            (∫ y, Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) y) := by
          rw [hT_sq_split j]
          calc ∫ y, ((Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) +
                  Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ))) +
                  Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2)) y
              = (∫ y, (Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) +
                  Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ))) y) +
                (∫ y, Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) y) :=
                integral_add h12_int (hT_pieces_int j).2.2.2
            _ = (∫ y, Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) y) +
                (∫ y, Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ)) y) +
                (∫ y, Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) y) := by
                simp only [Pi.add_apply]
                rw [integral_add (hT_pieces_int j).2.2.1 hmid_int]
        rw [hstep_add]
        have hI1 : ∫ y, Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) y =
            ∫ z in Set.Icc (0 : ℝ) L, (hatOmega K j z) ^ 2 := by
          have heq : Set.indicator (Set.Icc (-L) 0) (fun y => (hatOmega K j (y + L)) ^ 2) =
              fun y => Set.indicator (Set.Icc (0 : ℝ) L) (fun z => (hatOmega K j z) ^ 2) (y + L) := by
            ext y
            have hiff : (y + L ∈ Set.Icc (0 : ℝ) L) ↔ (y ∈ Set.Icc (-L) 0) := by
              constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
            by_cases hy : y ∈ Set.Icc (-L) 0
            · simp [hy, hiff.mpr hy]
            · simp [hy, show y + L ∉ Set.Icc (0 : ℝ) L from fun h => hy (hiff.mp h)]
          rw [heq, MeasureTheory.integral_add_right_eq_self (μ := volume)
            (Set.indicator (Set.Icc (0 : ℝ) L) (fun z => (hatOmega K j z) ^ 2)) L,
            integral_indicator measurableSet_Icc]
        have hI2 : ∫ y, Set.indicator (Set.Ioo 0 υ) (fun _ => (1 : ℝ)) y = υ := by
          rw [integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioo_of_le (le_of_lt hυ_pos)]; ring
        have hI3 : ∫ y, Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) y =
            ∫ z in Set.Icc (0 : ℝ) L, (hatOmega K j z) ^ 2 := by
          have heq : Set.indicator (Set.Icc υ (υ + L)) (fun y => (hatOmega K j (υ + L - y)) ^ 2) =
              fun y => Set.indicator (Set.Icc (0 : ℝ) L) (fun z => (hatOmega K j z) ^ 2) (υ + L - y) := by
            ext y
            have hiff : (υ + L - y ∈ Set.Icc (0 : ℝ) L) ↔ (y ∈ Set.Icc υ (υ + L)) := by
              constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
            by_cases hy : y ∈ Set.Icc υ (υ + L)
            · simp [hy, hiff.mpr hy]
            · simp [hy, show υ + L - y ∉ Set.Icc (0 : ℝ) L from fun h => hy (hiff.mp h)]
          rw [heq, MeasureTheory.integral_sub_left_eq_self (Set.indicator (Set.Icc (0 : ℝ) L) (fun z => (hatOmega K j z) ^ 2)) volume (υ + L),
            integral_indicator measurableSet_Icc]
        have hsub1 : ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) =
            (∫ z in Set.Icc (0 : ℝ) L, (hatOmega K j z) ^ 2) - L := by
          rw [MeasureTheory.integral_sub (hhat_int j).2 (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]; ring
        rw [hI1, hI2, hI3, hsub1]; dsimp [υ]; ring
      simp_rw [hT_energy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, symP_sum hK, one_mul]
      have hpull : ∑ j : Fin K, symP K j * (2 * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1)) =
          2 * ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hpull]; unfold symB; linarith
    · -- Energy bound (iv): `∑ p_j ∫ (symW j)^2 = β`
      have heq : ∀ j : Fin K, ∫ y, (symW K j y) ^ 2 = ∫ x, (symF K j x) ^ 2 := fun j =>
        MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun x => (symF K j x) ^ 2) (L - 1)
      simp_rw [heq, symF_mixed_energy hK]; exact le_refl _
    · -- Autocorrelation nonnegativity (v)
      intro x
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (symP_nonneg hK j)
        (integral_nonneg (fun y => mul_nonneg (symBoxcar_nonneg (by positivity) _) (symBoxcar_nonneg (by positivity) _))))
    · -- Covering on `(0, 2 υ)` (vi)
      have hhalf_cov : ∀ x ∈ Set.Ioc (0 : ℝ) υ, 1 ≤ ∑ j : Fin K, symP K j * ∫ y, symW K j y * symT K j (x - y) := by
        intro x hx
        have hterm : ∀ j : Fin K, ∫ y, symW K j y * symT K j (x - y) =
            ∫ v in Set.Icc (0 : ℝ) 1, symF K j v * hatOmega K j (x + v) := by
          intro j
          unfold symW
          have hsub := MeasureTheory.integral_sub_left_eq_self
            (fun v => symF K j (L - v - (L - 1)) * symT K j (x - (L - v))) volume L
          simp only [sub_sub_cancel] at hsub
          rw [hsub]
          have hrew1 : (fun v => symF K j (L - v - (L - 1)) * symT K j (x - (L - v))) =
              fun v => symF K j v * symT K j (x - L + v) := by
            ext v
            have h1 : L - v - (L - 1) = 1 - v := by ring
            have h2 : x - (L - v) = x - L + v := by ring
            rw [h1, h2]; dsimp only [symF]; rw [symBoxcar_sym]
          rw [hrew1, ← integral_indicator measurableSet_Icc]
          congr 1; ext v
          by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
          · simp only [Set.indicator_of_mem hv]
            congr 1
            rw [hT_eval]
            by_cases hle0 : x - L + v ≤ 0
            · have h1 : -L ≤ x - L + v ∧ x - L + v ≤ 0 := ⟨by linarith [hx.1, hv.1], hle0⟩
              simp only [h1, and_self, ↓reduceIte]
              congr 1; ring
            · push Not at hle0
              have h1 : ¬ (-L ≤ x - L + v ∧ x - L + v ≤ 0) := fun h => by linarith [h.2]
              have h2 : ¬ (0 ≤ x + v ∧ x + v ≤ (symL K : ℝ)) := fun h => by dsimp [L] at hle0; linarith [h.2]
              have hltυ : 0 < x - L + v ∧ x - L + v < υ := ⟨hle0, by dsimp [υ]; linarith [hx.2, hv.2, hL5]⟩
              unfold hatOmega
              simp only [h1, h2, hltυ, and_self, ↓reduceIte]
          · rw [Set.indicator_of_notMem hv, symF_supp_Icc hK j hv, zero_mul]
        simp_rw [hterm]
        exact hatOmega_covering hK (le_of_lt hx.1)
      intro x hx
      by_cases hxυ : x ≤ υ
      · exact hhalf_cov x ⟨hx.1, hxυ⟩
      · push Not at hxυ
        -- Use exact atomwise symmetry `(symW * symT)(x) = (symW * symT)(2 υ - x)`!
        have hsym_conv : ∀ j : Fin K,
            ∫ y, symW K j y * symT K j (x - y) = ∫ u, symW K j u * symT K j ((2 * υ - x) - u) := by
          intro j
          have hsub := MeasureTheory.integral_sub_left_eq_self
            (fun u => symW K j (υ - u) * symT K j (x - (υ - u))) volume υ
          simp only [sub_sub_cancel] at hsub
          rw [hsub]
          congr 1; ext u
          rw [hW_sym j u]
          have hT_arg := hT_sym j ((2 * υ - x) - u)
          have harg1 : 2 * υ - υ - (2 * υ - x - u) = x - (υ - u) := by ring
          rw [harg1] at hT_arg
          rw [hT_arg]
        simp_rw [hsym_conv]
        exact hhalf_cov (2 * υ - x) ⟨by linarith [hx.2], by linarith⟩
  refine ⟨hυ_pos, hB_pos, hβ_pos, ⟨hWT, ?_, ?_⟩, ⟨hWT, hW_sym, hT_sym⟩⟩
  · intro j y; exact symF_nonneg hK j _
  · intro j y; rw [hT_eval]; split_ifs <;> [exact hatOmega_nonneg hK j _; norm_num; exact hatOmega_nonneg hK j _; exact le_refl 0]

/-- **Paper 78 Theorem E(2) (Explicit Atomwise-Symmetric `K`-Atom Boxcar Strong WT-Triple Family)**:
For every `ε > 0`, there exists an explicit atomwise-symmetric strong `K`-atom boxcar WT-triple
with `β = 4 K^2 / (3 K^2 + 1)` and `2 * √(α * β) < 4 * √2 / 3 + ε`. -/
theorem theorem_E2_symmetric_wt_witness_proof :
    ∀ ε : ℝ, 0 < ε →
      ∃ (K : ℕ) (υ α β σ : ℝ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        1 ≤ K ∧ 0 < υ ∧ 0 < α ∧ 0 < β ∧
        β = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) ∧
        IsStrongWTWitness υ α β K σ p w t ∧
        IsAtomwiseSymmetricWTWitness υ α β K σ p w t ∧
        2 * Real.sqrt (α * β) < 4 * Real.sqrt 2 / 3 + ε := by
  intro ε hε
  have hlim : Tendsto (fun K : ℕ => 2 * Real.sqrt ((2 / 3 + 700 / (K : ℝ)) * (4 / 3)))
      atTop (nhds (4 * Real.sqrt 2 / 3)) := by
    have hinv : Tendsto (fun K : ℕ => 700 / (K : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (700 : ℝ)
    have h1 : Tendsto (fun K : ℕ => (2 / 3 + 700 / (K : ℝ)) * (4 / 3)) atTop (nhds ((2 / 3 + 0) * (4 / 3))) :=
      (tendsto_const_nhds.add hinv).mul_const (4 / 3)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1 |>.const_mul 2
    have htarget : 2 * Real.sqrt ((2 / 3 + 0) * (4 / 3)) = 4 * Real.sqrt 2 / 3 := by
      rw [add_zero, show (2 / 3 : ℝ) * (4 / 3) = (2 / 3 : ℝ) ^ 2 * 2 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
    rwa [htarget] at h2
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  set K : ℕ := max N 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKN : N ≤ K := le_max_left _ _
  have hw := sym_wt_witness_of_K hK1
  refine ⟨K, 2 * (symL K : ℝ) - 1, symB K, 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1),
    2 * (2 * (symL K : ℝ) - 1), symP K, symW K, symT K,
    hK1, hw.1, hw.2.1, hw.2.2.1, rfl, hw.2.2.2.1, hw.2.2.2.2, ?_⟩
  have hβ_le : 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hB_le := symB_upper_bound hK1
  have hprod_le : symB K * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) ≤ (2 / 3 + 700 / (K : ℝ)) * (4 / 3) :=
    mul_le_mul hB_le hβ_le (le_of_lt hw.2.2.1) (by positivity)
  have hmono : 2 * Real.sqrt (symB K * (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1))) ≤
      2 * Real.sqrt ((2 / 3 + 700 / (K : ℝ)) * (4 / 3)) := by gcongr
  have hdist := hN K hKN
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).2]

/-- **Paper 78 Theorem E(2) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 2)**:
Under both atomwise symmetry and symmetry in expectation,
`x_3 = 4 * √2 / 3`, `x_3_exp = 4 * √2 / 3`, `¬ (x_1 < x_3)`, and `¬ (x_1 < x_3_exp)`. -/
theorem disproof_cot_conj_7_1_part2_proof :
    x_3 = 4 * Real.sqrt 2 / 3 ∧
    x_3_exp = 4 * Real.sqrt 2 / 3 ∧
    ¬ (x_1 < x_3) ∧
    ¬ (x_1 < x_3_exp) := by
  set S₁ : Set ℝ := { c : ℝ | ∃ υ α β, IsWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }
  set S₃ : Set ℝ := { c : ℝ | ∃ υ α β, IsSymmetricWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }
  set S₃e : Set ℝ := { c : ℝ | ∃ υ α β, IsExpectationSymmetricWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }
  have hS₃_sub_e : S₃ ⊆ S₃e := by
    rintro c ⟨υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hWT, hw_sym, ht_sym⟩, rfl⟩
    refine ⟨υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hWT, ?_, ?_⟩, rfl⟩
    · intro x; refine Finset.sum_congr rfl (fun i _ => by rw [hw_sym i x])
    · intro x; refine Finset.sum_congr rfl (fun i _ => by rw [ht_sym i x])
  have hS₃e_sub_1 : S₃e ⊆ S₁ := by
    rintro c ⟨υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hWT, _, _⟩, rfl⟩
    exact ⟨υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hWT⟩, rfl⟩
  have hS₃_ne : S₃.Nonempty := by
    obtain ⟨K, υ, α, β, σ, p, w, t, _, hυ, hα, hβ, _, _, hsym, _⟩ := theorem_E2_symmetric_wt_witness_proof 1 (by norm_num)
    exact ⟨2 * Real.sqrt (α * β), υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hsym⟩, rfl⟩
  have hS₃e_ne : S₃e.Nonempty := hS₃_ne.mono hS₃_sub_e
  have hS₁_bdd : BddBelow S₁ := ⟨4 * Real.sqrt 2 / 3, fun c ⟨_, _, _, hWT, hc⟩ => hc ▸ (theorem_D_wt_triple_lower_bound_proof hWT).2⟩
  have hx1_eq : x_1 = 4 * Real.sqrt 2 / 3 := disproof_cot_conj_7_1_part1_proof.1
  have hx1_le_x3e : x_1 ≤ x_3_exp := csInf_le_csInf hS₁_bdd hS₃e_ne hS₃e_sub_1
  have hx3e_le_x3 : x_3_exp ≤ x_3 := csInf_le_csInf (hS₁_bdd.mono hS₃e_sub_1) hS₃_ne hS₃_sub_e
  have hx3_le : x_3 ≤ 4 * Real.sqrt 2 / 3 := by
    by_contra hgt; push Not at hgt
    obtain ⟨K, υ, α, β, σ, p, w, t, _, hυ, hα, hβ, _, _, hsym, hlt⟩ :=
      theorem_E2_symmetric_wt_witness_proof (x_3 - 4 * Real.sqrt 2 / 3) (by linarith)
    have hmem : 2 * Real.sqrt (α * β) ∈ S₃ := ⟨υ, α, β, ⟨hυ, hα, hβ, K, σ, p, w, t, hsym⟩, rfl⟩
    have hx3_le_c : x_3 ≤ 2 * Real.sqrt (α * β) := csInf_le (hS₁_bdd.mono (hS₃_sub_e.trans hS₃e_sub_1)) hmem
    linarith
  have hx3_eq : x_3 = 4 * Real.sqrt 2 / 3 := le_antisymm hx3_le (by linarith)
  have hx3e_eq : x_3_exp = 4 * Real.sqrt 2 / 3 := le_antisymm (le_trans hx3e_le_x3 hx3_le) (by linarith)
  exact ⟨hx3_eq, hx3e_eq, by rw [hx1_eq, hx3_eq]; exact lt_irrefl _, by rw [hx1_eq, hx3e_eq]; exact lt_irrefl _⟩

/-! ## Section 6: Discrete Symmetric Hou-Zhao Certificates & Akwei Open Question (i) -/

/-- Explicit discrete symmetric Hou-Zhao certificate at resolution `m = 2 K` with
`a = 4 K^2 / (3 K^2 + 1)` and `b ≤ symB K ≤ 2 / 3 + 700 / K`. -/
lemma discrete_hz_cert_of_K {K : ℕ} (hK : 1 ≤ K) :
    ∃ b : ℝ, IsDiscreteSymmetricHZCert (4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) b ∧ b ≤ symB K := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  set m : ℕ := 2 * K
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  set M : ℕ := symL K * m
  set L : ℝ := (symL K : ℝ)
  have hL5 : 5 ≤ L := by dsimp [L, symL]; push_cast; linarith
  -- Symmetric discrete boxcar kernel at resolution `m = 2 K`
  let kern : Fin K → Fin m → ℝ := fun j i =>
    if K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1) then 1 / (2 * ((j.1 + 1 : ℕ) : ℝ)) else 0
  -- Cell-averaged boundary vector `w_q^(j) = m ∫_{q/m}^{(q+1)/m} hatOmega K j z dz` for `q < M`, `1` for `q ≥ M`
  let w_disc : Fin K → ℕ → ℝ := fun j q =>
    if q < M then (m : ℝ) * ∫ z in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), hatOmega K j z else 1
  -- Step 1: Kernel nonnegativity, symmetry, normalization, and exact energy!
  have hkern_nn : ∀ j i, 0 ≤ kern j i := fun j i => by dsimp [kern]; split_ifs <;> positivity
  have hkern_sym : ∀ j (i : Fin m), kern j i.rev = kern j i := fun j i => by
    dsimp [kern, Fin.rev]
    have hiff : (K - (j.1 + 1) ≤ m - (i.1 + 1) ∧ m - (i.1 + 1) < K + (j.1 + 1)) ↔
        (K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1)) := by
      have hi : i.1 < 2 * K := i.2
      have hj : j.1 + 1 ≤ K := j.2
      omega
    simp only [hiff]
  have hcard_j : ∀ j : Fin K,
      ((Finset.univ : Finset (Fin m)).filter (fun i => K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1))).card = 2 * (j.1 + 1) := by
    intro j
    have hbij : ((Finset.univ : Finset (Fin m)).filter (fun i => K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1))).card =
        (Finset.Ico (K - (j.1 + 1)) (K + (j.1 + 1))).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr hi.2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_lt : n < m := by have : j.1 + 1 ≤ K := j.2; dsimp [m]; omega
        exact ⟨⟨n, hn_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; have : j.1 + 1 ≤ K := j.2; omega
  have hkern_sum : ∀ j : Fin K, ∑ i : Fin m, kern j i = 1 := fun j => by
    dsimp [kern]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_j j, nsmul_eq_mul]
    push_cast; field_simp [show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hkern_energy : (m : ℝ) * ∑ j : Fin K, symP K j * ∑ i : Fin m, (kern j i) ^ 2 =
      4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
    rw [← symF_mixed_energy hK, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsum_sq : ∑ i : Fin m, (kern j i) ^ 2 = 1 / (2 * ((j.1 + 1 : ℕ) : ℝ)) := by
      have heq : (fun i : Fin m => (kern j i) ^ 2) = fun i =>
          if K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1) then (1 / (2 * ((j.1 + 1 : ℕ) : ℝ))) ^ 2 else 0 := by
        ext i; dsimp [kern]; split_ifs <;> simp
      rw [heq, ← Finset.sum_filter, Finset.sum_const, hcard_j j, nsmul_eq_mul]
      push_cast; field_simp [show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    rw [hsum_sq, symF_energy hK j]
    dsimp [m]; push_cast
    field_simp [hKne, show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  -- Step 2: Integrability of `hatOmega` on every cell `[q/m, (q+1)/m]` and `w_disc` properties
  have hhat_cell_int : ∀ j : Fin K, ∀ q : ℕ,
      IntegrableOn (hatOmega K j) (Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) volume ∧
      IntegrableOn (fun z => (hatOmega K j z) ^ 2) (Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) volume := by
    intro j q
    have hhat1_L : IntegrableOn (hatOmega K j) (Set.Icc (0 : ℝ) L) volume := (hatOmega_integrableOn_Icc K j).1
    have hhat2_L : IntegrableOn (fun z => (hatOmega K j z) ^ 2) (Set.Icc (0 : ℝ) L) volume := (hatOmega_integrableOn_Icc K j).2
    by_cases hqM : q < M
    · have hsub : Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)) ⊆ Set.Icc (0 : ℝ) L := by
        intro z hz
        refine ⟨le_trans (by positivity) hz.1, le_trans hz.2 ?_⟩
        rw [div_le_iff₀ hm_pos]
        have hq1 : q + 1 ≤ symL K * m := by dsimp [M] at hqM; omega
        dsimp only [L]; exact_mod_cast hq1
      exact ⟨hhat1_L.mono_set hsub, hhat2_L.mono_set hsub⟩
    · push Not at hqM
      have hgeL : L ≤ (q : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; dsimp only [L]; exact_mod_cast (show symL K * m ≤ q from hqM)
      have hae1 : ∀ᵐ z ∂(volume.restrict (Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)))),
          hatOmega K j z = 1 := by
        have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ L := by rw [MeasureTheory.ae_iff]; simp
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne] with z hz hmem
        have hzgt : L < z := lt_of_le_of_ne (le_trans hgeL hmem.1) (Ne.symm hz)
        have hnot : ¬ (0 ≤ z ∧ z ≤ (symL K : ℝ)) := fun h => by dsimp [L] at hzgt; linarith [h.2]
        simp only [hatOmega, hnot, ↓reduceIte]
      exact ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).congr
               (by filter_upwards [hae1] with z hz; exact hz.symm),
             (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).congr
               (by filter_upwards [hae1] with z hz; simp [hz])⟩
  have hw_disc_eq_all : ∀ j : Fin K, ∀ q : ℕ,
      w_disc j q = (m : ℝ) * ∫ z in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), hatOmega K j z := by
    intro j q
    dsimp [w_disc]
    split_ifs with hqM
    · rfl
    · push Not at hqM
      have hgeL : L ≤ (q : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; dsimp only [L]; exact_mod_cast (show symL K * m ≤ q from hqM)
      have hcongr : ∫ z in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), hatOmega K j z =
          ∫ _ in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), (1 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
        have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ L := by rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hne] with z hz hmem
        have hzgt : L < z := lt_of_le_of_ne (le_trans hgeL hmem.1) (Ne.symm hz)
        have hnot : ¬ (0 ≤ z ∧ z ≤ (symL K : ℝ)) := fun h => by dsimp [L] at hzgt; linarith [h.2]
        simp only [hatOmega, hnot, ↓reduceIte]
      rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos))]
      field_simp [hm_ne]; ring
  -- Step 3: Zero-discretization-error covering for every `q : ℕ`!
  have hcov_disc : ∀ q : ℕ, 1 ≤ ∑ j : Fin K, symP K j * ∑ i : Fin m, kern j i * w_disc j (q + i.1) := by
    intro q
    have hmatch : ∀ j : Fin K, ∑ i : Fin m, kern j i * w_disc j (q + i.1) =
        ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x) := by
      intro j
      -- Split `∫_{Icc 0 1}` into the `m = 2 K` bins `[i/m, (i+1)/m)`!
      have hbin_sum : ∫ x in Set.Icc (0 : ℝ) 1, symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x) =
          ∑ i : Fin m, ∫ x in Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)),
            symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x) := by
        -- Prove by induction on `n ≤ m`: `∫_{Icc 0 (n/m)} = ∑_{i < n} ∫_{Icc (i/m) ((i+1)/m)}`
        have hpart : ∀ (f : ℝ → ℝ) (n : ℕ), n ≤ m →
            (∀ i : Fin m, IntegrableOn f (Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) volume) →
            ∫ x in Set.Icc (0 : ℝ) ((n : ℝ) / (m : ℝ)), f x =
              ∑ i ∈ Finset.range n, ∫ x in Set.Icc ((i : ℝ) / (m : ℝ)) (((i : ℝ) + 1) / (m : ℝ)), f x := by
          intro f n hn hf
          induction n with
          | zero => simp
          | succ r ih =>
            rw [Finset.sum_range_succ, ← ih (by omega)]
            have hr_le : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hm_pos)
            have h0_le : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := by positivity
            have hI1 : IntegrableOn f (Set.Icc (0 : ℝ) ((r : ℝ) / (m : ℝ))) volume := by
              have hsub : ∀ k : ℕ, k ≤ m → IntegrableOn f (Set.Icc (0 : ℝ) ((k : ℝ) / (m : ℝ))) volume := by
                intro k
                induction k with
                | zero =>
                  intro _
                  rw [Nat.cast_zero, zero_div]
                  exact (integrableOn_empty (f := f) (μ := volume)).congr_set_ae
                    (by rw [Set.Icc_self]; exact MeasureTheory.ae_eq_empty.mpr Real.volume_singleton)
                | succ r' ihr =>
                  intro hr'm
                  have hle1 : (0 : ℝ) ≤ (r' : ℝ) / (m : ℝ) := by positivity
                  have hle2 : (r' : ℝ) / (m : ℝ) ≤ (((r' + 1 : ℕ) : ℝ) / (m : ℝ)) :=
                    div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hm_pos)
                  have hun : Set.Icc (0 : ℝ) (((r' + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆
                      Set.Icc (0 : ℝ) ((r' : ℝ) / (m : ℝ)) ∪
                      Set.Icc ((r' : ℝ) / (m : ℝ)) (((r' : ℝ) + 1) / (m : ℝ)) := by
                    intro x hx
                    rcases le_total x ((r' : ℝ) / (m : ℝ)) with h | h
                    · exact Or.inl ⟨hx.1, h⟩
                    · exact Or.inr ⟨h, by simpa [Nat.cast_succ] using hx.2⟩
                  exact ((ihr (by omega)).union (hf ⟨r', by omega⟩)).mono_set hun
              exact hsub r (by omega)
            have hI2 : IntegrableOn f (Set.Icc ((r : ℝ) / (m : ℝ)) (((r + 1 : ℕ) : ℝ) / (m : ℝ))) volume := by
              simpa [Nat.cast_succ] using hf ⟨r, by omega⟩
            have hstep : ∫ x in Set.Icc ((r : ℝ) / (m : ℝ)) (((r : ℝ) + 1) / (m : ℝ)), f x =
                ∫ x in Set.Icc ((r : ℝ) / (m : ℝ)) (((r + 1 : ℕ) : ℝ) / (m : ℝ)), f x := by
              simp [Nat.cast_succ]
            rw [hstep, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (le_trans h0_le hr_le),
              ← intervalIntegral.integral_of_le h0_le,
              ← intervalIntegral.integral_of_le hr_le,
              intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Icc_of_le h0_le).mpr hI1)
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hr_le).mpr hI2)]
        have hf_cell : ∀ i : Fin m, IntegrableOn (fun x => symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x))
            (Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) volume := by
          intro i
          have h1 := (hhat_cell_int j (q + i.1)).1
          have htr : IntegrableOn (fun x => hatOmega K j ((q : ℝ) / (m : ℝ) + x))
              (Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) volume := by
            rw [← integrable_indicator_iff measurableSet_Icc]
            have heq : Set.indicator (Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)))
                (fun x => hatOmega K j ((q : ℝ) / (m : ℝ) + x)) =
                fun x => Set.indicator (Set.Icc (((q + i.1 : ℕ) : ℝ) / (m : ℝ)) ((((q + i.1 : ℕ) : ℝ) + 1) / (m : ℝ)))
                  (hatOmega K j) ((q : ℝ) / (m : ℝ) + x) := by
              ext x
              have hiff : ((q : ℝ) / (m : ℝ) + x ∈ Set.Icc (((q + i.1 : ℕ) : ℝ) / (m : ℝ)) ((((q + i.1 : ℕ) : ℝ) + 1) / (m : ℝ))) ↔
                  (x ∈ Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) := by
                push_cast; simp only [Set.mem_Icc, add_div]
                constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
              by_cases hx : x ∈ Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx)]
              · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mp h))]
            rw [heq]; exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).comp_add_left ((q : ℝ) / (m : ℝ))
          refine (htr.abs.const_mul (1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))).mono'
            ((symF_meas K j).aestronglyMeasurable.mul htr.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symF_nonneg hK j x)]
          have hle : symF K j x ≤ 1 / (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
            dsimp [symF, symBoxcar]; split_ifs
            · exact le_refl _
            · positivity
          nlinarith [abs_nonneg (hatOmega K j ((q : ℝ) / (m : ℝ) + x))]
        have hfull := hpart (fun x => symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x)) m (le_refl m) hf_cell
        rw [div_self hm_ne] at hfull
        rw [hfull, Fin.sum_univ_eq_sum_range (fun i => ∫ x in Set.Icc ((i : ℝ) / (m : ℝ)) (((i : ℝ) + 1) / (m : ℝ)),
          symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x))]
      rw [hbin_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hw_disc_eq_all j (q + i.1)]
      -- On `(i/m, (i+1)/m)`, `symF K j x = m * kern j i`!
      have hcongr_bin : ∀ᵐ x ∂(volume.restrict (Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)))),
          symF K j x * hatOmega K j ((q : ℝ) / (m : ℝ) + x) =
          (kern j i * (m : ℝ)) * hatOmega K j ((q : ℝ) / (m : ℝ) + x) := by
        have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (i.1 : ℝ) / (m : ℝ) := by rw [MeasureTheory.ae_iff]; simp
        have hne2 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((i.1 : ℝ) + 1) / (m : ℝ) := by rw [MeasureTheory.ae_iff]; simp
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne1, hne2] with x hx1 hx2 hmem
        have hlt1 : (i.1 : ℝ) / (m : ℝ) < x := lt_of_le_of_ne hmem.1 (Ne.symm hx1)
        have hlt2 : x < ((i.1 : ℝ) + 1) / (m : ℝ) := lt_of_le_of_ne hmem.2 hx2
        congr 1
        dsimp [symF, symBoxcar, kern]
        have hlo_eq : (1 - ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) / 2 = ((K - (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) := by
          have hjK : j.1 + 1 ≤ K := j.2
          rw [Nat.cast_sub hjK]; dsimp [m]; push_cast; field_simp [hKne]
        have hhi_eq : (1 + ((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) / 2 = ((K + (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) := by
          dsimp [m]; push_cast; field_simp [hKne]
        rw [hlo_eq, hhi_eq]
        by_cases hcond : K - (j.1 + 1) ≤ i.1 ∧ i.1 < K + (j.1 + 1)
        · have hin : ((K - (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) < x ∧ x < ((K + (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) := by
            constructor
            · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hcond.1) (le_of_lt hm_pos)) hlt1
            · exact lt_of_lt_of_le hlt2 (div_le_div_of_nonneg_right (by exact_mod_cast (show i.1 + 1 ≤ K + (j.1 + 1) by omega)) (le_of_lt hm_pos))
          simp only [hcond, and_self, ↓reduceIte, hin]
          dsimp [m]; push_cast; field_simp [hKne, show ((j.1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        · have hout : ¬ (((K - (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) < x ∧ x < ((K + (j.1 + 1) : ℕ) : ℝ) / (m : ℝ)) := by
            intro hin
            apply hcond
            have h1 : (K - (j.1 + 1) : ℕ) < i.1 + 1 := by
              have : ((K - (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) < ((i.1 : ℝ) + 1) / (m : ℝ) := lt_trans hin.1 hlt2
              rw [div_lt_div_iff_of_pos_right hm_pos] at this
              exact_mod_cast this
            have h2 : i.1 < K + (j.1 + 1) := by
              have : (i.1 : ℝ) / (m : ℝ) < ((K + (j.1 + 1) : ℕ) : ℝ) / (m : ℝ) := lt_trans hlt1 hin.2
              rw [div_lt_div_iff_of_pos_right hm_pos] at this
              exact_mod_cast this
            omega
          simp only [hcond, hout, ↓reduceIte, zero_mul]
      rw [MeasureTheory.integral_congr_ae hcongr_bin, MeasureTheory.integral_const_mul, mul_assoc]
      congr 2
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun z => Set.indicator (Set.Icc (((q + i.1 : ℕ) : ℝ) / (m : ℝ)) ((((q + i.1 : ℕ) : ℝ) + 1) / (m : ℝ)))
          (hatOmega K j) z) ((q : ℝ) / (m : ℝ))
      rw [← htr]; congr 1; ext x
      have hiff : ((q : ℝ) / (m : ℝ) + x ∈ Set.Icc (((q + i.1 : ℕ) : ℝ) / (m : ℝ)) ((((q + i.1 : ℕ) : ℝ) + 1) / (m : ℝ))) ↔
          (x ∈ Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) := by
        push_cast; simp only [Set.mem_Icc, add_div]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      by_cases hx : x ∈ Set.Icc ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mp h))]
    simp_rw [hmatch]
    exact hatOmega_covering hK (by positivity)
  -- Step 4: Jensen inequality on each cell gives `b_disc ≤ symB K`!
  set b_disc : ℝ := 1 + (2 / (m : ℝ)) * ∑ j : Fin K, symP K j * ∑ q ∈ Finset.range M, ((w_disc j q) ^ 2 - 1)
  have hb_le : b_disc ≤ symB K := by
    dsimp only [b_disc]; unfold symB
    have hcell_jensen : ∀ j : Fin K, ∀ q : ℕ, q < M →
        (1 / (m : ℝ)) * ((w_disc j q) ^ 2 - 1) ≤
        ∫ z in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), ((hatOmega K j z) ^ 2 - 1) := by
      intro j q hqM
      set lo : ℝ := (q : ℝ) / (m : ℝ)
      set hi : ℝ := ((q : ℝ) + 1) / (m : ℝ)
      have hle : lo ≤ hi := div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
      have hvol : ∫ _ in Set.Icc lo hi, (1 : ℝ) = 1 / (m : ℝ) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hle]
        dsimp [lo, hi]; ring
      have ⟨h1, h2⟩ := hhat_cell_int j q
      have hvar_nn : 0 ≤ ∫ z in Set.Icc lo hi, (hatOmega K j z - w_disc j q) ^ 2 :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
      have hvar_exp : ∫ z in Set.Icc lo hi, (hatOmega K j z - w_disc j q) ^ 2 =
          (∫ z in Set.Icc lo hi, (hatOmega K j z) ^ 2) - (1 / (m : ℝ)) * (w_disc j q) ^ 2 := by
        have heq : (fun z => (hatOmega K j z - w_disc j q) ^ 2) =
            fun z => (hatOmega K j z) ^ 2 - (2 * w_disc j q) * hatOmega K j z + (w_disc j q) ^ 2 := by
          ext z; ring
        have hsub_int : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - (2 * w_disc j q) * hatOmega K j z)
            (Set.Icc lo hi) volume := h2.sub (h1.const_mul _)
        rw [heq,
          MeasureTheory.integral_add hsub_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          MeasureTheory.integral_sub h2 (h1.const_mul _),
          MeasureTheory.integral_const_mul,
          MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hle]
        have havg : ∫ z in Set.Icc lo hi, hatOmega K j z = (1 / (m : ℝ)) * w_disc j q := by
          dsimp only [lo, hi]; rw [hw_disc_eq_all j q]; field_simp [hm_ne]
        rw [havg]
        have hlen : hi - lo = 1 / (m : ℝ) := by dsimp [lo, hi]; ring
        rw [hlen]; ring
      rw [MeasureTheory.integral_sub h2 (integrableOn_const (hs := measure_Icc_lt_top.ne)), hvol]
      linarith
    have hsum_j : ∀ j : Fin K,
        (1 / (m : ℝ)) * ∑ q ∈ Finset.range M, ((w_disc j q) ^ 2 - 1) ≤
        ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) := by
      intro j
      -- Split `∫_{Icc 0 L}` into the `M = symL K * m` cells!
      have hpart : ∀ n : ℕ, n ≤ M →
          ∫ z in Set.Icc (0 : ℝ) ((n : ℝ) / (m : ℝ)), ((hatOmega K j z) ^ 2 - 1) =
          ∑ q ∈ Finset.range n, ∫ z in Set.Icc ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)), ((hatOmega K j z) ^ 2 - 1) := by
        intro n hn
        induction n with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ← ih (by omega)]
          have hr_le : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hm_pos)
          have h0_le : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := by positivity
          have hI1 : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - 1) (Set.Icc (0 : ℝ) ((r : ℝ) / (m : ℝ))) volume := by
            have hfull : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - 1) (Set.Icc (0 : ℝ) L) volume :=
              (hatOmega_integrableOn_Icc K j).2.sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
            refine hfull.mono_set (fun z hz => ⟨hz.1, le_trans hz.2 ?_⟩)
            rw [div_le_iff₀ hm_pos]; dsimp only [L]; exact_mod_cast (show r ≤ symL K * m by dsimp [M] at hn; omega)
          have hI2 : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - 1)
              (Set.Icc ((r : ℝ) / (m : ℝ)) (((r + 1 : ℕ) : ℝ) / (m : ℝ))) volume := by
            have hsub2 : IntegrableOn (fun z => (hatOmega K j z) ^ 2 - 1)
                (Set.Icc ((r : ℝ) / (m : ℝ)) (((r : ℝ) + 1) / (m : ℝ))) volume :=
              (hhat_cell_int j r).2.sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
            simpa [Nat.cast_succ] using hsub2
          have hstep : ∫ z in Set.Icc ((r : ℝ) / (m : ℝ)) (((r : ℝ) + 1) / (m : ℝ)), ((hatOmega K j z) ^ 2 - 1) =
              ∫ z in Set.Icc ((r : ℝ) / (m : ℝ)) (((r + 1 : ℕ) : ℝ) / (m : ℝ)), ((hatOmega K j z) ^ 2 - 1) := by
            simp [Nat.cast_succ]
          rw [hstep, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (le_trans h0_le hr_le),
            ← intervalIntegral.integral_of_le h0_le,
            ← intervalIntegral.integral_of_le hr_le,
            intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Icc_of_le h0_le).mpr hI1)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hr_le).mpr hI2)]
      have hML : (M : ℝ) / (m : ℝ) = L := by dsimp [M, L]; push_cast; field_simp [hm_ne]
      have hpM := hpart M (le_refl M)
      rw [hML] at hpM
      rw [hpM, Finset.mul_sum]
      exact Finset.sum_le_sum (fun q hq => hcell_jensen j q (Finset.mem_range.mp hq))
    have hmul : (2 / (m : ℝ)) * ∑ j : Fin K, symP K j * ∑ q ∈ Finset.range M, ((w_disc j q) ^ 2 - 1) =
        2 * ∑ j : Fin K, symP K j * ((1 / (m : ℝ)) * ∑ q ∈ Finset.range M, ((w_disc j q) ^ 2 - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hmul]
    have hle_sum : ∑ j : Fin K, symP K j * ((1 / (m : ℝ)) * ∑ q ∈ Finset.range M, ((w_disc j q) ^ 2 - 1)) ≤
        ∑ j : Fin K, symP K j * ∫ z in Set.Icc (0 : ℝ) L, ((hatOmega K j z) ^ 2 - 1) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hsum_j j) (symP_nonneg hK j))
    linarith [hle_sum]
  refine ⟨b_disc, ⟨K, m, M, symP K, kern, w_disc, hK, hm, symP_nonneg hK, symP_sum hK,
    hkern_nn, hkern_sum, hkern_sym, ?_, ?_, hcov_disc, hkern_energy.symm, rfl⟩, hb_le⟩
  · intro j q; dsimp [w_disc]
    split_ifs
    · exact mul_nonneg (le_of_lt hm_pos) (MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun z _ => hatOmega_nonneg hK j z))
    · norm_num
  · intro j q hq; dsimp [w_disc]; simp [not_lt.mpr hq]

/-- **Paper 78 Theorem E(2) (Affirmative Resolution of Akwei Open Question (i))**:
Every discrete symmetric Hou-Zhao certificate satisfies `a * b ≥ 8 / 9` and `√(a * b) ≥ 2 * √2 / 3`,
and the infimum `gammaStarSym` equals `2 * √2 / 3`. -/
theorem resolution_akwei_open_question_i_proof :
    (∀ a b : ℝ, IsDiscreteSymmetricHZCert a b →
      8 / 9 ≤ a * b ∧ 2 * Real.sqrt 2 / 3 ≤ Real.sqrt (a * b)) ∧
    gammaStarSym = 2 * Real.sqrt 2 / 3 := by
  have hlb : ∀ a b : ℝ, IsDiscreteSymmetricHZCert a b →
      8 / 9 ≤ a * b ∧ 2 * Real.sqrt 2 / 3 ≤ Real.sqrt (a * b) :=
    fun _ _ h => discrete_hz_cert_lower_bound h
  refine ⟨hlb, ?_⟩
  set S : Set ℝ := { c : ℝ | ∃ a b, IsDiscreteSymmetricHZCert a b ∧ c = Real.sqrt (a * b) }
  have hS_ne : S.Nonempty := by
    obtain ⟨b, hcert, _⟩ := discrete_hz_cert_of_K (K := 1) (le_refl 1)
    exact ⟨_, _, b, hcert, rfl⟩
  have hS_lb : ∀ c ∈ S, 2 * Real.sqrt 2 / 3 ≤ c := by
    rintro c ⟨a, b, hcert, rfl⟩
    exact (hlb a b hcert).2
  have hS_bdd : BddBelow S := ⟨2 * Real.sqrt 2 / 3, hS_lb⟩
  have hge : 2 * Real.sqrt 2 / 3 ≤ gammaStarSym := le_csInf hS_ne hS_lb
  have hle : gammaStarSym ≤ 2 * Real.sqrt 2 / 3 := by
    by_contra hgt; push Not at hgt
    set ε : ℝ := gammaStarSym - 2 * Real.sqrt 2 / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hlim : Tendsto (fun K : ℕ => Real.sqrt ((4 / 3) * (2 / 3 + 700 / (K : ℝ))))
        atTop (nhds (2 * Real.sqrt 2 / 3)) := by
      have hinv : Tendsto (fun K : ℕ => 700 / (K : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (700 : ℝ)
      have h1 : Tendsto (fun K : ℕ => (4 / 3 : ℝ) * (2 / 3 + 700 / (K : ℝ))) atTop (nhds ((4 / 3 : ℝ) * (2 / 3 + 0))) :=
        (tendsto_const_nhds.add hinv).const_mul (4 / 3)
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      have htarget : Real.sqrt ((4 / 3 : ℝ) * (2 / 3 + 0)) = 2 * Real.sqrt 2 / 3 := by
        rw [add_zero, show (4 / 3 : ℝ) * (2 / 3) = (2 / 3 : ℝ) ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
      rwa [htarget] at h2
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    set K : ℕ := max N 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have hKN : N ≤ K := le_max_left _ _
    obtain ⟨b, hcert, hb_le⟩ := discrete_hz_cert_of_K hK1
    set a : ℝ := 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)
    have hmem : Real.sqrt (a * b) ∈ S := ⟨a, b, hcert, rfl⟩
    have hinf_le : gammaStarSym ≤ Real.sqrt (a * b) := csInf_le hS_bdd hmem
    have ha_pos : 0 < a := by
      dsimp [a]
      have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      positivity
    have hb_pos : 0 < b := by
      have h89 := (hlb a b hcert).1
      by_contra h0; push Not at h0
      have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) h0
      linarith
    have ha_le : a ≤ 4 / 3 := by dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hprod_le : a * b ≤ (4 / 3) * (2 / 3 + 700 / (K : ℝ)) :=
      mul_le_mul ha_le (le_trans hb_le (symB_upper_bound hK1)) (le_of_lt hb_pos) (by norm_num)
    have hmono : Real.sqrt (a * b) ≤ Real.sqrt ((4 / 3) * (2 / 3 + 700 / (K : ℝ))) := Real.sqrt_le_sqrt hprod_le
    have hdist := hN K hKN
    rw [Real.dist_eq] at hdist
    dsimp only [ε] at hdist
    linarith [(abs_lt.mp hdist).2]
  exact le_antisymm hle hge

end Erdos30
