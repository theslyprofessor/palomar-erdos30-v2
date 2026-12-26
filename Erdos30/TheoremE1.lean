module

public import Erdos30.TheoremD

/-!
# Paper 78 Theorem E(1): Deterministic `K = 1` Strong WT-Triples & Disproof of COT Conjecture 7.1 Part 1 (`Erdos30.TheoremE1`)

Constructs the explicit deterministic (`K = 1`) strong WT-triple family for every integer `L ≥ 3`
with `υ = L`, `σ = 2 L`, `β = 4 / 3`, and `0 < α_L ≤ 2 / 3 + 4 L 2^{-(L - 2)}`, and combines it
with Theorem D (`theorem_D_wt_triple_lower_bound`) to prove:
`x_1 = 4 * √2 / 3 ∧ x_2 = 4 * √2 / 3 ∧ ¬ (x_1 < x_2)`.
-/

@[expose] public section

namespace Erdos30

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ## Section 1: Explicit Deterministic Strong WT-Triple Family (`L ≥ 3`) -/

/-- Shifted one-sided linear window on `[L - 1, L]`: `w_L(y) = 2 (L - y) 1_{[L-1, L]}(y)`. -/
noncomputable def detW (L : ℕ) (y : ℝ) : ℝ :=
  if (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ) then 2 * ((L : ℝ) - y) else 0

/-- Exponentially decaying repair shift `η_L = (3 - e) 2^{-(L - 2)}`. -/
noncomputable def detEta (L : ℕ) : ℝ :=
  (3 - Real.exp 1) * (1 / 2 : ℝ) ^ (L - 2)

/-- Truncated and repaired renewal table on `[-L, L + 1] ⊆ [-L, 2 L]`. -/
noncomputable def detT (L : ℕ) (u : ℝ) : ℝ :=
  if -(L : ℝ) ≤ u ∧ u ≤ 0 then renewalOmega (u + (L : ℝ)) + detEta L
  else if 0 < u ∧ u ≤ (L : ℝ) + 1 then 1
  else 0

/-- Exact table energy excess `α_L = ‖t_L‖_2^2 - 2 L`. -/
noncomputable def detAlpha (L : ℕ) : ℝ :=
  (∫ x, (detT L x) ^ 2) - 2 * (L : ℝ)

lemma detEta_pos (L : ℕ) : 0 < detEta L := by
  unfold detEta
  have h3e : 0 < 3 - Real.exp 1 := by linarith [exp_one_lt]
  positivity

lemma detW_nonneg (L : ℕ) (y : ℝ) : 0 ≤ detW L y := by
  unfold detW
  split_ifs with h
  · linarith [h.2]
  · rfl

lemma detT_nonneg (L : ℕ) (u : ℝ) : 0 ≤ detT L u := by
  unfold detT
  split_ifs with h1 h2
  · have hnn := renewalOmega_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ u + (L : ℝ))
    have heta := le_of_lt (detEta_pos L)
    linarith
  · norm_num
  · rfl

lemma detW_integrable (L : ℕ) :
    Integrable (detW L) volume ∧ Integrable (fun y => (detW L y) ^ 2) volume := by
  have heq1 : detW L = Set.indicator (Set.Icc ((L : ℝ) - 1) (L : ℝ)) (fun y => 2 * ((L : ℝ) - y)) := by
    ext y; by_cases h : (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)
    · simp only [detW, h, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
    · simp only [detW, h, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
  have heq2 : (fun y => (detW L y) ^ 2) =
      Set.indicator (Set.Icc ((L : ℝ) - 1) (L : ℝ)) (fun y => (2 * ((L : ℝ) - y)) ^ 2) := by
    ext y; by_cases h : (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)
    · simp only [detW, h, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
    · simp only [detW, h, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [heq1, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous (fun y : ℝ => 2 * ((L : ℝ) - y))).continuousOn.integrableOn_Icc
  · rw [heq2, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous (fun y : ℝ => (2 * ((L : ℝ) - y)) ^ 2)).continuousOn.integrableOn_Icc

lemma detW_mass (L : ℕ) : ∫ y, detW L y = 1 := by
  have heq : detW L = Set.indicator (Set.Icc ((L : ℝ) - 1) (L : ℝ)) (fun y => 2 * ((L : ℝ) - y)) := by
    ext y; by_cases h : (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)
    · simp only [detW, h, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
    · simp only [detW, h, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (L : ℝ) - 1 ≤ (L : ℝ))]
  have hd : ∀ y ∈ Set.uIcc ((L : ℝ) - 1) (L : ℝ),
      HasDerivAt (fun s : ℝ => -(((L : ℝ) - s) ^ 2)) (2 * ((L : ℝ) - y)) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℝ => (L : ℝ) - s) (-1) y := by
      have h := (hasDerivAt_const y (L : ℝ)).sub (hasDerivAt_id' y)
      convert h using 1; ring
    have h2 := (h1.pow 2).neg
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun y : ℝ => 2 * ((L : ℝ) - y))).intervalIntegrable _ _)]
  ring

lemma detW_energy (L : ℕ) : ∫ y, (detW L y) ^ 2 = 4 / 3 := by
  have heq : (fun y => (detW L y) ^ 2) =
      Set.indicator (Set.Icc ((L : ℝ) - 1) (L : ℝ)) (fun y => (2 * ((L : ℝ) - y)) ^ 2) := by
    ext y; by_cases h : (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)
    · simp only [detW, h, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
    · simp only [detW, h, ↓reduceIte, Set.indicator_of_notMem (show y ∉ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]; norm_num
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (L : ℝ) - 1 ≤ (L : ℝ))]
  have hd : ∀ y ∈ Set.uIcc ((L : ℝ) - 1) (L : ℝ),
      HasDerivAt (fun s : ℝ => -(4 / 3 : ℝ) * ((L : ℝ) - s) ^ 3) ((2 * ((L : ℝ) - y)) ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℝ => (L : ℝ) - s) (-1) y := by
      have h := (hasDerivAt_const y (L : ℝ)).sub (hasDerivAt_id' y)
      convert h using 1; ring
    have h2 := (h1.pow 3).const_mul (-(4 / 3 : ℝ))
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun y : ℝ => (2 * ((L : ℝ) - y)) ^ 2)).intervalIntegrable _ _)]
  ring

lemma detT_integrable (L : ℕ) :
    Integrable (detT L) volume ∧ Integrable (fun u => (detT L u) ^ 2) volume := by
  have hsplit : detT L =
      Set.indicator (Set.Icc (-(L : ℝ)) 0) (fun u => renewalOmega (u + (L : ℝ)) + detEta L) +
      Set.indicator (Set.Ioc 0 ((L : ℝ) + 1)) (fun _ => (1 : ℝ)) := by
    ext u
    simp only [Pi.add_apply, detT]
    by_cases h1 : -(L : ℝ) ≤ u ∧ u ≤ 0
    · have h2 : ¬ (0 < u ∧ u ≤ (L : ℝ) + 1) := fun h => by linarith [h1.2, h.1]
      simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
    · by_cases h2 : 0 < u ∧ u ≤ (L : ℝ) + 1
      · simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
      · simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
  have hsplit_sq : (fun u => (detT L u) ^ 2) =
      Set.indicator (Set.Icc (-(L : ℝ)) 0) (fun u => (renewalOmega (u + (L : ℝ)) + detEta L) ^ 2) +
      Set.indicator (Set.Ioc 0 ((L : ℝ) + 1)) (fun _ => (1 : ℝ)) := by
    ext u
    simp only [Pi.add_apply, detT]
    by_cases h1 : -(L : ℝ) ≤ u ∧ u ≤ 0
    · have h2 : ¬ (0 < u ∧ u ≤ (L : ℝ) + 1) := fun h => by linarith [h1.2, h.1]
      simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
    · by_cases h2 : 0 < u ∧ u ≤ (L : ℝ) + 1
      · simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
      · simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
  have hdom1 : IntegrableOn (fun u => renewalOmega (u + (L : ℝ)) + detEta L) (Set.Icc (-(L : ℝ)) 0) volume := by
    refine (integrableOn_const (C := 2 + detEta L) (hs := measure_Icc_lt_top.ne)).mono'
      ((renewalOmega_measurable.comp (measurable_id.add measurable_const)).add measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      linarith [renewalOmega_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ)), detEta_pos L])]
    linarith [renewalOmega_le_two (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ))]
  have hdom2 : IntegrableOn (fun u => (renewalOmega (u + (L : ℝ)) + detEta L) ^ 2) (Set.Icc (-(L : ℝ)) 0) volume := by
    refine (integrableOn_const (C := (2 + detEta L) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (((renewalOmega_measurable.comp (measurable_id.add measurable_const)).add measurable_const).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ renewalOmega (u + (L : ℝ)) + detEta L := by
      linarith [renewalOmega_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ)), detEta_pos L]
    have hle : renewalOmega (u + (L : ℝ)) + detEta L ≤ 2 + detEta L := by
      linarith [renewalOmega_le_two (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ))]
    exact pow_le_pow_left₀ hnn hle 2
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact (integrable_indicator_iff measurableSet_Icc |>.mpr hdom1).add
      (integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
  · rw [hsplit_sq]
    exact (integrable_indicator_iff measurableSet_Icc |>.mpr hdom2).add
      (integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne)))

lemma det_covering {L : ℕ} (hL : 3 ≤ L) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * (L : ℝ)) :
    1 ≤ ∫ y, detW L y * detT L (x - y) := by
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  -- Reduce to interval integral over `[L - 1, L]` and substitute `s = y - (L - 1) ∈ [0, 1]`
  have hrew : ∫ y, detW L y * detT L (x - y) =
      ∫ s in (0 : ℝ)..1, 2 * (1 - s) * detT L (x - (L : ℝ) + 1 - s) := by
    have hind : (fun y => detW L y * detT L (x - y)) =
        Set.indicator (Set.Icc ((L : ℝ) - 1) (L : ℝ)) (fun y => 2 * ((L : ℝ) - y) * detT L (x - y)) := by
      ext y; by_cases h : (L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)
      · simp only [detW, h, and_self, ↓reduceIte, Set.indicator_of_mem (show y ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
      · simp only [detW, h, ↓reduceIte, zero_mul, Set.indicator_of_notMem (show y ∉ Set.Icc ((L : ℝ) - 1) (L : ℝ) from h)]
    rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (L : ℝ) - 1 ≤ (L : ℝ))]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => 2 * ((L : ℝ) - y) * detT L (x - y)) ((L : ℝ) - 1) (a := (0 : ℝ)) (b := 1)
    simp only [add_zero, sub_add_cancel] at hcomp
    rw [← hcomp]
    congr 1; ext s
    have h1 : (L : ℝ) - ((L : ℝ) - 1 + s) = 1 - s := by ring
    have h2 : x - ((L : ℝ) - 1 + s) = x - (L : ℝ) + 1 - s := by ring
    rw [h1, h2]
  rw [hrew]
  have hT_int : IntervalIntegrable (fun s => 2 * (1 - s) * detT L (x - (L : ℝ) + 1 - s)) volume 0 1 := by
    have h1 := (detT_integrable L).1.comp_sub_left (x - (L : ℝ) + 1)
    exact (h1.intervalIntegrable (a := 0) (b := 1)).continuousOn_mul
      (by fun_prop : Continuous (fun s : ℝ => 2 * (1 - s))).continuousOn |>.congr
      (fun s _ => by ring)
  have hbase : ∫ s in (0 : ℝ)..1, 2 * (1 - s) = 1 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => -((1 - u) ^ 2)) (2 * (1 - s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
        convert h using 1; ring
      convert (h1.pow 2).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun s : ℝ => 2 * (1 - s))).intervalIntegrable 0 1)]
    ring
  by_cases hxA : x ≤ (L : ℝ) - 1
  · -- Case 1: `x ∈ (0, L - 1]`, so `x - L + 1 - s ∈ [-L, 0]` for all `s ∈ [0, 1]`.
    have hcongr : EqOn (fun s => 2 * (1 - s) * detT L (x - (L : ℝ) + 1 - s))
        (fun s => 2 * (1 - s) * (renewalOmega (x + 1 - s) + detEta L)) (Set.uIcc 0 1) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have h1 : -(L : ℝ) ≤ x - (L : ℝ) + 1 - s ∧ x - (L : ℝ) + 1 - s ≤ 0 :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [detT, h1, and_self, ↓reduceIte]
      have harg : x - (L : ℝ) + 1 - s + (L : ℝ) = x + 1 - s := by ring
      rw [harg]
    rw [intervalIntegral.integral_congr hcongr]
    -- Substitute `v = 1 - s` (`s = 1 - v`)
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun v : ℝ => 2 * v * (renewalOmega (x + v) + detEta L)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    have harg_eq : (fun s : ℝ => 2 * (1 - s) * (renewalOmega (x + (1 - s)) + detEta L)) =
        (fun s : ℝ => 2 * (1 - s) * (renewalOmega (x + 1 - s) + detEta L)) := by
      ext s; congr 2; congr 1; ring
    rw [← harg_eq, hsub]
    have hcov : ∫ v in (0 : ℝ)..1, v * renewalR (x + v) = 1 := by
      have hsh := intervalIntegral.integral_comp_add_left
        (f := fun z : ℝ => (z - x) * renewalR z) x (a := (0 : ℝ)) (b := 1)
      simp only [add_sub_cancel_left, add_zero] at hsh
      rw [hsh]
      exact renewalR_covering_aux (le_of_lt hx0)
    have hsplit_int : ∫ v in (0 : ℝ)..1, 2 * v * (renewalOmega (x + v) + detEta L) =
        2 * (∫ v in (0 : ℝ)..1, v * renewalR (x + v)) - 2 * (∫ v in (0 : ℝ)..1, v) +
        detEta L * (∫ v in (0 : ℝ)..1, 2 * v) := by
      have hR : IntervalIntegrable (fun v : ℝ => v * renewalR (x + v)) volume 0 1 := by
        have h0 : IntervalIntegrable (fun v : ℝ => renewalR (x + v)) volume 0 1 := by
          have h1 := (renewalR_intervalIntegrable (le_of_lt hx0) (by linarith : (0 : ℝ) ≤ x + 1)).comp_add_left x
          simpa [add_zero] using h1
        exact h0.continuousOn_mul continuous_id.continuousOn
      have hv1 : IntervalIntegrable (fun v : ℝ => v) volume 0 1 := continuous_id.intervalIntegrable 0 1
      have hrew2 : (fun v : ℝ => 2 * v * (renewalOmega (x + v) + detEta L)) =
          fun v => 2 * (v * renewalR (x + v)) - 2 * v + detEta L * (2 * v) := by
        ext v; simp [renewalOmega]; ring
      conv_lhs =>
        rw [hrew2,
          intervalIntegral.integral_add ((hR.const_mul 2).sub (hv1.const_mul 2)) ((hv1.const_mul 2).const_mul (detEta L)),
          intervalIntegral.integral_sub (hR.const_mul 2) (hv1.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    have hint_v : ∫ v in (0 : ℝ)..1, v = 1 / 2 := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2) v v := by
        intro v _; convert (hasDerivAt_pow 2 v).div_const 2 using 1; simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    have hint_2v : ∫ v in (0 : ℝ)..1, 2 * v = 1 := by
      rw [intervalIntegral.integral_const_mul, hint_v]; norm_num
    rw [hsplit_int, hcov, hint_v, hint_2v]
    linarith [detEta_pos L]
  · push Not at hxA
    -- Cases 2 & 3 combined: `x > L - 1`, so for a.e. `s ∈ [0, 1]`, `detT L (x - L + 1 - s) ≥ 1`!
    have hge : ∫ s in (0 : ℝ)..1, 2 * (1 - s) ≤
        ∫ s in (0 : ℝ)..1, 2 * (1 - s) * detT L (x - (L : ℝ) + 1 - s) := by
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((by fun_prop : Continuous (fun s : ℝ => 2 * (1 - s))).intervalIntegrable 0 1) hT_int (fun s hs => ?_)
      have h1s : 0 ≤ 2 * (1 - s) := by linarith [hs.2]
      suffices h1 : 1 ≤ detT L (x - (L : ℝ) + 1 - s) by nlinarith
      set u : ℝ := x - (L : ℝ) + 1 - s
      by_cases hu0 : u ≤ 0
      · have hu_lo : -(L : ℝ) ≤ u := by dsimp [u]; linarith [hs.2]
        have hcond : -(L : ℝ) ≤ u ∧ u ≤ 0 := ⟨hu_lo, hu0⟩
        simp only [detT, hcond, and_self, ↓reduceIte]
        have hz_lo : (L : ℝ) - 1 ≤ u + (L : ℝ) := by dsimp [u]; linarith [hs.2]
        have hz_hi : u + (L : ℝ) ≤ (L : ℝ) := by linarith
        have hB : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
        have h12 : ∀ r ∈ Set.Ico ((2 : ℝ) - 1) 2, |renewalG r| ≤ 3 - Real.exp 1 :=
          fun r hr => renewalG_bound_Icc_one_two.1 r ⟨by linarith [hr.1], le_of_lt hr.2⟩
        have hstep := contraction_lemma_iterated (M₀ := 2) (by norm_num) hB h12 (L - 3) (u + (L : ℝ))
          ⟨by have : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := Nat.cast_sub hL; linarith,
           by have : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := Nat.cast_sub hL; linarith⟩
        have hexp_eq : (L - 3) + 1 = L - 2 := by omega
        rw [hexp_eq] at hstep
        have hg_ge : -detEta L ≤ renewalG (u + (L : ℝ)) := by
          have := (abs_le.mp hstep).1
          unfold detEta; linarith
        simp only [renewalOmega, renewalG] at hg_ge ⊢
        linarith
      · push Not at hu0
        have hu_hi : u ≤ (L : ℝ) + 1 := by dsimp [u]; linarith [hs.1]
        have hnot1 : ¬ (-(L : ℝ) ≤ u ∧ u ≤ 0) := fun h => by linarith [h.2]
        have hcond2 : 0 < u ∧ u ≤ (L : ℝ) + 1 := ⟨hu0, hu_hi⟩
        simp [detT, hnot1, hcond2]
    linarith

lemma detAlpha_bounds {L : ℕ} (hL : 3 ≤ L) :
    0 < detAlpha L ∧ detAlpha L ≤ 2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2) := by
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  -- Step 1: Exact expansion `detAlpha L = 2/3 + renewalE L + 2 * detEta L * ∫_0^L ω + (detEta L)^2 * L`
  have hformula : detAlpha L =
      2 / 3 + renewalE (L : ℝ) +
      2 * detEta L * (∫ z in (0 : ℝ)..(L : ℝ), renewalOmega z) +
      (detEta L) ^ 2 * (L : ℝ) := by
    unfold detAlpha
    have hsplit_sq : ∀ u, (detT L u) ^ 2 =
        Set.indicator (Set.Icc (-(L : ℝ)) 0) (fun u => (renewalOmega (u + (L : ℝ)) + detEta L) ^ 2) u +
        Set.indicator (Set.Ioc 0 ((L : ℝ) + 1)) (fun _ => (1 : ℝ)) u := by
      intro u; simp only [detT]
      by_cases h1 : -(L : ℝ) ≤ u ∧ u ≤ 0
      · have h2 : ¬ (0 < u ∧ u ≤ (L : ℝ) + 1) := fun h => by linarith [h1.2, h.1]
        simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
      · by_cases h2 : 0 < u ∧ u ≤ (L : ℝ) + 1 <;> simp [Set.mem_Icc, Set.mem_Ioc, h1, h2]
    have h1_int : Integrable (Set.indicator (Set.Icc (-(L : ℝ)) 0)
        (fun u => (renewalOmega (u + (L : ℝ)) + detEta L) ^ 2)) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      refine (integrableOn_const (C := (2 + detEta L) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (((renewalOmega_measurable.comp (measurable_id.add measurable_const)).add measurable_const).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀
        (by linarith [renewalOmega_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ)), detEta_pos L])
        (by linarith [renewalOmega_le_two (by linarith [hu.1] : (0 : ℝ) ≤ u + (L : ℝ))]) 2
    have h2_int : Integrable (Set.indicator (Set.Ioc 0 ((L : ℝ) + 1)) (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    simp_rw [hsplit_sq]
    rw [integral_add h1_int h2_int,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc]
    have hI2 : ∫ _ in Set.Ioc (0 : ℝ) ((L : ℝ) + 1), (1 : ℝ) = (L : ℝ) + 1 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    rw [hI2, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L : ℝ) ≤ 0)]
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun z : ℝ => (renewalOmega z + detEta L) ^ 2) (L : ℝ) (a := -(L : ℝ)) (b := 0)
    simp only [neg_add_cancel, zero_add] at hshift
    rw [hshift]
    have hOm_int : IntervalIntegrable renewalOmega volume 0 (L : ℝ) :=
      (renewalR_intervalIntegrable (le_refl 0) (by linarith)).sub intervalIntegrable_const
    have hOm2_int : IntervalIntegrable (fun z => (renewalOmega z) ^ 2) volume 0 (L : ℝ) := by
      have heq : (fun z => (renewalOmega z) ^ 2) = fun z => (renewalR z) ^ 2 - 2 * renewalR z + 1 := by
        ext z; simp [renewalOmega]; ring
      rw [heq]
      exact ((renewalR_sq_intervalIntegrable (le_refl 0) (by linarith)).sub
        ((renewalR_intervalIntegrable (le_refl 0) (by linarith)).const_mul 2)).add intervalIntegrable_const
    have hexp : (fun z => (renewalOmega z + detEta L) ^ 2) =
        fun z => (renewalOmega z) ^ 2 + (2 * detEta L) * renewalOmega z + (detEta L) ^ 2 := by
      ext z; ring
    rw [hexp,
      intervalIntegral.integral_add (hOm2_int.add (hOm_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add hOm2_int (hOm_int.const_mul _),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hte := table_energy_exact (H := 1) (N := (L : ℝ) - 1) (by norm_num) (by linarith)
    have hte_lhs : ∫ x in (-(1 : ℝ))..((L : ℝ) - 1), (renewalOmega ((x + 1) / 1)) ^ 2 =
        ∫ z in (0 : ℝ)..(L : ℝ), (renewalOmega z) ^ 2 := by
      simp only [div_one]
      have h := intervalIntegral.integral_comp_add_right
        (f := fun z : ℝ => (renewalOmega z) ^ 2) (1 : ℝ) (a := -(1 : ℝ)) (b := (L : ℝ) - 1)
      simpa using h
    rw [hte_lhs] at hte
    have hte_arg : 1 + ((L : ℝ) - 1) / 1 = (L : ℝ) := by ring
    rw [hte_arg] at hte
    linarith
  -- Step 2: Bounds on `renewalE L` and `∫_0^L renewalOmega`
  have hE_ub : renewalE (L : ℝ) ≤ ((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ (L - 2) := by
    have h := renewalE_bound_from_two (M := (L : ℝ)) (by linarith)
    have hfl : Nat.floor ((L : ℝ) - 2) = L - 2 := by
      rw [Nat.floor_eq_iff (by linarith)]
      have hsub : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := Nat.cast_sub (by omega)
      constructor <;> linarith
    rwa [hfl] at h
  have hOm_ub : ∫ z in (0 : ℝ)..(L : ℝ), renewalOmega z ≤ 2 * (L : ℝ) := by
    have hOm_int : IntervalIntegrable renewalOmega volume 0 (L : ℝ) :=
      (renewalR_intervalIntegrable (le_refl 0) (by linarith)).sub intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ (L : ℝ))
      hOm_int intervalIntegrable_const (fun z hz => renewalOmega_le_two hz.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  have hOm_lb : 0 ≤ ∫ z in (0 : ℝ)..(L : ℝ), renewalOmega z :=
    intervalIntegral.integral_nonneg (by linarith) (fun z hz => renewalOmega_nonneg hz.1)
  -- Step 3: Lower bound `renewalE L ≥ -1/12` via conserved linear + quadratic identities!
  have hE_lb : -(1 / 12 : ℝ) ≤ renewalE (L : ℝ) := by
    have hlin := renewalG_conserved_linear (M := (L : ℝ)) (by linarith)
    have hquad := renewalG_conserved_quadratic (M := (L : ℝ)) (by linarith)
    have hsplit : ∫ z in (0 : ℝ)..(L : ℝ), (2 * renewalG z + (renewalG z) ^ 2) =
        2 * (∫ z in (0 : ℝ)..(L : ℝ), renewalG z) + ∫ z in (0 : ℝ)..(L : ℝ), (renewalG z) ^ 2 := by
      rw [intervalIntegral.integral_add
        ((renewalG_intervalIntegrable (le_refl 0) (by linarith)).const_mul 2)
        (renewalG_sq_intervalIntegrable (le_refl 0) (by linarith)),
        intervalIntegral.integral_const_mul]
    have hg_bd : ∀ s ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ), |renewalG s| ≤ 1 / 6 := by
      intro s hs
      have hB : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
      have h12 : ∀ r ∈ Set.Ico ((2 : ℝ) - 1) 2, |renewalG r| ≤ 3 - Real.exp 1 :=
        fun r hr => renewalG_bound_Icc_one_two.1 r ⟨by linarith [hr.1], le_of_lt hr.2⟩
      have hstep := contraction_lemma_iterated (M₀ := 2) (by norm_num) hB h12 (L - 3) s
        ⟨by have : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := Nat.cast_sub hL; linarith [hs.1],
         by have : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := Nat.cast_sub hL; linarith [hs.2]⟩
      have hpow : (1 / 2 : ℝ) ^ (L - 3 + 1) ≤ 1 / 2 := by
        have h1 : 1 ≤ L - 3 + 1 := by omega
        calc (1 / 2 : ℝ) ^ (L - 3 + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
          _ = 1 / 2 := pow_one _
      have h3e_le : 3 - Real.exp 1 ≤ 3 / 10 := by linarith [exp_one_gt]
      nlinarith
    have hI_lin : ∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG ((L : ℝ) - 1 + u) ≤ 1 / 36 := by
      have hg0 : IntervalIntegrable (fun u : ℝ => renewalG ((L : ℝ) - 1 + u)) volume 0 1 := by
        have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ (L : ℝ) - 1) (by linarith : (0 : ℝ) ≤ (L : ℝ))).comp_add_left ((L : ℝ) - 1)
        simpa using this
      have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).continuousOn)
        ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u) * (1 / 6 : ℝ))).intervalIntegrable 0 1)
        (fun u hu => by
          have hg := (abs_le.mp (hg_bd ((L : ℝ) - 1 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2
          have hunn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
          nlinarith)
      have hval : ∫ u in (0 : ℝ)..1, u * (1 - u) * (1 / 6 : ℝ) = 1 / 36 := by
        rw [intervalIntegral.integral_mul_const]
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3) (u * (1 - u)) u := by
          intro u _; convert ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3) using 1; simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable 0 1)]
        ring
      linarith
    have hI_quad : ∫ s in ((L : ℝ) - 1)..(L : ℝ),
        ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..(L : ℝ), renewalG r)) ^ 2 ≤ 1 / 36 := by
      have hG_cont : ContinuousOn (fun s : ℝ => ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..(L : ℝ), renewalG r)) ^ 2)
          (Set.Icc ((L : ℝ) - 1) (L : ℝ)) := by
        have h1 := renewalG1_continuousOn_Ici.mono (fun s (hs : s ∈ Set.Icc ((L : ℝ) - 1) (L : ℝ)) =>
          show (0 : ℝ) ≤ s by linarith [hs.1])
        exact (h1.sub continuousOn_const).pow 2
      have hle : ∫ s in ((L : ℝ) - 1)..(L : ℝ),
            ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..(L : ℝ), renewalG r)) ^ 2 ≤
          ∫ _ in ((L : ℝ) - 1)..(L : ℝ), (1 / 6 : ℝ) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith : (L : ℝ) - 1 ≤ (L : ℝ))
          (hG_cont.intervalIntegrable_of_Icc (by linarith))
          intervalIntegrable_const
          (fun s hs => by
            have hsub : (∫ r in (0 : ℝ)..(L : ℝ), renewalG r) - (∫ r in (0 : ℝ)..s, renewalG r) =
                ∫ r in s..(L : ℝ), renewalG r := by
              have ha := intervalIntegral.integral_add_adjacent_intervals
                (renewalG_intervalIntegrable (a := 0) (b := s) (le_refl 0) (by linarith [hs.1]))
                (renewalG_intervalIntegrable (a := s) (b := (L : ℝ)) (by linarith [hs.1]) (by linarith))
              linarith
            have habs : |(∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..(L : ℝ), renewalG r)| ≤ 1 / 6 := by
              rw [abs_sub_comm, hsub]
              calc |∫ r in s..(L : ℝ), renewalG r|
                  = ‖∫ r in s..(L : ℝ), renewalG r‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ r in s..(L : ℝ), ‖renewalG r‖ := intervalIntegral.norm_integral_le_integral_norm hs.2
                _ ≤ ∫ r in s..(L : ℝ), (1 / 6 : ℝ) :=
                    intervalIntegral.integral_mono_on hs.2
                      (renewalG_intervalIntegrable (by linarith [hs.1]) (by linarith)).norm intervalIntegrable_const
                      (fun r hr => by rw [Real.norm_eq_abs]; exact hg_bd r ⟨by linarith [hs.1, hr.1], hr.2⟩)
                _ = ((L : ℝ) - s) * (1 / 6 : ℝ) := by simp
                _ ≤ 1 * (1 / 6 : ℝ) := by nlinarith [hs.1]
                _ = 1 / 6 := one_mul _
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    unfold renewalE
    rw [hsplit]
    linarith
  -- Step 4: Combine into `0 < detAlpha L` and `detAlpha L ≤ 2/3 + 4 L 2^{-(L-2)}`
  have heta_pos := detEta_pos L
  constructor
  · rw [hformula]
    have h1 : 0 ≤ 2 * detEta L * ∫ z in (0 : ℝ)..(L : ℝ), renewalOmega z := by positivity
    have h2 : 0 ≤ (detEta L) ^ 2 * (L : ℝ) := by positivity
    linarith
  · rw [hformula]
    have h3e_le : 3 - Real.exp 1 ≤ 3 / 10 := by linarith [exp_one_gt]
    have h3e_nn : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    have hpow_le : (1 / 2 : ℝ) ^ (L - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (L - 2) := by positivity
    have heta_sq_le : (detEta L) ^ 2 ≤ (detEta L) := by
      unfold detEta
      have h0 : 0 ≤ (3 - Real.exp 1) * (1 / 2 : ℝ) ^ (L - 2) := mul_nonneg h3e_nn hpow_nn
      have h1 : (3 - Real.exp 1) * (1 / 2 : ℝ) ^ (L - 2) ≤ 1 := by nlinarith
      nlinarith
    have h1 : 2 * detEta L * ∫ z in (0 : ℝ)..(L : ℝ), renewalOmega z ≤ 4 * (L : ℝ) * detEta L := by
      nlinarith
    have h2 : (detEta L) ^ 2 * (L : ℝ) ≤ (L : ℝ) * detEta L := by nlinarith
    have h3 : detEta L ≤ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ (L - 2) := by unfold detEta; nlinarith
    have h4 : ((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ (L - 2) ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (L - 2) := by
      nlinarith
    nlinarith

/-- **Paper 78 Theorem E(1) (Explicit Deterministic `K = 1` Strong WT-Triple Family)**:
For every integer `L ≥ 3`, there exists an explicit deterministic (`K = 1`) strong WT-triple
with `υ = L`, `β = 4 / 3`, and `0 < α ≤ 2 / 3 + 4 * L * 2^{-(L - 2)}`. -/
theorem theorem_E1_deterministic_wt_witness_proof :
    ∀ L : ℕ, 3 ≤ L →
      ∃ (α σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
        0 < α ∧
        α ≤ 2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2) ∧
        IsStrongWTWitness (L : ℝ) α (4 / 3) 1 σ p w t := by
  intro L hL
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hb := detAlpha_bounds hL
  refine ⟨detAlpha L, 2 * (L : ℝ), fun _ => 1, fun _ => detW L, fun _ => detT L, hb.1, hb.2, ?_⟩
  refine ⟨?_, fun _ => detW_nonneg L, fun _ => detT_nonneg L⟩
  refine ⟨le_refl 1, le_refl _, fun _ => by norm_num, by simp,
    fun _ => (detW_integrable L).1, fun _ => (detT_integrable L).1,
    fun _ _ => (detW_integrable L).2, fun _ _ => (detT_integrable L).2,
    ?_, ?_, ?_, fun _ => detW_mass L, ?_, ?_, ?_, ?_⟩
  · -- Support of `detW L` in `[0, L]`
    intro _ y hy
    unfold detW
    have hnot : ¬ ((L : ℝ) - 1 ≤ y ∧ y ≤ (L : ℝ)) := fun h => hy ⟨by linarith [h.1], h.2⟩
    simp only [hnot, ↓reduceIte]
  · -- Support of `detT L` in `[-L, 2 L]`
    intro _ u hu
    unfold detT
    have hnot1 : ¬ (-(L : ℝ) ≤ u ∧ u ≤ 0) := fun h => hu ⟨h.1, by linarith [h.2]⟩
    have hnot2 : ¬ (0 < u ∧ u ≤ (L : ℝ) + 1) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [hnot1, hnot2]
  · -- `detT L x = 1` on `(0, 2 L - L) = (0, L)`
    intro _ x hx
    unfold detT
    have hnot1 : ¬ (-(L : ℝ) ≤ x ∧ x ≤ 0) := fun h => by linarith [hx.1, h.2]
    have h2 : 0 < x ∧ x ≤ (L : ℝ) + 1 := ⟨hx.1, by linarith [hx.2]⟩
    simp [hnot1, h2]
  · -- Energy bound (iii)
    simp only [Fin.sum_univ_one, one_mul, detAlpha]
    linarith
  · -- Energy bound (iv)
    simp only [Fin.sum_univ_one, one_mul, detW_energy L, le_refl]
  · -- Autocorrelation nonnegativity (v)
    intro x
    simp only [Fin.sum_univ_one, one_mul]
    exact integral_nonneg (fun y => mul_nonneg (detW_nonneg L y) (detW_nonneg L (y - x)))
  · -- Covering on `(0, 2 L)` (vi)
    intro x hx
    simp only [Fin.sum_univ_one, one_mul]
    exact det_covering hL hx.1 hx.2

/-! ## Section 2: End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1 -/

private lemma nat_le_two_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith

lemma det_tail_tendsto_zero :
    Tendsto (fun L : ℕ => 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2)) atTop (nhds 0) := by
  have hpow : Tendsto (fun L : ℕ => 32 * (3 / 4 : ℝ) ^ L) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul 32
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow2 : (1 / 2 : ℝ) ^ (L - 2) = 4 * (1 / 2 : ℝ) ^ L := by
    have heq : L = (L - 2) + 2 := (Nat.sub_add_cancel hL).symm
    conv_rhs => rw [heq, pow_add]
    ring
  rw [hpow2]
  have hlin := nat_le_two_mul_three_halves_pow L
  have hmul : (3 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L = (3 / 4 : ℝ) ^ L := by
    rw [← mul_pow]; norm_num
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  calc 4 * (L : ℝ) * (4 * (1 / 2 : ℝ) ^ L)
      = 16 * (L : ℝ) * (1 / 2 : ℝ) ^ L := by ring
    _ ≤ 16 * (2 * (3 / 2 : ℝ) ^ L) * (1 / 2 : ℝ) ^ L := by nlinarith
    _ = 32 * ((3 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L) := by ring
    _ = 32 * (3 / 4 : ℝ) ^ L := by rw [hmul]

/-- **Paper 78 Theorem E(1) (End-to-End Disproof of Carter-O'Bryant-Tao Conjecture 7.1 Part 1)**:
`x_1 = 4 * √2 / 3`, `x_2 = 4 * √2 / 3`, and `¬ (x_1 < x_2)`. -/
theorem disproof_cot_conj_7_1_part1_proof :
    x_1 = 4 * Real.sqrt 2 / 3 ∧ x_2 = 4 * Real.sqrt 2 / 3 ∧ ¬ (x_1 < x_2) := by
  set S₁ : Set ℝ := { c : ℝ | ∃ υ α β, IsWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }
  set S₂ : Set ℝ := { c : ℝ | ∃ υ α β, IsDeterministicWTTriple υ α β ∧ c = 2 * Real.sqrt (α * β) }
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro c ⟨υ, α, β, ⟨hυ, hα, hβ, σ, p, w, t, hW⟩, rfl⟩
    exact ⟨υ, α, β, ⟨hυ, hα, hβ, 1, σ, p, w, t, hW⟩, rfl⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨α, σ, p, w, t, hα, _, hW⟩ := theorem_E1_deterministic_wt_witness_proof 3 (le_refl 3)
    exact ⟨2 * Real.sqrt (α * (4 / 3)), (3 : ℝ), α, 4 / 3,
      ⟨by norm_num, hα, by norm_num, σ, p, w, t, hW.1⟩, rfl⟩
  have hS₁_ne : S₁.Nonempty := hS₂_ne.mono hS₂_sub
  have hS₁_lb : ∀ c ∈ S₁, 4 * Real.sqrt 2 / 3 ≤ c := by
    rintro c ⟨υ, α, β, hWT, rfl⟩
    exact (theorem_D_wt_triple_lower_bound_proof hWT).2
  have hS₁_bdd : BddBelow S₁ := ⟨4 * Real.sqrt 2 / 3, hS₁_lb⟩
  have hx1_ge : 4 * Real.sqrt 2 / 3 ≤ x_1 := le_csInf hS₁_ne hS₁_lb
  have hx1_le_x2 : x_1 ≤ x_2 := csInf_le_csInf hS₁_bdd hS₂_ne hS₂_sub
  have hx2_le : x_2 ≤ 4 * Real.sqrt 2 / 3 := by
    by_contra hgt
    push Not at hgt
    set ε : ℝ := x_2 - 4 * Real.sqrt 2 / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlim : Tendsto (fun L : ℕ =>
        2 * Real.sqrt ((2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2)) * (4 / 3)))
        atTop (nhds (4 * Real.sqrt 2 / 3)) := by
      have h1 : Tendsto (fun L : ℕ => (2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2)) * (4 / 3))
          atTop (nhds ((2 / 3 + 0) * (4 / 3))) :=
        (tendsto_const_nhds.add det_tail_tendsto_zero).mul_const (4 / 3)
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1 |>.const_mul 2
      have htarget : 2 * Real.sqrt ((2 / 3 + 0) * (4 / 3)) = 4 * Real.sqrt 2 / 3 := by
        rw [add_zero, show (2 / 3 : ℝ) * (4 / 3) = (2 / 3 : ℝ) ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      rwa [htarget] at h2
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    set L : ℕ := max N 3
    have hL3 : 3 ≤ L := le_max_right _ _
    have hLN : N ≤ L := le_max_left _ _
    obtain ⟨α, σ, p, w, t, hα, hα_le, hW⟩ := theorem_E1_deterministic_wt_witness_proof L hL3
    have hmem : 2 * Real.sqrt (α * (4 / 3)) ∈ S₂ :=
      ⟨(L : ℝ), α, 4 / 3, ⟨by positivity, hα, by norm_num, σ, p, w, t, hW.1⟩, rfl⟩
    have hx2_le_c : x_2 ≤ 2 * Real.sqrt (α * (4 / 3)) := csInf_le (hS₁_bdd.mono hS₂_sub) hmem
    have hmono : 2 * Real.sqrt (α * (4 / 3)) ≤
        2 * Real.sqrt ((2 / 3 + 4 * (L : ℝ) * (1 / 2 : ℝ) ^ (L - 2)) * (4 / 3)) := by
      gcongr
    have hdist := hN L hLN
    rw [Real.dist_eq] at hdist
    have hlt := (abs_lt.mp hdist).2
    dsimp [ε] at hlt
    linarith
  have hx1_eq : x_1 = 4 * Real.sqrt 2 / 3 := le_antisymm (le_trans hx1_le_x2 hx2_le) hx1_ge
  have hx2_eq : x_2 = 4 * Real.sqrt 2 / 3 := le_antisymm hx2_le (le_trans hx1_ge hx1_le_x2)
  exact ⟨hx1_eq, hx2_eq, by rw [hx1_eq, hx2_eq]; exact lt_irrefl _⟩

end Erdos30
