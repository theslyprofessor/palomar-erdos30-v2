module

public import Erdos30.RenewalKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Renewal Function Global Analysis (`Erdos30.RenewalAnalysis`)

Establishes global bounds, exponential decay, measurability, improper integrability,
the autocorrelation identity `renewalA t = exp t - 2 * t - 2 / 3` on `[0, 1]`,
Paper 78 Lemma 4.1 (`renewalH s ≥ 8 / 3` for all `s ≥ 0`), and `L^2` convolution continuity.
-/

@[expose] public section

namespace Erdos30

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ## Section 1: Measurability, Global Bounds, and Exponential Decay of `renewalR`, `renewalOmega`, `renewalG` -/

lemma renewalR_measurable : Measurable renewalR := by
  have hpiece : ∀ n : ℕ, Measurable (renewalPiece n) := by
    intro n
    unfold renewalPiece
    refine Finset.measurable_sum _ (fun j _ => Measurable.const_mul ?_ _)
    cases j with
    | zero =>
      simp only [renewalTerm]
      exact Real.continuous_exp.measurable.comp (measurable_id.sub measurable_const)
    | succ k =>
      simp only [renewalTerm]
      have hc : Continuous (fun z : ℝ =>
          ((z - ((k + 1 : ℕ) : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) +
            (z - ((k + 1 : ℕ) : ℝ)) ^ k / (k.factorial : ℝ)) *
          Real.exp (z - ((k + 1 : ℕ) : ℝ))) := by fun_prop
      exact hc.measurable
  have hfloor : Measurable (fun z : ℝ => renewalPiece (Nat.floor z) z) := by
    intro s hs
    have heq : (fun z : ℝ => renewalPiece (Nat.floor z) z) ⁻¹' s =
        ⋃ n : ℕ, ((Nat.floor ⁻¹' ({n} : Set ℕ)) ∩ (renewalPiece n ⁻¹' s)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨Nat.floor z, rfl, h⟩
      · rintro ⟨n, rfl, h⟩; exact h
    rw [heq]
    refine MeasurableSet.iUnion (fun n => ?_)
    have hfl_meas : Measurable (Nat.floor : ℝ → ℕ) :=
      Monotone.measurable Nat.floor_mono
    exact (hfl_meas (measurableSet_singleton n)).inter (hpiece n hs)
  unfold renewalR
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hfloor

lemma renewalOmega_measurable : Measurable renewalOmega :=
  renewalR_measurable.sub measurable_const

lemma renewalG_measurable : Measurable renewalG :=
  renewalR_measurable.sub measurable_const

lemma renewalG_decay {z : ℝ} (hz : 1 ≤ z) :
    |renewalG z| ≤ (3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (z - 1)) := by
  by_cases hz2 : z < 2
  · have hfl : Nat.floor (z - 1) = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [hfl, pow_zero, mul_one]
    exact renewalG_bound_Icc_one_two.1 z ⟨hz, le_of_lt hz2⟩
  · push Not at hz2
    set n : ℕ := Nat.floor (z - 2)
    have hn_le : (n : ℝ) ≤ z - 2 := Nat.floor_le (by linarith)
    have hlt : z - 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z - 2)
    have hfl1 : Nat.floor (z - 1) = n + 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      push_cast
      constructor <;> linarith
    rw [hfl1]
    have hB : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    have h12 : ∀ s ∈ Set.Ico ((2 : ℝ) - 1) 2, |renewalG s| ≤ 3 - Real.exp 1 :=
      fun s hs => renewalG_bound_Icc_one_two.1 s ⟨by linarith [hs.1], le_of_lt hs.2⟩
    have hstep := contraction_lemma_iterated (M₀ := 2) (by norm_num) hB h12 n z
      ⟨by linarith, by linarith⟩
    linarith

lemma renewalG_abs_le_one {z : ℝ} (hz : 0 ≤ z) : |renewalG z| ≤ 1 := by
  by_cases hz1 : z < 1
  · rw [renewalG, renewalR_on_Ico_zero_one hz hz1, abs_le]
    have he0 : 1 ≤ Real.exp z := Real.one_le_exp hz
    have he1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt hz1)
    constructor <;> linarith [exp_one_lt]
  · push Not at hz1
    have hd := renewalG_decay hz1
    have hpow : (1 / 2 : ℝ) ^ (Nat.floor (z - 1)) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    have h3e1 : 3 - Real.exp 1 ≤ 1 := by linarith [exp_one_gt]
    nlinarith

lemma renewalOmega_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ renewalOmega z := by
  have h := (abs_le.mp (renewalG_abs_le_one hz)).1
  simp only [renewalOmega, renewalG] at h ⊢
  linarith

lemma renewalOmega_le_two {z : ℝ} (hz : 0 ≤ z) : renewalOmega z ≤ 2 := by
  have h := (abs_le.mp (renewalG_abs_le_one hz)).2
  simp only [renewalOmega, renewalG] at h ⊢
  linarith

lemma renewalR_ge_one {z : ℝ} (hz : 0 ≤ z) : 1 ≤ renewalR z := by
  have h := renewalOmega_nonneg hz
  simp only [renewalOmega] at h
  linarith

lemma renewalR_le_three {z : ℝ} (hz : 0 ≤ z) : renewalR z ≤ 3 := by
  have h := renewalOmega_le_two hz
  simp only [renewalOmega] at h
  linarith

lemma renewalG_exp_bound {z : ℝ} (hz : 0 ≤ z) :
    |renewalG z| ≤ 2 * Real.exp (-(Real.log 2) * z) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hz1 : z < 1
  · have h1 := renewalG_abs_le_one hz
    have hmul : -(Real.log 2) * 1 ≤ -(Real.log 2) * z := by nlinarith
    have hexp : Real.exp (-(Real.log 2) * 1) ≤ Real.exp (-(Real.log 2) * z) :=
      Real.exp_le_exp.mpr hmul
    have hhalf : Real.exp (-(Real.log 2) * 1) = 1 / 2 := by
      rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    linarith
  · push Not at hz1
    have hd := renewalG_decay hz1
    set n : ℕ := Nat.floor (z - 1)
    have hlt : z - 1 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z - 1)
    have hpow_eq : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2) * (n : ℝ)) := by
      rw [show (-(Real.log 2) * (n : ℝ)) = (n : ℝ) * (-Real.log 2) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hle_exp : Real.exp (-(Real.log 2) * (n : ℝ)) ≤
        4 * Real.exp (-(Real.log 2) * z) := by
      have hsub : -(Real.log 2) * (n : ℝ) ≤ -(Real.log 2) * (z - 2) := by nlinarith
      have h1 : Real.exp (-(Real.log 2) * (n : ℝ)) ≤ Real.exp (-(Real.log 2) * (z - 2)) :=
        Real.exp_le_exp.mpr hsub
      have h2 : Real.exp (-(Real.log 2) * (z - 2)) =
          Real.exp (2 * Real.log 2) * Real.exp (-(Real.log 2) * z) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [h2, h4] at h1
      exact h1
    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    have h3e_le : (3 - Real.exp 1) * 4 ≤ 2 := by linarith [exp_one_gt]
    have hexp_nn : 0 ≤ Real.exp (-(Real.log 2) * z) := le_of_lt (Real.exp_pos _)
    calc |renewalG z| ≤ (3 - Real.exp 1) * (1 / 2 : ℝ) ^ n := hd
      _ = (3 - Real.exp 1) * Real.exp (-(Real.log 2) * (n : ℝ)) := by rw [hpow_eq]
      _ ≤ (3 - Real.exp 1) * (4 * Real.exp (-(Real.log 2) * z)) :=
          mul_le_mul_of_nonneg_left hle_exp h3e
      _ = ((3 - Real.exp 1) * 4) * Real.exp (-(Real.log 2) * z) := by ring
      _ ≤ 2 * Real.exp (-(Real.log 2) * z) :=
          mul_le_mul_of_nonneg_right h3e_le hexp_nn

lemma renewalG_integrableOn_Ici : IntegrableOn renewalG (Set.Ici (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun z : ℝ => 2 * Real.exp (-(Real.log 2) * z)) (Set.Ici 0) volume := by
    have hIoi := (integrableOn_exp_mul_Ioi (a := -Real.log 2)
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (0 : ℝ)).const_mul 2
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  refine hdom.mono' renewalG_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [Real.norm_eq_abs]
  exact renewalG_exp_bound hz

lemma renewalG_sq_integrableOn_Ici :
    IntegrableOn (fun z : ℝ => (renewalG z) ^ 2) (Set.Ici (0 : ℝ)) volume := by
  refine renewalG_integrableOn_Ici.norm.mono'
    (renewalG_measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]
  have h1 := renewalG_abs_le_one hz
  have h0 := abs_nonneg (renewalG z)
  nlinarith

lemma renewalG_mul_shift_integrableOn_Ici {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun z : ℝ => renewalG z * renewalG (z + t)) (Set.Ici (0 : ℝ)) volume := by
  refine renewalG_integrableOn_Ici.norm.mono'
    (renewalG_measurable.mul (renewalG_measurable.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have h1 := renewalG_abs_le_one (show (0 : ℝ) ≤ z + t by linarith [Set.mem_Ici.mp hz])
  have h0 := abs_nonneg (renewalG z)
  nlinarith

/-! ## Section 2: `renewalG1`, `renewalA`, `renewalH` and Paper 78 Lemma 4.1 -/

/-- Cumulative integral `G₁(t) = ∫_0^t g(z) dz` (`t ≥ 0`). -/
noncomputable def renewalG1 (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, renewalG z

/-- Renewal autocorrelation `A(t) = ∫_{z ≥ 0} g(z) g(z + t) dz` (`t ≥ 0`). -/
noncomputable def renewalA (t : ℝ) : ℝ :=
  ∫ z in Set.Ici (0 : ℝ), renewalG z * renewalG (z + t)

/-- Dual weight function `h(s) = 2s + 2 + 2 G₁(s) - g(s) - A(s)` (Paper 78 Lemma 4.1). -/
noncomputable def renewalH (s : ℝ) : ℝ :=
  2 * s + 2 + 2 * renewalG1 s - renewalG s - renewalA s

lemma renewalG1_eq_on_Icc_zero_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    renewalG1 t = Real.exp t - 1 - 2 * t := by
  unfold renewalG1
  have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) t → renewalG z = Real.exp z - 2 := by
    have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ (1 : ℝ) := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with z hz hmem
    rw [Set.uIoc_of_le ht0] at hmem
    simp [renewalG, renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne (le_trans hmem.2 ht1) hz)]
  rw [intervalIntegral.integral_congr_ae hae]
  have hd : ∀ z ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.exp u - 2 * u) (Real.exp z - 2) z := by
    intro z _
    have h := (Real.hasDerivAt_exp z).sub ((hasDerivAt_id' z).const_mul 2)
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 t), Real.exp_zero]
  ring

lemma renewalG1_diff {t : ℝ} (ht : 1 ≤ t) :
    renewalG1 t - renewalG1 (t - 1) = renewalG t := by
  unfold renewalG1
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (renewalG_intervalIntegrable (le_refl 0) (by linarith : (0 : ℝ) ≤ t - 1))
    (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : (0 : ℝ) ≤ t))
  have hv : ∫ s in (t - 1)..t, renewalG s = renewalG t := by
    rw [show renewalG = fun s => renewalR s - 2 from rfl,
      intervalIntegral.integral_sub (renewalR_intervalIntegrable (by linarith) (by linarith))
        intervalIntegrable_const, ← renewalR_volterra_eq ht]
    simp
  linarith

lemma renewalG1_eq_on_Icc_one_two {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    renewalG1 t = Real.exp t + (1 - t) * Real.exp (t - 1) - 2 * t - 1 := by
  have hd := renewalG1_diff ht1
  have h0 := renewalG1_eq_on_Icc_zero_one (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : t - 1 ≤ 1)
  have hg : renewalG t = Real.exp t - t * Real.exp (t - 1) - 2 := by
    simp [renewalG, renewalR_on_Icc_one_two ht1 ht2]
  linarith

lemma renewalG1_continuousOn_Ici : ContinuousOn renewalG1 (Set.Ici (0 : ℝ)) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  have hI : IntegrableOn renewalG (Set.uIcc (0 : ℝ) (x + 1)) volume := by
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (0 : ℝ) ≤ x + 1)).mp
      (renewalG_intervalIntegrable (le_refl 0) (by linarith))
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := x + 1) hI
  rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)] at hprim
  have hsub : Set.Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, by show x < x + 1; linarith, fun y ⟨hy1, hy2⟩ => ⟨hy2, le_of_lt hy1⟩⟩
  exact (hprim x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hsub

lemma renewalG1_tendsto_neg_third :
    Tendsto renewalG1 atTop (nhds (-(1 / 3 : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun M : ℝ => (1 / 6 : ℝ) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hfl : Tendsto (fun M : ℝ => Nat.floor (M - 2)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro N
      refine ⟨(N : ℝ) + 2, fun M hM => Nat.le_floor (by linarith)⟩
    simpa using ((hpow.comp hfl).const_mul (3 - Real.exp 1)).const_mul (1 / 6 : ℝ)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMN : N ≤ M := le_trans (le_max_left _ _) hM
  have hlin := renewalG_conserved_linear (by linarith : (1 : ℝ) ≤ M)
  rw [Real.dist_eq]
  have heq : renewalG1 M - -(1 / 3 : ℝ) =
      -(∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u)) := by
    unfold renewalG1; linarith
  rw [heq, abs_neg]
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖u * (1 - u) * renewalG (M - 1 + u)‖ ≤
        u * (1 - u) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))) := by
    intro u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hu.1 (by linarith [hu.2]))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu.1 (by linarith [hu.2]))
    have hd := renewalG_decay (by linarith [hu.1] : (1 : ℝ) ≤ M - 1 + u)
    have hfl_le : Nat.floor (M - 2) ≤ Nat.floor (M - 1 + u - 1) :=
      Nat.floor_mono (by linarith [hu.1])
    have hpow_le : (1 / 2 : ℝ) ^ (Nat.floor (M - 1 + u - 1)) ≤ (1 / 2 : ℝ) ^ (Nat.floor (M - 2)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl_le
    have h3e : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    exact le_trans hd (mul_le_mul_of_nonneg_left hpow_le h3e)
  have hint_g : IntervalIntegrable (fun u : ℝ => u * (1 - u) * renewalG (M - 1 + u)) volume 0 1 := by
    have hg0 : IntervalIntegrable (fun u : ℝ => renewalG (M - 1 + u)) volume 0 1 := by
      have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ M - 1) (by linarith : (0 : ℝ) ≤ M)).comp_add_left (M - 1)
      simpa using this
    exact hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).continuousOn
  have habs_le : |∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u)| ≤
      ∫ u in (0 : ℝ)..1, u * (1 - u) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))) := by
    calc |∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u)|
        = ‖∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in (0 : ℝ)..1, ‖u * (1 - u) * renewalG (M - 1 + u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ u in (0 : ℝ)..1, u * (1 - u) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))) := by
          apply intervalIntegral.integral_mono_on (by norm_num) hint_g.norm
            ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))))).intervalIntegrable 0 1)
          exact hbound
  have hval : ∫ u in (0 : ℝ)..1, u * (1 - u) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))) =
      (1 / 6 : ℝ) * ((3 - Real.exp 1) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2))) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3) (u * (1 - u)) u := by
      intro u _
      have h := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)
      convert h using 1; simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable 0 1)]
    ring
  have hN_lt := hN M hMN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
    positivity)] at hN_lt
  linarith

/-- **Paper 78 Lemma 4.1(a)**: `G₁(t) ≥ -1/2` for every `t ≥ 0`. -/
theorem renewalG1_ge_neg_half {t : ℝ} (ht : 0 ≤ t) : -(1 / 2 : ℝ) ≤ renewalG1 t := by
  by_cases ht1 : t ≤ 1
  · rw [renewalG1_eq_on_Icc_zero_one ht ht1]
    have htan : 1 + (t - Real.log 2) ≤ Real.exp (t - Real.log 2) := by
      linarith [Real.add_one_le_exp (t - Real.log 2)]
    have hexp_eq : Real.exp t = 2 * Real.exp (t - Real.log 2) := by
      conv_lhs => rw [show t = Real.log 2 + (t - Real.log 2) by ring]
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hlog2_lt : Real.log 2 < 3 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      have hpow4 : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have he3 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 3 := by
        have := exp_one_gt
        nlinarith [sq_nonneg (Real.exp 1)]
      by_contra hle; push Not at hle
      have h4 : (Real.exp (3 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 4
      linarith
    linarith
  · push Not at ht1
    have hlin := renewalG_conserved_linear (le_of_lt ht1)
    have hint_g : IntervalIntegrable (fun u : ℝ => u * (1 - u) * renewalG (t - 1 + u)) volume 0 1 := by
      have hg0 : IntervalIntegrable (fun u : ℝ => renewalG (t - 1 + u)) volume 0 1 := by
        have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : (0 : ℝ) ≤ t)).comp_add_left (t - 1)
        simpa using this
      exact hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).continuousOn
    have hle : ∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (t - 1 + u) ≤
        ∫ u in (0 : ℝ)..1, u * (1 - u) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hint_g
        ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable 0 1)
      intro u hu
      have h1 := (abs_le.mp (renewalG_abs_le_one (by linarith [hu.1] : (0 : ℝ) ≤ t - 1 + u))).2
      have hunn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
      nlinarith
    have hval : ∫ u in (0 : ℝ)..1, u * (1 - u) = 1 / 6 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3) (u * (1 - u)) u := by
        intro u _
        have h := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)
        convert h using 1; simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable 0 1)]
      ring
    unfold renewalG1
    linarith

/-- Polarization conserved-quantity identity: for every `t ≥ 0` and every `M ≥ 1`,
`∫_0^M g(z) g(z + t) dz + ∫_{M-1}^M G₁(s) G₁(s + t) ds - G₁(M) G₁(M + t)` is independent of `M`. -/
theorem renewalG_conserved_polarized {t M : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M) :
    (∫ z in (0 : ℝ)..M, renewalG z * renewalG (z + t)) +
      (∫ s in (M - 1)..M, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 M * renewalG1 (M + t) =
    (∫ z in (0 : ℝ)..1, renewalG z * renewalG (z + t)) +
      (∫ s in (0 : ℝ)..1, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 1 * renewalG1 (1 + t) := by
  let Φ : ℝ → ℝ := fun u =>
    (∫ z in (0 : ℝ)..u, renewalG z * renewalG (z + t)) +
      (∫ s in (u - 1)..u, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 u * renewalG1 (u + t)
  have hgg_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun z => renewalG z * renewalG (z + t)) volume a b := by
    intro a b ha hb
    have hI := renewalG_mul_shift_integrableOn_Ici ht
    have hsub : Set.uIoc a b ⊆ Set.Ici 0 := by
      intro x hx
      rcases le_total a b with hab | hba
      · rw [Set.uIoc_of_le hab] at hx; exact le_trans ha (le_of_lt hx.1)
      · rw [Set.uIoc_of_ge hba] at hx; exact le_trans hb (le_of_lt hx.1)
    rw [intervalIntegrable_iff]
    exact hI.mono_set hsub
  have hGG_cont : ContinuousOn (fun s : ℝ => renewalG1 s * renewalG1 (s + t)) (Set.Ici 0) :=
    renewalG1_continuousOn_Ici.mul
      (renewalG1_continuousOn_Ici.comp (continuous_id.add continuous_const).continuousOn
        (fun s hs => by show (0 : ℝ) ≤ s + t; linarith [Set.mem_Ici.mp hs]))
  have hGG_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s => renewalG1 s * renewalG1 (s + t)) volume a b := by
    intro a b ha hb
    refine (hGG_cont.mono ?_).intervalIntegrable
    intro x hx
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx; exact le_trans ha hx.1
    · rw [Set.uIcc_of_ge hba] at hx; exact le_trans hb hx.1
  have hΦ_split : ∀ u ≥ 1, Φ u =
      (∫ z in (0 : ℝ)..u, renewalG z * renewalG (z + t)) +
      ((∫ s in (0 : ℝ)..u, renewalG1 s * renewalG1 (s + t)) -
        ∫ s in (0 : ℝ)..(u - 1), renewalG1 s * renewalG1 (s + t)) -
      renewalG1 u * renewalG1 (u + t) := by
    intro u hu
    simp only [Φ]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hGG_int 0 (u - 1) (le_refl 0) (by linarith))
      (hGG_int (u - 1) u (by linarith) (by linarith))
    linarith
  have hprim_cont : ∀ {f : ℝ → ℝ}, (∀ b ≥ 0, IntervalIntegrable f volume 0 b) →
      ContinuousOn (fun b : ℝ => ∫ s in (0 : ℝ)..b, f s) (Set.Ici 0) := by
    intro f hf x hx
    have hI : IntegrableOn f (Set.uIcc (0 : ℝ) (x + 1)) volume := by
      rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) ≤ x + 1)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) ≤ x + 1)).mp
        (hf (x + 1) (by linarith [Set.mem_Ici.mp hx]))
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := x + 1) hI
    rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) ≤ x + 1)] at hprim
    have hsub : Set.Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, by show x < x + 1; linarith, fun y ⟨hy1, hy2⟩ => ⟨hy2, le_of_lt hy1⟩⟩
    exact (hprim x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hsub
  have hΦ_cont : ContinuousOn Φ (Set.Ici 1) := by
    have hI1 := hprim_cont (fun b hb => hgg_int 0 b (le_refl 0) hb)
    have hI2 := hprim_cont (fun b hb => hGG_int 0 b (le_refl 0) hb)
    have hI2_sh : ContinuousOn (fun u => ∫ s in (0 : ℝ)..(u - 1), renewalG1 s * renewalG1 (s + t)) (Set.Ici 1) :=
      hI2.comp (continuous_id.sub continuous_const).continuousOn
        (fun u hu => by show (0 : ℝ) ≤ u - 1; linarith [Set.mem_Ici.mp hu])
    have hsub1 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) → ContinuousOn f (Set.Ici 1) :=
      fun hf => hf.mono (fun u hu => le_trans (by norm_num : (0 : ℝ) ≤ 1) hu)
    exact (((hsub1 hI1).add ((hsub1 hI2).sub hI2_sh)).sub (hsub1 hGG_cont)).congr
      (fun u hu => hΦ_split u hu)
  have hΦ_deriv : ∀ x ∈ interior (Set.Ici (1 : ℝ)), HasDerivAt Φ 0 x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : (1 : ℝ) < x := hx
    have hxm1_pos : 0 < x - 1 := by linarith
    have hxt1 : (1 : ℝ) < x + t := by linarith
    have hcont_g : ContinuousOn renewalG (Set.Ioi 1) :=
      (renewalR_continuousOn_Ici_one.mono Set.Ioi_subset_Ici_self).sub continuousOn_const
    have hcont_gt : ContinuousOn (fun z => renewalG (z + t)) (Set.Ioi 1) :=
      hcont_g.comp (continuous_id.add continuous_const).continuousOn
        (fun z hz => by show (1 : ℝ) < z + t; linarith [Set.mem_Ioi.mp hz])
    have hcont_gg : ContinuousOn (fun z => renewalG z * renewalG (z + t)) (Set.Ioi 1) :=
      hcont_g.mul hcont_gt
    have hsmaf : ∀ {f : ℝ → ℝ} {s : Set ℝ} {y : ℝ}, IsOpen s → ContinuousOn f s → y ∈ s →
        StronglyMeasurableAtFilter f (nhds y) volume :=
      fun {_ s _} hs hf hy => ⟨s, hs.mem_nhds hy, hf.aestronglyMeasurable hs.measurableSet⟩
    have hd_gg : HasDerivAt (fun u : ℝ => ∫ z in (0 : ℝ)..u, renewalG z * renewalG (z + t))
        (renewalG x * renewalG (x + t)) x :=
      intervalIntegral.integral_hasDerivAt_right (hgg_int 0 x (le_refl 0) (by linarith))
        (hsmaf isOpen_Ioi hcont_gg hx1)
        (hcont_gg.continuousAt (Ioi_mem_nhds hx1))
    have hd_GG1 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, renewalG1 s * renewalG1 (s + t))
        (renewalG1 x * renewalG1 (x + t)) x :=
      intervalIntegral.integral_hasDerivAt_right (hGG_int 0 x (le_refl 0) (by linarith))
        (hsmaf isOpen_Ioi (hGG_cont.mono Set.Ioi_subset_Ici_self) (by linarith : (0 : ℝ) < x))
        (hGG_cont.continuousAt (Ici_mem_nhds (by linarith : (0 : ℝ) < x)))
    have hd_GG2b : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, renewalG1 s * renewalG1 (s + t))
        (renewalG1 (x - 1) * renewalG1 (x - 1 + t)) (x - 1) :=
      intervalIntegral.integral_hasDerivAt_right (hGG_int 0 (x - 1) (le_refl 0) (le_of_lt hxm1_pos))
        (hsmaf isOpen_Ioi (hGG_cont.mono Set.Ioi_subset_Ici_self) hxm1_pos)
        (hGG_cont.continuousAt (Ici_mem_nhds hxm1_pos))
    have hsh1 : HasDerivAt (fun u : ℝ => u - 1) 1 x := by
      have h := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
      convert h using 1; ring
    have hd_GG2 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..(u - 1), renewalG1 s * renewalG1 (s + t))
        (renewalG1 (x - 1) * renewalG1 (x - 1 + t)) x := by
      simpa [Function.comp_def] using hd_GG2b.comp x hsh1
    have hd_G1 : HasDerivAt renewalG1 (renewalG x) x :=
      intervalIntegral.integral_hasDerivAt_right (renewalG_intervalIntegrable (le_refl 0) (by linarith))
        (hsmaf isOpen_Ioi hcont_g hx1)
        (hcont_g.continuousAt (Ioi_mem_nhds hx1))
    have hd_G1tb : HasDerivAt renewalG1 (renewalG (x + t)) (x + t) :=
      intervalIntegral.integral_hasDerivAt_right (renewalG_intervalIntegrable (le_refl 0) (by linarith))
        (hsmaf isOpen_Ioi hcont_g hxt1)
        (hcont_g.continuousAt (Ioi_mem_nhds hxt1))
    have hsh_t : HasDerivAt (fun u : ℝ => u + t) 1 x := by
      have h := (hasDerivAt_id' x).add (hasDerivAt_const x t)
      convert h using 1; ring
    have hd_G1t : HasDerivAt (fun u : ℝ => renewalG1 (u + t)) (renewalG (x + t)) x := by
      simpa [Function.comp_def] using hd_G1tb.comp x hsh_t
    have hcomb := (hd_gg.add (hd_GG1.sub hd_GG2)).sub (hd_G1.mul hd_G1t)
    have hΦeq : Φ =ᶠ[nhds x] fun u =>
        (∫ z in (0 : ℝ)..u, renewalG z * renewalG (z + t)) +
        ((∫ s in (0 : ℝ)..u, renewalG1 s * renewalG1 (s + t)) -
          ∫ s in (0 : ℝ)..(u - 1), renewalG1 s * renewalG1 (s + t)) -
        renewalG1 u * renewalG1 (u + t) := by
      filter_upwards [Ioi_mem_nhds hx1] with u hu
      exact hΦ_split u (le_of_lt hu)
    have hfinal := hcomb.congr_of_eventuallyEq hΦeq
    have hd1 : renewalG1 (x - 1) = renewalG1 x - renewalG x := by
      linarith [renewalG1_diff (le_of_lt hx1)]
    have hd2 : renewalG1 (x - 1 + t) = renewalG1 (x + t) - renewalG (x + t) := by
      have hdiff2 := renewalG1_diff (le_of_lt hxt1)
      rw [show x + t - 1 = x - 1 + t by ring] at hdiff2
      linarith
    convert hfinal using 1
    rw [hd1, hd2]
    ring
  have hconst : Φ M = Φ 1 := by
    rcases eq_or_lt_of_le hM with rfl | hMgt
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ => 0) hMgt
        (hΦ_cont.mono (fun x hx => hx.1))
        (fun x hx => hΦ_deriv x (by rw [interior_Ici]; exact hx.1))
      have hne : M - 1 ≠ 0 := by linarith
      have h0 : (Φ M - Φ 1) / (M - 1) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      linarith [h0.resolve_right hne]
  simpa [Φ, sub_self] using hconst

/-- Exact evaluation of `renewalA t` via the conserved value at `M = 1` for every `t ≥ 0`. -/
theorem renewalA_eq_conserved_at_one {t : ℝ} (ht : 0 ≤ t) :
    renewalA t =
      (∫ z in (0 : ℝ)..1, renewalG z * renewalG (z + t)) +
      (∫ s in (0 : ℝ)..1, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 1 * renewalG1 (1 + t) := by
  have h1 : Tendsto (fun M : ℝ => ∫ z in (0 : ℝ)..M, renewalG z * renewalG (z + t))
      atTop (nhds (renewalA t)) := by
    have hI := (integrableOn_Ici_iff_integrableOn_Ioi).mp (renewalG_mul_shift_integrableOn_Ici ht)
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hI tendsto_id
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi] at hlim
  have h2 : Tendsto (fun M : ℝ => renewalG1 M * renewalG1 (M + t))
      atTop (nhds ((-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)))) :=
    renewalG1_tendsto_neg_third.mul
      (renewalG1_tendsto_neg_third.comp (tendsto_id.atTop_add tendsto_const_nhds))
  have h3 : Tendsto (fun M : ℝ => ∫ s in (M - 1)..M, renewalG1 s * renewalG1 (s + t))
      atTop (nhds ((-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)))) := by
    rw [Metric.tendsto_atTop] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 (ε / 2) (by linarith)
    refine ⟨max (N + 1) 1, fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hMN : N + 1 ≤ M := le_trans (le_max_left _ _) hM
    have hGG_cont : ContinuousOn (fun s : ℝ => renewalG1 s * renewalG1 (s + t)) (Set.Ici 0) :=
      renewalG1_continuousOn_Ici.mul
        (renewalG1_continuousOn_Ici.comp (continuous_id.add continuous_const).continuousOn
          (fun s hs => by show (0 : ℝ) ≤ s + t; linarith [Set.mem_Ici.mp hs]))
    have hint : IntervalIntegrable (fun s : ℝ => renewalG1 s * renewalG1 (s + t)) volume (M - 1) M :=
      (hGG_cont.mono (fun s hs => by
        rw [Set.uIcc_of_le (by linarith : M - 1 ≤ M)] at hs
        show (0 : ℝ) ≤ s; linarith [hs.1])).intervalIntegrable
    rw [Real.dist_eq]
    have hsub : (∫ s in (M - 1)..M, renewalG1 s * renewalG1 (s + t)) -
        (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)) =
        ∫ s in (M - 1)..M, (renewalG1 s * renewalG1 (s + t) - (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ))) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
      simp
    rw [hsub]
    have hle : |∫ s in (M - 1)..M, (renewalG1 s * renewalG1 (s + t) - (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)))| ≤
        ∫ s in (M - 1)..M, (ε / 2) := by
      calc |∫ s in (M - 1)..M, (renewalG1 s * renewalG1 (s + t) - (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)))|
          = ‖∫ s in (M - 1)..M, (renewalG1 s * renewalG1 (s + t) - (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ)))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (M - 1)..M, ‖renewalG1 s * renewalG1 (s + t) - (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ s in (M - 1)..M, (ε / 2) := by
            apply intervalIntegral.integral_mono_on (by linarith) (hint.sub intervalIntegrable_const).norm
              intervalIntegrable_const
            intro s hs
            have hsN : N ≤ s := by linarith [hs.1]
            have hdist := hN s hsN
            rw [Real.dist_eq] at hdist
            rw [Real.norm_eq_abs]
            exact le_of_lt hdist
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at hle
    linarith
  have hsum : Tendsto (fun M : ℝ =>
      (∫ z in (0 : ℝ)..M, renewalG z * renewalG (z + t)) +
      (∫ s in (M - 1)..M, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 M * renewalG1 (M + t)) atTop (nhds (renewalA t)) := by
    have h := (h1.add h3).sub h2
    convert h using 1; ring
  have hev : (fun M : ℝ =>
      (∫ z in (0 : ℝ)..M, renewalG z * renewalG (z + t)) +
      (∫ s in (M - 1)..M, renewalG1 s * renewalG1 (s + t)) -
      renewalG1 M * renewalG1 (M + t)) =ᶠ[atTop]
      (fun _ =>
        (∫ z in (0 : ℝ)..1, renewalG z * renewalG (z + t)) +
        (∫ s in (0 : ℝ)..1, renewalG1 s * renewalG1 (s + t)) -
        renewalG1 1 * renewalG1 (1 + t)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
    exact renewalG_conserved_polarized ht hM
  exact tendsto_nhds_unique (hsum.congr' hev) tendsto_const_nhds

/-- **Exact Closed Form of `renewalA` on `[0, 1]`** (Paper 78 Lemma 2.4(b)):
`A(t) = exp(t) - 2 t - 2/3` for all `t ∈ [0, 1]`. -/
theorem renewalA_eq_on_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    renewalA t = Real.exp t - 2 * t - 2 / 3 := by
  rw [renewalA_eq_conserved_at_one ht0]
  let g0 : ℝ → ℝ := fun x => Real.exp x - 2
  let G0 : ℝ → ℝ := fun x => Real.exp x - 1 - 2 * x
  let D : ℝ → ℝ := fun s =>
    (-(g0 s * (s + t)) + G0 s * (1 - s - t)) * Real.exp (s + t - 1)
  let I1 : ℝ → ℝ := fun s => g0 s * g0 (s + t) + G0 s * G0 (s + t)
  have hcomb : (∫ z in (0 : ℝ)..1, renewalG z * renewalG (z + t)) +
      (∫ s in (0 : ℝ)..1, renewalG1 s * renewalG1 (s + t)) =
      (∫ s in (0 : ℝ)..1, I1 s) + (∫ s in (1 - t)..1, D s) := by
    have hint_g : IntervalIntegrable (fun s => renewalG s * renewalG (s + t)) volume 0 1 := by
      have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Ici 0 := by
        rw [Set.uIoc_of_le (by norm_num)]; intro x hx; exact le_of_lt hx.1
      rw [intervalIntegrable_iff]
      exact (renewalG_mul_shift_integrableOn_Ici ht0).mono_set hsub
    have hGG_cont : ContinuousOn (fun s : ℝ => renewalG1 s * renewalG1 (s + t)) (Set.Ici 0) :=
      renewalG1_continuousOn_Ici.mul
        (renewalG1_continuousOn_Ici.comp (continuous_id.add continuous_const).continuousOn
          (fun s hs => by show (0 : ℝ) ≤ s + t; linarith [Set.mem_Ici.mp hs]))
    have hint_G : IntervalIntegrable (fun s => renewalG1 s * renewalG1 (s + t)) volume 0 1 :=
      (hGG_cont.mono (fun s hs => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; exact hs.1)).intervalIntegrable
    rw [← intervalIntegral.integral_add hint_g hint_G]
    have h1 : IntervalIntegrable (fun s => renewalG s * renewalG (s + t) + renewalG1 s * renewalG1 (s + t)) volume 0 (1 - t) :=
      (hint_g.add hint_G).mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have h2 : IntervalIntegrable (fun s => renewalG s * renewalG (s + t) + renewalG1 s * renewalG1 (s + t)) volume (1 - t) 1 :=
      (hint_g.add hint_G).mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hI1_int : ∀ a b : ℝ, IntervalIntegrable I1 volume a b :=
      fun a b => (by fun_prop : Continuous I1).intervalIntegrable a b
    have hD_int : ∀ a b : ℝ, IntervalIntegrable D volume a b :=
      fun a b => (by fun_prop : Continuous D).intervalIntegrable a b
    have hleft : ∫ s in (0 : ℝ)..(1 - t), (renewalG s * renewalG (s + t) + renewalG1 s * renewalG1 (s + t)) =
        ∫ s in (0 : ℝ)..(1 - t), I1 s := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 ∧ s ≠ 1 - t := by
        have h1' : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
        have h2' : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (1 - t : ℝ) := by rw [MeasureTheory.ae_iff]; simp
        filter_upwards [h1', h2'] with s hs1 hs2; exact ⟨hs1, hs2⟩
      filter_upwards [hne1] with s hs hmem
      rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ 1 - t)] at hmem
      have hs0 : 0 ≤ s := le_of_lt hmem.1
      have hst1 : s + t < 1 := lt_of_le_of_ne (by linarith [hmem.2]) (by intro h; exact hs.2 (by linarith))
      have hs1 : s < 1 := by linarith
      simp only [I1, g0, G0, renewalG, renewalR_on_Ico_zero_one hs0 hs1,
        renewalR_on_Ico_zero_one (by linarith : 0 ≤ s + t) hst1,
        renewalG1_eq_on_Icc_zero_one hs0 (le_of_lt hs1),
        renewalG1_eq_on_Icc_zero_one (by linarith : 0 ≤ s + t) (le_of_lt hst1)]
    have hright : ∫ s in (1 - t)..1, (renewalG s * renewalG (s + t) + renewalG1 s * renewalG1 (s + t)) =
        ∫ s in (1 - t)..1, (I1 s + D s) := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne1] with s hs hmem
      rw [Set.uIoc_of_le (by linarith : 1 - t ≤ 1)] at hmem
      have hs0 : 0 ≤ s := by linarith [hmem.1]
      have hs1 : s < 1 := lt_of_le_of_ne hmem.2 hs
      have hst1 : 1 ≤ s + t := by linarith [hmem.1]
      have hst2 : s + t ≤ 2 := by linarith [hmem.2]
      simp only [I1, D, g0, G0, renewalG, renewalR_on_Ico_zero_one hs0 hs1,
        renewalR_on_Icc_one_two hst1 hst2,
        renewalG1_eq_on_Icc_zero_one hs0 (le_of_lt hs1),
        renewalG1_eq_on_Icc_one_two hst1 hst2]
      ring
    rw [hleft, hright, intervalIntegral.integral_add (hI1_int (1 - t) 1) (hD_int (1 - t) 1),
      ← add_assoc, intervalIntegral.integral_add_adjacent_intervals (hI1_int 0 (1 - t)) (hI1_int (1 - t) 1)]
  rw [hcomb]
  -- Evaluate `∫_0^1 I1` via exact antiderivative `F1`
  let F1 : ℝ → ℝ := fun s =>
    Real.exp t * Real.exp (2 * s) +
    (-1 - 2 * t - 2 * s) * Real.exp s +
    (-1 - 2 * s) * Real.exp t * Real.exp s +
    (5 + 2 * t) * s + (2 + 2 * t) * s ^ 2 + (4 / 3 : ℝ) * s ^ 3
  have hF1_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F1 (I1 s) s := by
    intro s _
    have hd_e2s : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      have h := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)
      simpa [Function.comp_def, mul_comm] using h
    have hd1 := hd_e2s.const_mul (Real.exp t)
    have hd2a : HasDerivAt (fun u : ℝ => -1 - 2 * t - 2 * u) (-2) s := by
      have h := (hasDerivAt_const s (-1 - 2 * t)).sub ((hasDerivAt_id' s).const_mul 2)
      convert h using 1; ring
    have hd2 := hd2a.mul (Real.hasDerivAt_exp s)
    have hd3a : HasDerivAt (fun u : ℝ => (-1 - 2 * u) * Real.exp t) (-2 * Real.exp t) s := by
      have h := ((hasDerivAt_const s (-1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).mul_const (Real.exp t)
      convert h using 1; ring
    have hd3 := hd3a.mul (Real.hasDerivAt_exp s)
    have hd4 := (hasDerivAt_id' s).const_mul (5 + 2 * t)
    have hd5 := (hasDerivAt_pow 2 s).const_mul (2 + 2 * t)
    have hd6 := (hasDerivAt_pow 3 s).const_mul (4 / 3 : ℝ)
    have h := ((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6
    convert h using 1
    simp only [I1, g0, G0]
    have hest : Real.exp (s + t) = Real.exp s * Real.exp t := Real.exp_add s t
    have he2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [show 2 * s = s + s by ring, Real.exp_add]
    rw [hest, he2s]
    ring
  have hInt1 : ∫ s in (0 : ℝ)..1, I1 s = F1 1 - F1 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv
      ((by fun_prop : Continuous I1).intervalIntegrable 0 1)
  -- Evaluate `∫_{1-t}^1 D` via exact antiderivative `FD`
  let FD : ℝ → ℝ := fun s =>
    Real.exp (t - 1) * ((1 - t - s) * Real.exp (2 * s) +
      (2 + t + (-3 + 2 * t) * s + 2 * s ^ 2) * Real.exp s)
  have hFD_deriv : ∀ s ∈ Set.uIcc (1 - t) 1, HasDerivAt FD (D s) s := by
    intro s _
    have hd_e2s : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      have h := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)
      simpa [Function.comp_def, mul_comm] using h
    have hd_lin : HasDerivAt (fun u : ℝ => 1 - t - u) (-1) s := by
      have h := (hasDerivAt_const s (1 - t)).sub (hasDerivAt_id' s)
      convert h using 1; ring
    have hd_p1 := hd_lin.mul hd_e2s
    have hd_quad : HasDerivAt (fun u : ℝ => 2 + t + (-3 + 2 * t) * u + 2 * u ^ 2)
        ((-3 + 2 * t) + 4 * s) s := by
      have h := ((hasDerivAt_const s (2 + t)).add ((hasDerivAt_id' s).const_mul (-3 + 2 * t))).add
        ((hasDerivAt_pow 2 s).const_mul 2)
      convert h using 1; simp; ring
    have hd_p2 := hd_quad.mul (Real.hasDerivAt_exp s)
    have h := (hd_p1.add hd_p2).const_mul (Real.exp (t - 1))
    convert h using 1
    simp only [D, g0, G0]
    have hest1 : Real.exp (s + t - 1) = Real.exp (t - 1) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have he2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [show 2 * s = s + s by ring, Real.exp_add]
    rw [hest1, he2s]
    ring
  have hIntD : ∫ s in (1 - t)..1, D s = FD 1 - FD (1 - t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFD_deriv
      ((by fun_prop : Continuous D).intervalIntegrable (1 - t) 1)
  rw [hInt1, hIntD, renewalG1_eq_on_Icc_zero_one (by norm_num) (le_refl 1),
    renewalG1_eq_on_Icc_one_two (by linarith) (by linarith)]
  simp only [F1, FD, mul_zero, Real.exp_zero]
  have he2 : Real.exp (2 * (1 : ℝ)) = Real.exp 1 * Real.exp 1 := by
    rw [show 2 * (1 : ℝ) = 1 + 1 by ring, Real.exp_add]
  have he1t : Real.exp (1 + t) = Real.exp 1 * Real.exp t := Real.exp_add 1 t
  have he1t_sub : Real.exp (1 + t - 1) = Real.exp t := by congr 1; ring
  have hetm1_e2 : Real.exp (t - 1) * (Real.exp 1 * Real.exp 1) = Real.exp t * Real.exp 1 := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hetm1_e1 : Real.exp (t - 1) * Real.exp 1 = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hetm1_e1mt : Real.exp (t - 1) * Real.exp (1 - t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [he2, he1t, he1t_sub]
  -- Distribute `exp (t - 1)` in `FD 1` and `FD (1 - t)`
  have hFD1 : Real.exp (t - 1) * ((1 - t - 1) * (Real.exp 1 * Real.exp 1) +
      (2 + t + (-3 + 2 * t) * 1 + 2 * 1 ^ 2) * Real.exp 1) =
      -t * (Real.exp t * Real.exp 1) + (1 + 3 * t) * Real.exp t := by
    calc Real.exp (t - 1) * ((1 - t - 1) * (Real.exp 1 * Real.exp 1) +
          (2 + t + (-3 + 2 * t) * 1 + 2 * 1 ^ 2) * Real.exp 1)
        = (1 - t - 1) * (Real.exp (t - 1) * (Real.exp 1 * Real.exp 1)) +
          (2 + t + (-3 + 2 * t) * 1 + 2 * 1 ^ 2) * (Real.exp (t - 1) * Real.exp 1) := by ring
      _ = -t * (Real.exp t * Real.exp 1) + (1 + 3 * t) * Real.exp t := by
          rw [hetm1_e2, hetm1_e1]; ring
  have hFD1mt : Real.exp (t - 1) * ((1 - t - (1 - t)) * Real.exp (2 * (1 - t)) +
      (2 + t + (-3 + 2 * t) * (1 - t) + 2 * (1 - t) ^ 2) * Real.exp (1 - t)) =
      2 + t + (-3 + 2 * t) * (1 - t) + 2 * (1 - t) ^ 2 := by
    have h0 : 1 - t - (1 - t) = 0 := by ring
    rw [h0, zero_mul, zero_add]
    calc Real.exp (t - 1) * ((2 + t + (-3 + 2 * t) * (1 - t) + 2 * (1 - t) ^ 2) * Real.exp (1 - t))
        = (2 + t + (-3 + 2 * t) * (1 - t) + 2 * (1 - t) ^ 2) * (Real.exp (t - 1) * Real.exp (1 - t)) := by ring
      _ = 2 + t + (-3 + 2 * t) * (1 - t) + 2 * (1 - t) ^ 2 := by rw [hetm1_e1mt, mul_one]
  rw [hFD1, hFD1mt]
  ring

lemma renewalA_zero : renewalA 0 = 1 / 3 := by
  rw [renewalA_eq_on_Icc (le_refl 0) (by norm_num), Real.exp_zero]
  norm_num

private lemma renewalG_sq_shift_Ici {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun z : ℝ => (renewalG (z + t)) ^ 2) (Set.Ici (0 : ℝ)) volume ∧
    (∫ z in Set.Ici (0 : ℝ), (renewalG (z + t)) ^ 2) ≤ 1 / 3 := by
  have h0 : ∫ z in Set.Ici (0 : ℝ), (renewalG z) ^ 2 = 1 / 3 := by
    have h := renewalA_zero; unfold renewalA at h; simpa [sq] using h
  have hsub : Set.Ici t ⊆ Set.Ici (0 : ℝ) := fun x hx => le_trans ht hx
  have hI_t : IntegrableOn (fun u : ℝ => (renewalG u) ^ 2) (Set.Ici t) volume :=
    renewalG_sq_integrableOn_Ici.mono_set hsub
  have hind_eq : Set.indicator (Set.Ici (0 : ℝ)) (fun z : ℝ => (renewalG (z + t)) ^ 2) =
      fun z => Set.indicator (Set.Ici t) (fun u : ℝ => (renewalG u) ^ 2) (z + t) := by
    ext z
    have hiff : (0 : ℝ) ≤ z ↔ t ≤ z + t := by constructor <;> intro h <;> linarith
    by_cases hz : (0 : ℝ) ≤ z
    · simp [show z ∈ Set.Ici (0 : ℝ) from hz, show z + t ∈ Set.Ici t from hiff.mp hz]
    · simp [show z ∉ Set.Ici (0 : ℝ) from hz, show z + t ∉ Set.Ici t from fun h => hz (hiff.mpr h)]
  have hint : IntegrableOn (fun z : ℝ => (renewalG (z + t)) ^ 2) (Set.Ici (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici, hind_eq]
    exact ((integrable_indicator_iff measurableSet_Ici).mpr hI_t).comp_add_right t
  have hval : ∫ z in Set.Ici (0 : ℝ), (renewalG (z + t)) ^ 2 =
      ∫ u in Set.Ici t, (renewalG u) ^ 2 := by
    rw [← integral_indicator measurableSet_Ici, hind_eq,
      MeasureTheory.integral_add_right_eq_self (Set.indicator (Set.Ici t) (fun u => (renewalG u) ^ 2)) t,
      integral_indicator measurableSet_Ici]
  refine ⟨hint, ?_⟩
  rw [hval, ← h0]
  exact MeasureTheory.setIntegral_mono_set renewalG_sq_integrableOn_Ici
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hsub)

lemma renewalA_le_third {t : ℝ} (ht : 0 ≤ t) : renewalA t ≤ 1 / 3 := by
  have h0 : ∫ z in Set.Ici (0 : ℝ), (renewalG z) ^ 2 = 1 / 3 := by
    have h := renewalA_zero
    unfold renewalA at h
    simpa [sq] using h
  have ⟨hshift_int, hshift_le⟩ := renewalG_sq_shift_Ici ht
  have h2 : 2 * renewalA t ≤
      (∫ z in Set.Ici (0 : ℝ), (renewalG z) ^ 2) + (∫ z in Set.Ici (0 : ℝ), (renewalG (z + t)) ^ 2) := by
    unfold renewalA
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add renewalG_sq_integrableOn_Ici hshift_int]
    refine MeasureTheory.setIntegral_mono_on
      ((renewalG_mul_shift_integrableOn_Ici ht).const_mul 2)
      (renewalG_sq_integrableOn_Ici.add hshift_int) measurableSet_Ici ?_
    intro z _
    nlinarith [sq_nonneg (renewalG z - renewalG (z + t))]
  linarith

/-- **Paper 78 Lemma 4.1(b) (Elementary Weight Identity for All `s ≥ 0`)**:
- `renewalH s = 8 / 3` for `0 ≤ s < 1`,
- `renewalH s ≥ 2 * s + 2 / 3 ≥ 8 / 3` for `s ≥ 1`. -/
theorem renewalH_eq_eight_thirds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    renewalH s = 8 / 3 := by
  unfold renewalH
  rw [renewalG1_eq_on_Icc_zero_one hs0 (le_of_lt hs1),
    renewalA_eq_on_Icc hs0 (le_of_lt hs1),
    show renewalG s = Real.exp s - 2 from by simp [renewalG, renewalR_on_Ico_zero_one hs0 hs1]]
  ring

theorem renewalH_ge_eight_thirds {s : ℝ} (hs0 : 0 ≤ s) : 8 / 3 ≤ renewalH s := by
  by_cases hs1 : s < 1
  · rw [renewalH_eq_eight_thirds hs0 hs1]
  · push Not at hs1
    unfold renewalH
    have hdiff := renewalG1_diff hs1
    have hg1 := renewalG1_ge_neg_half hs0
    have hg2 := renewalG1_ge_neg_half (by linarith : (0 : ℝ) ≤ s - 1)
    have hA := renewalA_le_third hs0
    linarith

lemma renewalA_abs_le_third {t : ℝ} (ht : 0 ≤ t) : |renewalA t| ≤ 1 / 3 := by
  rw [abs_le]
  have h0 : ∫ z in Set.Ici (0 : ℝ), (renewalG z) ^ 2 = 1 / 3 := by
    have h := renewalA_zero; unfold renewalA at h; simpa [sq] using h
  have ⟨hshift_int, hshift_le⟩ := renewalG_sq_shift_Ici ht
  refine ⟨?_, renewalA_le_third ht⟩
  have h2 : -(2 * renewalA t) ≤
      (∫ z in Set.Ici (0 : ℝ), (renewalG z) ^ 2) + (∫ z in Set.Ici (0 : ℝ), (renewalG (z + t)) ^ 2) := by
    unfold renewalA
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg,
      ← MeasureTheory.integral_add renewalG_sq_integrableOn_Ici hshift_int]
    refine MeasureTheory.setIntegral_mono_on
      ((renewalG_mul_shift_integrableOn_Ici ht).const_mul 2).neg
      (renewalG_sq_integrableOn_Ici.add hshift_int) measurableSet_Ici ?_
    intro z _
    nlinarith [sq_nonneg (renewalG z + renewalG (z + t))]
  linarith

/-! ## Section 3: `L^2` Product Integrability, Cauchy-Schwarz, and Convolution Continuity -/

lemma integrable_mul_of_sq_integrable {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume) :
    Integrable (fun x => f x * g x) volume := by
  refine ((hf2.add hg2).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  have h1 : |f x * g x| ≤ ((f x) ^ 2 + (g x) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  exact h1

lemma abs_integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume) :
    |∫ x, f x * g x| ≤ Real.sqrt (∫ x, (f x) ^ 2) * Real.sqrt (∫ x, (g x) ^ 2) := by
  set A : ℝ := ∫ x, (f x) ^ 2
  set B : ℝ := ∫ x, (g x) ^ 2
  set C : ℝ := ∫ x, f x * g x
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := by
    intro t
    have hint : Integrable (fun x => (f x * t + g x) ^ 2) volume := by
      have heq : (fun x => (f x * t + g x) ^ 2) =
          fun x => (t ^ 2) * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := by
        ext x; ring
      rw [heq]
      exact ((hf2.const_mul _).add ((integrable_mul_of_sq_integrable hf hg hf2 hg2).const_mul _)).add hg2
    have hnn : 0 ≤ ∫ x, (f x * t + g x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have hexp : ∫ x, (f x * t + g x) ^ 2 = A * t ^ 2 + 2 * C * t + B := by
      have heq : (fun x => (f x * t + g x) ^ 2) =
          fun x => (t ^ 2) * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := by
        ext x; ring
      have hfg := integrable_mul_of_sq_integrable hf hg hf2 hg2
      have hstep1 : ∫ x, (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2 =
          (∫ x, t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + ∫ x, (g x) ^ 2 :=
        integral_add ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2
      have hstep2 : ∫ x, t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) =
          (∫ x, t ^ 2 * (f x) ^ 2) + ∫ x, 2 * t * (f x * g x) :=
        integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
      rw [heq, hstep1, hstep2, integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      have hCne : C ≠ 0 := by intro h0; rw [h0, hA0] at hgt; norm_num at hgt
      have := hquad (-(B + 1) / (2 * C))
      rw [hA0, zero_mul, zero_add] at this
      have hsimp : 2 * C * (-(B + 1) / (2 * C)) + B = -1 := by field_simp [hCne]; ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (-C / A)
      have hsimp : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
        field_simp [ne_of_gt hApos]; ring
      rw [hsimp] at this
      have := (div_nonneg_iff.mp this).resolve_right (fun h => by linarith)
      linarith
  have hsq : |C| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact hC2
  nlinarith [abs_nonneg C, mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

/-- Convolution of two `L^1 ∩ L^2` functions on `ℝ` is continuous everywhere. -/
theorem continuous_convolution_of_sq_integrable {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume) :
    Continuous (fun x : ℝ => ∫ y, f y * g (x - y)) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set M : ℝ := Real.sqrt (∫ y, (f y) ^ 2) + 1
  have hM : 0 < M := by positivity
  have hL1 : 0 < (∫ y, |f y|) + 1 := by
    have : 0 ≤ ∫ y, |f y| := integral_nonneg (fun _ => abs_nonneg _)
    linarith
  have hg_memLp : MemLp g (ENNReal.ofReal (2 : ℝ)) volume := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg2
  set η : ℝ := (ε / (4 * M)) ^ 2
  have hη : 0 < η := by positivity
  obtain ⟨gc, hgc_supp, hgc_dist, hgc_cont, hgc_memLp⟩ :=
    hg_memLp.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hη
  have hgc_int : Integrable gc volume := hgc_cont.integrable_of_hasCompactSupport hgc_supp
  have hgc_sq : Integrable (fun y => (gc y) ^ 2) volume := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2] at hgc_memLp
    exact (memLp_two_iff_integrable_sq hgc_memLp.aestronglyMeasurable).mp hgc_memLp
  have hdiff_sq : Integrable (fun y => (g y - gc y) ^ 2) volume := by
    have hmem : MemLp (g - gc) 2 volume := by
      have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [← h2]
      exact hg_memLp.sub hgc_memLp
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hdiff_bound : Real.sqrt (∫ y, (g y - gc y) ^ 2) ≤ ε / (4 * M) := by
    have hrew : (∫ y, (g y - gc y) ^ 2) = ∫ y, ‖g y - gc y‖ ^ (2 : ℝ) := by
      congr 1; ext y; rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrew]
    calc Real.sqrt (∫ y, ‖g y - gc y‖ ^ (2 : ℝ))
        ≤ Real.sqrt η := Real.sqrt_le_sqrt hgc_dist
      _ = ε / (4 * M) := Real.sqrt_sq (by positivity)
  have huc : UniformContinuous gc := hgc_supp.uniformContinuous_of_continuous hgc_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hgc_uc⟩ := huc (ε / (2 * ((∫ y, |f y|) + 1))) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have happrox : ∀ a : ℝ, |(∫ y, f y * g (a - y)) - (∫ y, f y * gc (a - y))| ≤ ε / 4 := by
    intro a
    have hg_tr : Integrable (fun y => g (a - y)) volume := hg.comp_sub_left a
    have hg2_tr : Integrable (fun y => (g (a - y)) ^ 2) volume := hg2.comp_sub_left a
    have hgc_tr : Integrable (fun y => gc (a - y)) volume := hgc_int.comp_sub_left a
    have hgc2_tr : Integrable (fun y => (gc (a - y)) ^ 2) volume := hgc_sq.comp_sub_left a
    have hfg : Integrable (fun y => f y * g (a - y)) volume :=
      integrable_mul_of_sq_integrable hf hg_tr hf2 hg2_tr
    have hfgc : Integrable (fun y => f y * gc (a - y)) volume :=
      integrable_mul_of_sq_integrable hf hgc_tr hf2 hgc2_tr
    rw [← integral_sub hfg hfgc]
    have hfactor : (fun y => f y * g (a - y) - f y * gc (a - y)) =
        fun y => f y * (g (a - y) - gc (a - y)) := by ext y; ring
    rw [hfactor]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hf (hg_tr.sub hgc_tr) hf2
      (hdiff_sq.comp_sub_left a)
    simp only [Pi.sub_apply] at hcs
    have hshift : ∫ y, (g (a - y) - gc (a - y)) ^ 2 = ∫ y, (g y - gc y) ^ 2 :=
      MeasureTheory.integral_sub_left_eq_self (fun y => (g y - gc y) ^ 2) volume a
    rw [hshift] at hcs
    have hMle : Real.sqrt (∫ y, (f y) ^ 2) ≤ M := by dsimp [M]; linarith
    have hsq_nn : 0 ≤ Real.sqrt (∫ y, (g y - gc y) ^ 2) := Real.sqrt_nonneg _
    calc |∫ y, f y * (g (a - y) - gc (a - y))|
        ≤ Real.sqrt (∫ y, (f y) ^ 2) * Real.sqrt (∫ y, (g y - gc y) ^ 2) := hcs
      _ ≤ M * (ε / (4 * M)) := mul_le_mul hMle hdiff_bound hsq_nn (le_of_lt hM)
      _ = ε / 4 := by field_simp [ne_of_gt hM]
  have hmid : |(∫ y, f y * gc (x - y)) - (∫ y, f y * gc (x₀ - y))| < ε / 2 := by
    have hfgc1 : Integrable (fun y => f y * gc (x - y)) volume :=
      integrable_mul_of_sq_integrable hf (hgc_int.comp_sub_left x) hf2 (hgc_sq.comp_sub_left x)
    have hfgc0 : Integrable (fun y => f y * gc (x₀ - y)) volume :=
      integrable_mul_of_sq_integrable hf (hgc_int.comp_sub_left x₀) hf2 (hgc_sq.comp_sub_left x₀)
    rw [← integral_sub hfgc1 hfgc0]
    have hfactor : (fun y => f y * gc (x - y) - f y * gc (x₀ - y)) =
        fun y => f y * (gc (x - y) - gc (x₀ - y)) := by ext y; ring
    rw [hfactor]
    set B : ℝ := ε / (2 * ((∫ y, |f y|) + 1))
    have hB : 0 < B := by positivity
    have hle : |∫ y, f y * (gc (x - y) - gc (x₀ - y))| ≤ ∫ y, |f y| * B := by
      calc |∫ y, f y * (gc (x - y) - gc (x₀ - y))|
          = ‖∫ y, f y * (gc (x - y) - gc (x₀ - y))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖f y * (gc (x - y) - gc (x₀ - y))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, |f y| * B := by
            apply integral_mono (hfgc1.sub hfgc0 |>.congr (Filter.Eventually.of_forall (fun y => by simp only [Pi.sub_apply]; ring)) |>.norm)
              (hf.abs.mul_const B)
            intro y
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hdist : dist (x - y) (x₀ - y) < δ := by
              rw [Real.dist_eq, show (x - y) - (x₀ - y) = x - x₀ by ring]
              rwa [Real.dist_eq] at hx
            have hgc_lt := hgc_uc hdist
            rw [Real.dist_eq] at hgc_lt
            exact le_of_lt hgc_lt
    rw [integral_mul_const] at hle
    have hlt : (∫ y, |f y|) * B < ε / 2 := by
      dsimp only [B]
      have hpos : 0 < (∫ y, |f y|) + 1 := hL1
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have htri : |(∫ y, f y * g (x - y)) - (∫ y, f y * g (x₀ - y))| ≤
      |(∫ y, f y * g (x - y)) - (∫ y, f y * gc (x - y))| +
      |(∫ y, f y * gc (x - y)) - (∫ y, f y * gc (x₀ - y))| +
      |(∫ y, f y * gc (x₀ - y)) - (∫ y, f y * g (x₀ - y))| := by
    have h1 := abs_add_le ((∫ y, f y * g (x - y)) - (∫ y, f y * gc (x - y)))
      ((∫ y, f y * gc (x - y)) - (∫ y, f y * g (x₀ - y)))
    have h2 := abs_add_le ((∫ y, f y * gc (x - y)) - (∫ y, f y * gc (x₀ - y)))
      ((∫ y, f y * gc (x₀ - y)) - (∫ y, f y * g (x₀ - y)))
    have he1 : ((∫ y, f y * g (x - y)) - (∫ y, f y * gc (x - y))) +
        ((∫ y, f y * gc (x - y)) - (∫ y, f y * g (x₀ - y))) =
        (∫ y, f y * g (x - y)) - (∫ y, f y * g (x₀ - y)) := by ring
    have he2 : ((∫ y, f y * gc (x - y)) - (∫ y, f y * gc (x₀ - y))) +
        ((∫ y, f y * gc (x₀ - y)) - (∫ y, f y * g (x₀ - y))) =
        (∫ y, f y * gc (x - y)) - (∫ y, f y * g (x₀ - y)) := by ring
    rw [he1] at h1; rw [he2] at h2; linarith
  have ha1 := happrox x
  have ha0 := happrox x₀
  rw [abs_sub_comm] at ha0
  linarith

end Erdos30
