module

public import Erdos30.RenewalAnalysis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Measure

/-!
# Paper 78 Theorem D: Sharp Universal Barrier for All WT-Triples (`Erdos30.TheoremD`)

Proves:
- `dual_quadratic_identity`: exact 6-term quadratic dual identity for any (possibly signed)
  `ρ ∈ L^1 ∩ L^2` supported on `[0, 1]` with `∫ ρ = 1` and any scale `w > 0`.
- `prop_4_2_signed_dual_bound`: Paper 78 Proposition 4.2 for finite mixtures of (possibly signed)
  windows on `[0, 1]` with compactly supported excess boundary profiles `e_i, e'_i` on `[0, T]`,
  proving `b ≥ (4/3) w - (w^2 / 2) a` and `a * b ≥ 8 / 9`.
- `theorem_D_wt_triple_lower_bound`: every WT-triple `(υ, α, β)` satisfies `α * β ≥ 8 / 9`
  and `2 * √(α * β) ≥ 4 * √2 / 3`, resolving Carter-O'Bryant-Tao Conjectures 5.2-5.3 sharply.
- `discrete_hz_cert_lower_bound`: every discrete symmetric Hou-Zhao certificate `(a, b)` satisfies
  `a * b ≥ 8 / 9` and `√(a * b) ≥ 2 * √2 / 3`.
-/

@[expose] public section

namespace Erdos30

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ## Local Finset-Sum Helpers (Zero Extra Imports) -/

lemma integrable_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.add h2).congr (Filter.Eventually.of_forall (fun x => ?_))
    simp [Finset.sum_insert ha]

lemma integral_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := integrable_finset_sum' t (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma continuous_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ## Section 1: Autocorrelation, Measurability Helpers, and `psiDual` Decomposition -/

/-- Exact autocorrelation `(ρ * ρ̃)(s) = ∫ y, ρ(y) ρ(y - s) dy`. -/
noncomputable def autocorr (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ y, ρ y * ρ (y - s)

/-- First piece of the dual witness `ψ_{w, ρ}(t) = (w/2) ρ(t)`. -/
noncomputable def psiF1 (w : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (w / 2) * ρ t

/-- Second piece of the dual witness `ψ_{w, ρ}(t) = (1/2) ∫_0^1 1_{x ≤ t} g((t - x)/w) ρ(x) dx`. -/
noncomputable def psiF2 (w : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ t then renewalG ((t - x) / w) * ρ x else 0)

/-- Third piece of the dual witness `ψ_{w, ρ}(t) = -1_{t ≤ 1} ∫_0^1 1_{t ≤ x} ρ(x) dx`. -/
noncomputable def psiF3 (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then -(∫ x in Set.Icc (0 : ℝ) 1, (if t ≤ x then ρ x else 0)) else 0

/-- Full dual witness `ψ_{w, ρ}(t) = (1/4)(μ_w * ρ)(t) - 1`. -/
noncomputable def psiDual (w : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  psiF1 w ρ t + psiF2 w ρ t + psiF3 ρ t

lemma renewalA_measurable : Measurable renewalA := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ => renewalG p.2 * renewalG (p.2 + p.1)) :=
    ((renewalG_measurable.comp measurable_snd).mul
      (renewalG_measurable.comp (measurable_snd.add measurable_fst))).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable

lemma renewalG1_measurable : Measurable renewalG1 := by
  have hcont_pos : ContinuousOn renewalG1 (Set.Ici (0 : ℝ)) := renewalG1_continuousOn_Ici
  have hcont_neg : ContinuousOn renewalG1 (Set.Iic (0 : ℝ)) := by
    have h0 : EqOn renewalG1 (fun s => -2 * s) (Set.Iic 0) := by
      intro s hs
      unfold renewalG1
      have hcongr : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) s → renewalG z = -2 := by
        have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hne] with z hz hmem
        rw [Set.uIoc_of_ge hs] at hmem
        simp [renewalG, renewalR, lt_of_le_of_ne hmem.2 hz]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact (by fun_prop : Continuous (fun s : ℝ => -2 * s)).continuousOn.congr h0
  have hcont : Continuous renewalG1 := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set ℝ) = Set.Ici (0 : ℝ) ∪ Set.Iic (0 : ℝ) := by
      ext s; simp
    rw [huniv]
    exact hcont_pos.union_of_isClosed hcont_neg isClosed_Ici isClosed_Iic
  exact hcont.measurable

lemma renewalH_measurable : Measurable renewalH := by
  unfold renewalH
  exact ((((measurable_const.mul measurable_id).add measurable_const).add
    (measurable_const.mul renewalG1_measurable)).sub renewalG_measurable).sub renewalA_measurable

lemma autocorr_even {ρ : ℝ → ℝ} (s : ℝ) : autocorr ρ (-s) = autocorr ρ s := by
  unfold autocorr
  have h := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun y : ℝ => ρ y * ρ (y - s)) s
  simpa [sub_neg_eq_add, mul_comm] using h

lemma autocorr_rev {ρ : ℝ → ℝ} (s : ℝ) :
    autocorr (fun x => ρ (1 - x)) s = autocorr ρ s := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : ℝ => ρ y * ρ (y + s)) volume (1 : ℝ)
  have hsub : ∀ y : ℝ, 1 - (y - s) = (1 - y) + s := fun y => by ring
  simp_rw [hsub]
  rw [h]
  have hev := autocorr_even (ρ := ρ) s
  unfold autocorr at hev
  simpa [sub_neg_eq_add] using hev

lemma autocorr_zero (ρ : ℝ → ℝ) : autocorr ρ 0 = ∫ y, (ρ y) ^ 2 := by
  unfold autocorr; simp [sq]

lemma autocorr_eq_shift {ρ : ℝ → ℝ} (s : ℝ) :
    autocorr ρ s = ∫ x, ρ x * ρ (x + s) := by
  rw [← autocorr_even]; unfold autocorr; simp [sub_neg_eq_add]

lemma autocorr_abs_le_energy {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume) (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume) (s : ℝ) :
    |autocorr ρ s| ≤ ∫ x, (ρ x) ^ 2 := by
  unfold autocorr
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hρ_int (hρ_int.comp_sub_right s)
    hρ_sq (hρ_sq.comp_sub_right s)
  have hsh : ∫ y, (ρ (y - s)) ^ 2 = ∫ y, (ρ y) ^ 2 :=
    MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun y => (ρ y) ^ 2) s
  rw [hsh, Real.mul_self_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hcs
  exact hcs

lemma autocorr_continuous {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume) (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume) :
    Continuous (autocorr ρ) := by
  have heq : autocorr ρ = fun s => ∫ y, ρ y * (fun u => ρ (-u)) (s - y) := by
    ext s; unfold autocorr; congr 1; ext y; simp [neg_sub]
  rw [heq]
  exact continuous_convolution_of_sq_integrable hρ_int hρ_int.comp_neg hρ_sq hρ_sq.comp_neg

lemma autocorr_pos_of_mass_one {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume)
    (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume)
    (hρ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ x = 0)
    (hρ_mass : ∫ x, ρ x = 1) :
    1 ≤ ∫ x, (ρ x) ^ 2 := by
  have h1 : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ))) volume :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have h1sq : Integrable (fun x => (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) ^ 2) volume := by
    refine h1.congr (Filter.Eventually.of_forall (fun x => ?_))
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  have hmul : ∫ x, ρ x * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x = 1 := by
    conv_rhs => rw [← hρ_mass]
    congr 1; ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, mul_zero, hρ_supp x hx]
  have h1norm : ∫ x, (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) ^ 2 = 1 := by
    have heq : (fun x => (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) ^ 2) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Icc]
    simp
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hρ_int h1 hρ_sq h1sq
  rw [hmul, h1norm, Real.sqrt_one, mul_one, abs_one] at hcs
  have hnn : 0 ≤ ∫ x, (ρ x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  nlinarith [Real.sq_sqrt hnn]

/-! ## Section 2: Universal Fubini Kernel-Autocorrelation Identity -/

/-- For any measurable `ρ ∈ L^1 ∩ L^2` supported on `[0, 1]` and any bounded measurable kernel `K`
on `[0, 1]`:
`∫ x ∈ [0,1], ∫ y ∈ [0,1], 1_{x ≤ y} K(y - x) ρ(x) ρ(y) = ∫ s ∈ (0,1), K(s) * autocorr ρ s`. -/
lemma double_integral_kernel_eq_autocorr
    {ρ K : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_int : Integrable ρ volume)
    (_hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume)
    (hρ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ x = 0)
    (hK_meas : Measurable K)
    {B : ℝ} (hB : 0 ≤ B) (hK_bdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |K s| ≤ B) :
    (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      (if x ≤ y then K (y - x) * ρ x * ρ y else 0)) =
    ∫ s in Set.Ioo (0 : ℝ) 1, K s * autocorr ρ s := by
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in Set.Icc (0 : ℝ) 1, (if x ≤ y then K (y - x) * ρ x * ρ y else 0)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, K s * ρ x * ρ (x + s) := by
    intro x hx
    have h1 : (∫ y in Set.Icc (0 : ℝ) 1, (if x ≤ y then K (y - x) * ρ x * ρ y else 0)) =
        ∫ y, (if x ≤ y then K (y - x) * ρ x * ρ y else 0) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · simp [hy]
      · simp [hy, hρ_supp y hy]
    rw [h1]
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun y : ℝ => if x ≤ y then K (y - x) * ρ x * ρ y else 0) x
    rw [← htr]
    have hsimp : (fun s : ℝ => if x ≤ x + s then K (x + s - x) * ρ x * ρ (x + s) else 0) =
        fun s : ℝ => if 0 ≤ s then K s * ρ x * ρ (x + s) else 0 := by
      ext s
      have hiff : x ≤ x + s ↔ 0 ≤ s := by constructor <;> intro h <;> linarith
      simp [hiff]
    rw [hsimp]
    have hIcc : (∫ s, (if 0 ≤ s then K s * ρ x * ρ (x + s) else 0)) =
        ∫ s in Set.Icc (0 : ℝ) 1, K s * ρ x * ρ (x + s) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · simp [hs, hs.1]
      · simp only [Set.indicator_of_notMem hs]
        split_ifs with hs0
        · have hs1 : 1 < s := by
            by_contra hle; push Not at hle; exact hs ⟨hs0, hle⟩
          have hxs : x + s ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [hx.1, h.2]
          simp [hρ_supp (x + s) hxs]
        · rfl
    rw [hIcc, MeasureTheory.integral_Icc_eq_integral_Ioo]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner]
  have hprod_int : Integrable (fun p : ℝ × ℝ => K p.2 * ρ p.1 * ρ (p.1 + p.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [MeasureTheory.integrable_prod_iff]
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
        have hdom : IntegrableOn (fun s => B * |ρ x| * |ρ (x + s)|) (Set.Ioo (0 : ℝ) 1) volume :=
          ((hρ_int.abs.comp_add_left x).const_mul (B * |ρ x|)).integrableOn
        refine hdom.mono' ((hK_meas.mul measurable_const).mul
            (hρ_meas.comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hKs := hK_bdd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        nlinarith [abs_nonneg (K s), abs_nonneg (ρ x), abs_nonneg (ρ (x + s)),
          mul_nonneg (abs_nonneg (ρ x)) (abs_nonneg (ρ (x + s)))]
      · have hdom : IntegrableOn (fun x => B * (∫ u, |ρ u|) * |ρ x|) (Set.Icc (0 : ℝ) 1) volume :=
          (hρ_int.abs.const_mul (B * ∫ u, |ρ u|)).integrableOn
        refine hdom.mono' ?_ ?_
        · exact (((hK_meas.comp measurable_snd).mul (hρ_meas.comp measurable_fst)).mul
            (hρ_meas.comp (measurable_fst.add measurable_snd))).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
          have hle1 : ∫ s in Set.Ioo (0 : ℝ) 1, ‖K s * ρ x * ρ (x + s)‖ ≤
              ∫ s in Set.Ioo (0 : ℝ) 1, B * |ρ x| * |ρ (x + s)| := by
            refine MeasureTheory.setIntegral_mono_on ?_
              ((hρ_int.abs.comp_add_left x).const_mul (B * |ρ x|)).integrableOn measurableSet_Ioo ?_
            · refine ((hρ_int.abs.comp_add_left x).const_mul (B * |ρ x|)).integrableOn.mono'
                (((hK_meas.mul measurable_const).mul
                  (hρ_meas.comp (measurable_const.add measurable_id))).norm.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul]
              have hKs := hK_bdd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
              nlinarith [mul_nonneg (abs_nonneg (ρ x)) (abs_nonneg (ρ (x + s)))]
            · intro s hs
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hKs := hK_bdd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
              nlinarith [mul_nonneg (abs_nonneg (ρ x)) (abs_nonneg (ρ (x + s)))]
          have hle2 : ∫ s in Set.Ioo (0 : ℝ) 1, B * |ρ x| * |ρ (x + s)| ≤
              B * |ρ x| * ∫ u, |ρ u| := by
            rw [MeasureTheory.integral_const_mul]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (abs_nonneg _))
            calc ∫ s in Set.Ioo (0 : ℝ) 1, |ρ (x + s)|
                ≤ ∫ s, |ρ (x + s)| :=
                  MeasureTheory.setIntegral_le_integral (hρ_int.abs.comp_add_left x)
                    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
              _ = ∫ u, |ρ u| := MeasureTheory.integral_add_left_eq_self (μ := volume) (fun u => |ρ u|) x
          linarith
    · exact (((hK_meas.comp measurable_snd).mul (hρ_meas.comp measurable_fst)).mul
        (hρ_meas.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  have hfac : (fun x : ℝ => K s * ρ x * ρ (x + s)) = fun x => K s * (ρ x * ρ (x + s)) := by
    ext x; ring
  rw [hfac, MeasureTheory.integral_const_mul, autocorr_eq_shift]
  congr 1
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp [hx]
  · simp [hx, hρ_supp x hx]

lemma autocorr_integral_half {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume)
    (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume)
    (hρ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ x = 0)
    (hρ_mass : ∫ x, ρ x = 1) :
    ∫ s in Set.Ioo (0 : ℝ) 1, autocorr ρ s = 1 / 2 := by
  let ρm : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (hρ_int.aestronglyMeasurable.mk ρ)
  have hρm_meas : Measurable ρm :=
    (hρ_int.aestronglyMeasurable.measurable_mk).indicator measurableSet_Icc
  have hρ_ae : ρ =ᵐ[volume] ρm := by
    filter_upwards [hρ_int.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
    · simp [ρm, hmem, hx]
    · simp [ρm, hmem, hρ_supp x hmem]
  have hρm_int : Integrable ρm volume := hρ_int.congr hρ_ae
  have hρm_sq : Integrable (fun x => (ρm x) ^ 2) volume :=
    hρ_sq.congr (by filter_upwards [hρ_ae] with x hx; rw [hx])
  have hρm_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρm x = 0 := fun x hx => by simp [ρm, hx]
  have hρm_mass : ∫ x in Set.Icc (0 : ℝ) 1, ρm x = 1 := by
    rw [← integral_indicator measurableSet_Icc]
    have h1 : Set.indicator (Set.Icc (0 : ℝ) 1) ρm = ρm := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hρm_supp]
    rw [h1, ← integral_congr_ae hρ_ae, hρ_mass]
  have hauto_eq : ∀ s : ℝ, autocorr ρ s = autocorr ρm s := by
    intro s; unfold autocorr
    refine integral_congr_ae ?_
    have htr : (fun y => ρ (y - s)) =ᵐ[volume] (fun y => ρm (y - s)) :=
      (MeasureTheory.measurePreserving_sub_right volume s).quasiMeasurePreserving.ae_eq_comp hρ_ae
    filter_upwards [hρ_ae, htr] with y h1 h2; rw [h1, h2]
  simp_rw [hauto_eq]
  have hd := double_integral_kernel_eq_autocorr hρm_meas hρm_int hρm_sq hρm_supp
    (K := fun _ => (1 : ℝ)) measurable_const (by norm_num : (0 : ℝ) ≤ 1) (fun _ _ => by norm_num)
  simp only [one_mul] at hd
  have hprod_int : Integrable (fun p : ℝ × ℝ => ρm p.1 * ρm p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    (hρm_int.integrableOn).mul_prod (hρm_int.integrableOn)
  have hsplit : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, ρm x * ρm y) =
      2 * (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, if x ≤ y then ρm x * ρm y else 0) := by
    have hswap : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, if y < x then ρm x * ρm y else 0) =
        ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, if x ≤ y then ρm x * ρm y else 0 := by
      have h1 : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then ρm p.1 * ρm p.2 else 0)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
        hprod_int.indicator (measurableSet_lt measurable_snd measurable_fst) |>.congr
          (Filter.Eventually.of_forall (fun p => by by_cases h : p.2 < p.1 <;> simp [h]))
      rw [MeasureTheory.integral_integral_swap h1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx _
      by_cases hlt : y < x
      · simp [hlt, le_of_lt hlt, mul_comm]
      · have hge : ¬ (y ≤ x) := fun h => hlt (lt_of_le_of_ne h (Ne.symm hx))
        simp [hlt, hge]
    have hsum : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, ρm x * ρm y) =
        (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, if x ≤ y then ρm x * ρm y else 0) +
        (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, if y < x then ρm x * ρm y else 0) := by
      have hint1 : IntegrableOn (fun x => ∫ y in Set.Icc (0 : ℝ) 1, if x ≤ y then ρm x * ρm y else 0)
          (Set.Icc (0 : ℝ) 1) volume := by
        have h1 : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then ρm p.1 * ρm p.2 else 0)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          (hprod_int.indicator (measurableSet_le measurable_fst measurable_snd)).congr
            (Filter.Eventually.of_forall (fun p => by by_cases h : p.1 ≤ p.2 <;> simp [Set.indicator, h]))
        exact h1.integral_prod_left
      have hint2 : IntegrableOn (fun x => ∫ y in Set.Icc (0 : ℝ) 1, if y < x then ρm x * ρm y else 0)
          (Set.Icc (0 : ℝ) 1) volume := by
        have h2 : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then ρm p.1 * ρm p.2 else 0)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          (hprod_int.indicator (measurableSet_lt measurable_snd measurable_fst)).congr
            (Filter.Eventually.of_forall (fun p => by by_cases h : p.2 < p.1 <;> simp [Set.indicator, h]))
        exact h2.integral_prod_left
      rw [← MeasureTheory.integral_add hint1 hint2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
      have hya : IntegrableOn (fun y => if x ≤ y then ρm x * ρm y else 0) (Set.Icc (0 : ℝ) 1) volume :=
        ((hρm_int.const_mul (ρm x)).integrableOn).indicator (measurableSet_Ici : MeasurableSet (Set.Ici x)) |>.congr
          (Filter.Eventually.of_forall (fun y => by by_cases h : x ≤ y <;> simp [Set.indicator, h]))
      have hyb : IntegrableOn (fun y => if y < x then ρm x * ρm y else 0) (Set.Icc (0 : ℝ) 1) volume :=
        ((hρm_int.const_mul (ρm x)).integrableOn).indicator (measurableSet_Iio : MeasurableSet (Set.Iio x)) |>.congr
          (Filter.Eventually.of_forall (fun y => by by_cases h : y < x <;> simp [Set.indicator, h]))
      rw [← MeasureTheory.integral_add hya hyb]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
      by_cases h : x ≤ y
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    linarith
  have hsq1 : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, ρm x * ρm y) = 1 := by
    simp_rw [MeasureTheory.integral_const_mul, hρm_mass, mul_one]
    exact hρm_mass
  linarith

/-! ## Section 3: Exact 6-Term Dual Quadratic Identity -/

lemma psiF1_integrableOn_Ici {w : ℝ} {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume) (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume) :
    IntegrableOn (psiF1 w ρ) (Set.Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t => (psiF1 w ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
  refine ⟨(hρ_int.const_mul _).integrableOn, ?_⟩
  have heq : (fun t => (psiF1 w ρ t) ^ 2) = fun t => (w / 2) ^ 2 * (ρ t) ^ 2 := by
    ext t; simp [psiF1]; ring
  rw [heq]
  exact (hρ_sq.const_mul _).integrableOn

lemma psiF2_exp_bound {w : ℝ} (hw : 0 < w) {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ volume) :
    (∀ t ≥ 0, |psiF2 w ρ t| ≤
      (Real.exp (Real.log 2 / w) * ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|) *
        Real.exp (-(Real.log 2 / w) * t)) ∧
    IntegrableOn (psiF2 w ρ) (Set.Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t => (psiF2 w ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ t ≥ 0, |psiF2 w ρ t| ≤
      (Real.exp (Real.log 2 / w) * ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|) *
        Real.exp (-(Real.log 2 / w) * t) := by
    intro t _
    unfold psiF2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hint : IntegrableOn (fun x => if x ≤ t then renewalG ((t - x) / w) * ρ x else 0)
        (Set.Icc (0 : ℝ) 1) volume := by
      refine hρ_int.abs.integrableOn.mono' ?_ ?_
      · exact (((renewalG_measurable.comp (((measurable_const : Measurable (fun _ : ℝ => t)).sub measurable_id).div_const w)).mul hρ_meas).indicator
          (measurableSet_Iic : MeasurableSet (Set.Iic t))).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall (fun x => by by_cases h : x ≤ t <;> simp [Set.indicator, h]))
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
        rw [Real.norm_eq_abs]
        split_ifs with hxt
        · rw [abs_mul]
          have h1 := renewalG_abs_le_one (div_nonneg (by linarith : 0 ≤ t - x) (le_of_lt hw))
          nlinarith [abs_nonneg (ρ x)]
        · simp [abs_nonneg]
    have hdom : IntegrableOn (fun x => 2 * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * t) * |ρ x|)
        (Set.Icc (0 : ℝ) 1) volume := (hρ_int.abs.const_mul _).integrableOn
    have hle : |∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * ρ x else 0| ≤
        ∫ x in Set.Icc (0 : ℝ) 1, 2 * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * t) * |ρ x| := by
      calc |∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * ρ x else 0|
          = ‖∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * ρ x else 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖if x ≤ t then renewalG ((t - x) / w) * ρ x else 0‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, 2 * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * t) * |ρ x| := by
            refine MeasureTheory.setIntegral_mono_on hint.norm hdom measurableSet_Icc (fun x hx => ?_)
            rw [Real.norm_eq_abs]
            split_ifs with hxt
            · rw [abs_mul]
              have hge := renewalG_exp_bound (div_nonneg (by linarith : 0 ≤ t - x) (le_of_lt hw))
              have hexp_le : Real.exp (-(Real.log 2) * ((t - x) / w)) ≤
                  Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * t) := by
                rw [← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hrew : -(Real.log 2) * ((t - x) / w) = (Real.log 2 / w) * x + (-(Real.log 2 / w) * t) := by
                  field_simp [ne_of_gt hw]; ring
                rw [hrew]
                nlinarith [div_pos hlog2 hw, hx.2]
              nlinarith [abs_nonneg (ρ x)]
            · rw [abs_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
                (le_of_lt (Real.exp_pos _))) (abs_nonneg _)
    rw [MeasureTheory.integral_const_mul] at hle
    linarith
  have hmeas : AEStronglyMeasurable (psiF2 w ρ) (volume.restrict (Set.Ici (0 : ℝ))) := by
    have hK : StronglyMeasurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then renewalG ((p.1 - p.2) / w) * ρ p.2 else 0) :=
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        ((renewalG_measurable.comp ((measurable_fst.sub measurable_snd).div_const w)).mul
          (hρ_meas.comp measurable_snd))
        measurable_const).stronglyMeasurable
    exact (hK.integral_prod_right (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).aestronglyMeasurable.const_mul (1 / 2)
  have hint1 : IntegrableOn (psiF2 w ρ) (Set.Ici (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ =>
        (Real.exp (Real.log 2 / w) * ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|) *
          Real.exp (-(Real.log 2 / w) * t)) (Set.Ici 0) volume := by
      have hI := (integrableOn_exp_mul_Ioi (a := -(Real.log 2 / w))
        (by linarith [div_pos hlog2 hw]) (0 : ℝ)).const_mul
        (Real.exp (Real.log 2 / w) * ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|)
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hI
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs]; exact hbound t ht
  have hint2 : IntegrableOn (fun t => (psiF2 w ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
    set C := Real.exp (Real.log 2 / w) * ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|
    have hdom : IntegrableOn (fun t : ℝ => C ^ 2 * Real.exp (-(2 * (Real.log 2 / w)) * t)) (Set.Ici 0) volume := by
      have hI := (integrableOn_exp_mul_Ioi (a := -(2 * (Real.log 2 / w)))
        (by linarith [div_pos hlog2 hw]) (0 : ℝ)).const_mul (C ^ 2)
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hI
    refine hdom.mono' (hmeas.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_pow]
    have hb := hbound t ht
    have hexp_sq : (Real.exp (-(Real.log 2 / w) * t)) ^ 2 = Real.exp (-(2 * (Real.log 2 / w)) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : |psiF2 w ρ t| ^ 2 ≤ (C * Real.exp (-(Real.log 2 / w) * t)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [mul_pow, hexp_sq] at hsq
    exact hsq
  exact ⟨hbound, hint1, hint2⟩

lemma psiF3_integrableOn_Ici {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ volume) :
    IntegrableOn (psiF3 ρ) (Set.Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t => (psiF3 ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
  have hmeas_inner : AEStronglyMeasurable
      (fun t : ℝ => -(∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    have hK : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then ρ p.2 else 0) :=
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (hρ_meas.comp measurable_snd) measurable_const).stronglyMeasurable
    exact (hK.integral_prod_right (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).aestronglyMeasurable.neg
  have hmeas : AEStronglyMeasurable (psiF3 ρ) (volume.restrict (Set.Ici (0 : ℝ))) := by
    have heq : psiF3 ρ = Set.indicator (Set.Iic 1) (fun t => -(∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0)) := by
      ext t; by_cases h : t ≤ 1 <;> simp [psiF3, h]
    rw [heq]
    exact hmeas_inner.indicator measurableSet_Iic
  set M : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, |ρ x|
  have hbdd : ∀ t : ℝ, |psiF3 ρ t| ≤ if t ≤ 1 then M else 0 := by
    intro t
    unfold psiF3
    split_ifs with ht
    · rw [abs_neg]
      calc |∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0|
          = ‖∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖if t ≤ x then ρ x else 0‖ := norm_integral_le_integral_norm _
        _ ≤ M := by
            refine MeasureTheory.setIntegral_mono_on ?_ hρ_int.abs.integrableOn measurableSet_Icc (fun x _ => ?_)
            · exact ((hρ_int.integrableOn.indicator (measurableSet_Ici : MeasurableSet (Set.Ici t))).congr
                (Filter.Eventually.of_forall (fun x => by by_cases h : t ≤ x <;> simp [Set.indicator, h]))).norm
            · rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg]
    · simp
  have hdom1 : IntegrableOn (fun t : ℝ => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => M) t) (Set.Ici 0) volume :=
    (integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
  have hint1 : IntegrableOn (psiF3 ρ) (Set.Ici (0 : ℝ)) volume := by
    refine hdom1.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs]
    have hb := hbdd t
    by_cases ht1 : t ≤ 1
    · simp [ht1, show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht, ht1⟩] at hb ⊢; exact hb
    · simp [ht1, show t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht1 h.2] at hb ⊢; exact hb
  have hdom2 : IntegrableOn (fun t : ℝ => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => M ^ 2) t) (Set.Ici 0) volume :=
    (integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
  have hint2 : IntegrableOn (fun t => (psiF3 ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
    refine hdom2.mono' (hmeas.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_pow]
    have hb := hbdd t
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte] at hb
      simp only [show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht, ht1⟩, Set.indicator_of_mem]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    · simp only [ht1, ↓reduceIte] at hb
      rw [Set.indicator_of_notMem (show t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht1 h.2)]
      have h0 : |psiF3 ρ t| = 0 := le_antisymm hb (abs_nonneg _)
      rw [h0]; norm_num
  exact ⟨hint1, hint2⟩

lemma psiDual_integrableOn_Ici {w : ℝ} (hw : 0 < w) {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ volume)
    (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume) :
    IntegrableOn (psiDual w ρ) (Set.Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t => (psiDual w ρ t) ^ 2) (Set.Ici (0 : ℝ)) volume := by
  have h1 := psiF1_integrableOn_Ici (w := w) hρ_int hρ_sq
  have h2 := psiF2_exp_bound hw hρ_meas hρ_int
  have h3 := psiF3_integrableOn_Ici hρ_meas hρ_int
  refine ⟨(h1.1.add h2.2.1).add h3.1, ?_⟩
  refine (((h1.2.add h2.2.2).add h3.2).const_mul 3).mono'
    (((h1.1.aestronglyMeasurable.add h2.2.1.aestronglyMeasurable).add h3.1.aestronglyMeasurable).pow 2) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  unfold psiDual
  nlinarith [sq_nonneg (psiF1 w ρ t - psiF2 w ρ t), sq_nonneg (psiF1 w ρ t - psiF3 ρ t),
    sq_nonneg (psiF2 w ρ t - psiF3 ρ t)]

/-- Pointwise identity `2 * (1 + psiDual w ρ t) = w * ρ t + ∫_0^1 1_{x ≤ t} r((t - x)/w) ρ(x) dx`
for all `t ≥ 0` whenever `∫_{Icc 0 1} ρ = 1`. -/
lemma two_mul_one_add_psiDual {w : ℝ} {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ volume) (hρ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ x = 0)
    (hρ_mass : ∫ x, ρ x = 1) {t : ℝ} (_ht : 0 ≤ t) :
    2 * (1 + psiDual w ρ t) =
      w * ρ t + ∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ t then renewalR ((t - x) / w) * ρ x else 0) := by
  have hmass_Icc : ∫ x in Set.Icc (0 : ℝ) 1, ρ x = 1 := by
    rw [← integral_indicator measurableSet_Icc]
    have heq : Set.indicator (Set.Icc (0 : ℝ) 1) ρ = ρ := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, hρ_supp x hx]
    rw [heq, hρ_mass]
  have hint_le : IntegrableOn (fun x => if x ≤ t then ρ x else 0) (Set.Icc (0 : ℝ) 1) volume :=
    (hρ_int.integrableOn.indicator (measurableSet_Iic : MeasurableSet (Set.Iic t))).congr
      (Filter.Eventually.of_forall (fun x => by by_cases h : x ≤ t <;> simp [Set.indicator, h]))
  have hint_g : IntegrableOn (fun x => if x ≤ t then renewalG ((t - x) / w) * ρ x else 0)
      (Set.Icc (0 : ℝ) 1) volume := by
    by_cases hw0 : w = 0
    · refine (hρ_int.abs.const_mul |renewalG 0|).integrableOn.mono' ?_ ?_
      · exact (((renewalG_measurable.comp (((measurable_const : Measurable (fun _ : ℝ => t)).sub measurable_id).div_const w)).aestronglyMeasurable.mul
          hρ_int.integrableOn.aestronglyMeasurable).indicator (measurableSet_Iic : MeasurableSet (Set.Iic t))).congr
          (Filter.Eventually.of_forall (fun x => by by_cases h : x ≤ t <;> simp [Set.indicator, h]))
      · filter_upwards with x
        rw [Real.norm_eq_abs]; split_ifs
        · simp [hw0, abs_mul]
        · rw [abs_zero]; positivity
    · have hdom : IntegrableOn (fun x => 3 * |ρ x|) (Set.Icc (0 : ℝ) 1) volume :=
        (hρ_int.abs.const_mul 3).integrableOn
      refine hdom.mono' ?_ ?_
      · exact (((renewalG_measurable.comp (((measurable_const : Measurable (fun _ : ℝ => t)).sub measurable_id).div_const w)).aestronglyMeasurable.mul
          hρ_int.integrableOn.aestronglyMeasurable).indicator (measurableSet_Iic : MeasurableSet (Set.Iic t))).congr
          (Filter.Eventually.of_forall (fun x => by by_cases h : x ≤ t <;> simp [Set.indicator, h]))
      · filter_upwards with x
        rw [Real.norm_eq_abs]; split_ifs with hxt
        · rw [abs_mul]
          by_cases hpos : 0 ≤ (t - x) / w
          · have h1 := renewalG_abs_le_one hpos
            nlinarith [abs_nonneg (ρ x)]
          · have hneg : (t - x) / w < 0 := not_le.mp hpos
            have hg2 : |renewalG ((t - x) / w)| = 2 := by
              simp [renewalG, renewalR, hneg]
            rw [hg2]; nlinarith [abs_nonneg (ρ x)]
        · simp [abs_nonneg]
  have hsplit_R : (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * ρ x else 0) =
      2 * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then ρ x else 0) +
      ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * ρ x else 0 := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (hint_le.const_mul 2) hint_g]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
    split_ifs
    · simp only [renewalG]; ring
    · ring
  rw [hsplit_R]
  unfold psiDual psiF1 psiF2 psiF3
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte]
    have hge_int : IntegrableOn (fun x => if t ≤ x then ρ x else 0) (Set.Icc (0 : ℝ) 1) volume :=
      (hρ_int.integrableOn.indicator (measurableSet_Ici : MeasurableSet (Set.Ici t))).congr
        (Filter.Eventually.of_forall (fun x => by by_cases h : t ≤ x <;> simp [Set.indicator, h]))
    have hsum1 : (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then ρ x else 0) +
        (∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0) = 1 := by
      rw [← MeasureTheory.integral_add hint_le hge_int]
      conv_rhs => rw [← hmass_Icc]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx _
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [le_of_lt hlt, not_le.mpr hlt]
      · simp [not_le.mpr hgt, le_of_lt hgt]
    linarith
  · simp only [ht1, ↓reduceIte]
    have hall : ∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ t then ρ x else 0) = 1 := by
      conv_rhs => rw [← hmass_Icc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
      have hxt : x ≤ t := by linarith [hx.2]
      simp [hxt]
    rw [hall]; ring

set_option maxHeartbeats 800000 in
/-- **Exact Dual Quadratic Identity for Single `L^2([0, 1])` Window `ρ`** (Paper 78 Section 4):
For any (possibly signed) measurable `ρ ∈ L^1 ∩ L^2` supported on `[0, 1]` with `∫ ρ = 1` and
any `w > 0`:
`1 - ∫_{t ≥ 0} ψ_{w, ρ}(t)^2 dt - ∫_{t ≥ 0} ψ_{w, ρ_bar}(t)^2 dt = ∫_0^1 w h(s/w) (ρ * ρ̃)(s) ds - (w^2 / 2) ‖ρ‖_2^2`. -/
theorem dual_quadratic_identity
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_int : Integrable ρ volume)
    (hρ_sq : Integrable (fun x => (ρ x) ^ 2) volume)
    (hρ_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ x = 0)
    (hρ_mass : ∫ x, ρ x = 1)
    {w : ℝ} (hw : 0 < w) :
    1 - (∫ t in Set.Ici (0 : ℝ), (psiDual w ρ t) ^ 2) -
        (∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρ (1 - x)) t) ^ 2) =
      (∫ s in Set.Ioo (0 : ℝ) 1, w * renewalH (s / w) * autocorr ρ s) -
      (w ^ 2 / 2) * autocorr ρ 0 := by
  have hwne : w ≠ 0 := ne_of_gt hw
  -- Single-end expansion for any measurable `φ ∈ L^1 ∩ L^2` supported on `[0, 1]`
  have hsingle : ∀ (φ : ℝ → ℝ), Measurable φ → Integrable φ volume →
      Integrable (fun x => (φ x) ^ 2) volume →
      (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → φ x = 0) →
      (∫ t in Set.Ici (0 : ℝ), (psiDual w φ t) ^ 2) =
        (w ^ 2 / 4) * autocorr φ 0 +
        (∫ s in Set.Ioo (0 : ℝ) 1,
          ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) -
            w - w * renewalG1 (s / w)) * autocorr φ s) +
        (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 φ t) ^ 2) := by
    intro φ hφ_meas hφ_int hφ_sq hφ_supp
    have h1 := psiF1_integrableOn_Ici (w := w) hφ_int hφ_sq
    have h2 := psiF2_exp_bound hw hφ_meas hφ_int
    have h3 := psiF3_integrableOn_Ici hφ_meas hφ_int
    have hmul_Ici : ∀ {u v : ℝ → ℝ},
        IntegrableOn u (Set.Ici (0 : ℝ)) volume → IntegrableOn v (Set.Ici (0 : ℝ)) volume →
        IntegrableOn (fun t => (u t) ^ 2) (Set.Ici (0 : ℝ)) volume →
        IntegrableOn (fun t => (v t) ^ 2) (Set.Ici (0 : ℝ)) volume →
        IntegrableOn (fun t => u t * v t) (Set.Ici (0 : ℝ)) volume := by
      intro u v hu hv hu2 hv2
      refine ((hu2.add hv2).div_const 2).mono' (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|u t| - |v t|), sq_abs (u t), sq_abs (v t)]
    have h12_int := hmul_Ici h1.1 h2.2.1 h1.2 h2.2.2
    have h13_int := hmul_Ici h1.1 h3.1 h1.2 h3.2
    have h23_int := hmul_Ici h2.2.1 h3.1 h2.2.2 h3.2
    have hI_add : ∀ {u v : ℝ → ℝ}, IntegrableOn u (Set.Ici (0 : ℝ)) volume → IntegrableOn v (Set.Ici (0 : ℝ)) volume →
        ∫ t in Set.Ici (0 : ℝ), (u t + v t) = (∫ t in Set.Ici (0 : ℝ), u t) + (∫ t in Set.Ici (0 : ℝ), v t) :=
      fun hu hv => MeasureTheory.integral_add hu hv
    have hexp : (fun t => (psiDual w φ t) ^ 2) = fun t =>
        ((psiF1 w φ t) ^ 2 + (psiF2 w φ t) ^ 2 + (psiF3 φ t) ^ 2) +
        (2 * (psiF1 w φ t * psiF2 w φ t) + 2 * (psiF1 w φ t * psiF3 φ t) + 2 * (psiF2 w φ t * psiF3 φ t)) := by
      ext t; unfold psiDual; ring
    have hsq12 : IntegrableOn (fun t => (psiF1 w φ t) ^ 2 + (psiF2 w φ t) ^ 2) (Set.Ici (0 : ℝ)) volume :=
      h1.2.add h2.2.2
    have hsq123 : IntegrableOn (fun t => (psiF1 w φ t) ^ 2 + (psiF2 w φ t) ^ 2 + (psiF3 φ t) ^ 2) (Set.Ici (0 : ℝ)) volume :=
      hsq12.add h3.2
    have hcr12 : IntegrableOn (fun t => 2 * (psiF1 w φ t * psiF2 w φ t) + 2 * (psiF1 w φ t * psiF3 φ t)) (Set.Ici (0 : ℝ)) volume :=
      (h12_int.const_mul 2).add (h13_int.const_mul 2)
    have hcr123 : IntegrableOn (fun t => 2 * (psiF1 w φ t * psiF2 w φ t) + 2 * (psiF1 w φ t * psiF3 φ t) + 2 * (psiF2 w φ t * psiF3 φ t)) (Set.Ici (0 : ℝ)) volume :=
      hcr12.add (h23_int.const_mul 2)
    rw [hexp, hI_add hsq123 hcr123, hI_add hsq12 h3.2, hI_add h1.2 h2.2.2,
      hI_add hcr12 (h23_int.const_mul 2), hI_add (h12_int.const_mul 2) (h13_int.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    -- Term 1
    have hT1 : ∫ t in Set.Ici (0 : ℝ), (psiF1 w φ t) ^ 2 = (w ^ 2 / 4) * autocorr φ 0 := by
      rw [autocorr_zero]
      have hsub : (fun t => (psiF1 w φ t) ^ 2) = fun t => (w ^ 2 / 4) * (φ t) ^ 2 := by
        ext t; simp [psiF1]; ring
      rw [hsub, MeasureTheory.integral_const_mul]
      congr 1
      rw [← integral_indicator measurableSet_Ici]
      congr 1; ext t
      by_cases ht : 0 ≤ t
      · simp [ht]
      · simp [ht, hφ_supp t (fun h => ht h.1)]
    -- Term 3_sq
    have hT3sq : ∫ t in Set.Ici (0 : ℝ), (psiF3 φ t) ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, (psiF3 φ t) ^ 2 := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht0 : 0 ≤ t
      · by_cases ht1 : t ≤ 1
        · simp [show t ∈ Set.Ici (0 : ℝ) from ht0, show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht0, ht1⟩]
        · simp [show t ∈ Set.Ici (0 : ℝ) from ht0, show t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht1 h.2, psiF3, ht1]
      · simp [show t ∉ Set.Ici (0 : ℝ) from ht0, show t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht0 h.1]
    -- Term 12
    have hT12 : 2 * (∫ t in Set.Ici (0 : ℝ), psiF1 w φ t * psiF2 w φ t) =
        ∫ s in Set.Ioo (0 : ℝ) 1, ((w / 2) * renewalG (s / w)) * autocorr φ s := by
      have hred : 2 * (∫ t in Set.Ici (0 : ℝ), psiF1 w φ t * psiF2 w φ t) =
          ∫ t in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1,
            if x ≤ t then ((w / 2) * renewalG ((t - x) / w)) * φ x * φ t else 0 := by
        rw [← MeasureTheory.integral_const_mul]
        have hsupp : ∫ t in Set.Ici (0 : ℝ), 2 * (psiF1 w φ t * psiF2 w φ t) =
            ∫ t in Set.Icc (0 : ℝ) 1, 2 * (psiF1 w φ t * psiF2 w φ t) := by
          rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · simp [ht, show t ∈ Set.Ici (0 : ℝ) from ht.1]
          · simp only [Set.indicator_of_notMem ht]
            by_cases ht0 : 0 ≤ t
            · simp [show t ∈ Set.Ici (0 : ℝ) from ht0, psiF1, hφ_supp t ht]
            · simp [show t ∉ Set.Ici (0 : ℝ) from ht0]
        rw [hsupp]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
        unfold psiF1 psiF2
        rw [show 2 * (w / 2 * φ t * (1 / 2 * ∫ x in Set.Icc (0 : ℝ) 1,
              if x ≤ t then renewalG ((t - x) / w) * φ x else 0)) =
            (w / 2 * φ t) * ∫ x in Set.Icc (0 : ℝ) 1,
              if x ≤ t then renewalG ((t - x) / w) * φ x else 0 by ring,
          ← MeasureTheory.integral_const_mul]
        congr 1; ext x; split_ifs <;> ring
      rw [hred]
      have hswap_int : Integrable (fun p : ℝ × ℝ =>
            if p.2 ≤ p.1 then ((w / 2) * renewalG ((p.1 - p.2) / w)) * φ p.2 * φ p.1 else 0)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (w / 2) * |φ p.1| * |φ p.2|)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          ((hφ_int.abs.const_mul (w / 2)).integrableOn.mul_prod hφ_int.abs.integrableOn).congr
            (Filter.Eventually.of_forall (fun p => by ring))
        refine hdom.mono' ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            (((measurable_const.mul (renewalG_measurable.comp ((measurable_fst.sub measurable_snd).div_const w))).mul
              (hφ_meas.comp measurable_snd)).mul (hφ_meas.comp measurable_fst))
            measurable_const).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs]; split_ifs with hle
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
            have h1 := renewalG_abs_le_one (div_nonneg (by linarith : 0 ≤ p.1 - p.2) (le_of_lt hw))
            have hnn : 0 ≤ (w / 2) * (|φ p.1| * |φ p.2|) :=
              mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            nlinarith
          · rw [abs_zero]; positivity
      rw [MeasureTheory.integral_integral_swap hswap_int]
      exact double_integral_kernel_eq_autocorr hφ_meas hφ_int hφ_sq hφ_supp
        (K := fun s => (w / 2) * renewalG (s / w))
        (measurable_const.mul (renewalG_measurable.comp (measurable_id.div_const w)))
        (by positivity : 0 ≤ w / 2)
        (fun s hs => by
          rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
          have h1 := renewalG_abs_le_one (div_nonneg hs.1 (le_of_lt hw))
          nlinarith)
    -- Term 13
    have hT13 : 2 * (∫ t in Set.Ici (0 : ℝ), psiF1 w φ t * psiF3 φ t) =
        ∫ s in Set.Ioo (0 : ℝ) 1, (-w) * autocorr φ s := by
      have hred : 2 * (∫ t in Set.Ici (0 : ℝ), psiF1 w φ t * psiF3 φ t) =
          ∫ t in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
            if t ≤ y then (-w) * φ t * φ y else 0 := by
        rw [← MeasureTheory.integral_const_mul]
        have hsupp : ∫ t in Set.Ici (0 : ℝ), 2 * (psiF1 w φ t * psiF3 φ t) =
            ∫ t in Set.Icc (0 : ℝ) 1, 2 * (psiF1 w φ t * psiF3 φ t) := by
          rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · simp [ht, show t ∈ Set.Ici (0 : ℝ) from ht.1]
          · simp only [Set.indicator_of_notMem ht]
            by_cases ht0 : 0 ≤ t
            · simp [show t ∈ Set.Ici (0 : ℝ) from ht0, psiF1, hφ_supp t ht]
            · simp [show t ∉ Set.Ici (0 : ℝ) from ht0]
        rw [hsupp]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
        unfold psiF1 psiF3
        simp only [ht.2, ↓reduceIte]
        rw [show 2 * (w / 2 * φ t * -(∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then φ x else 0)) =
            (-w * φ t) * ∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then φ x else 0 by ring,
          ← MeasureTheory.integral_const_mul]
        congr 1; ext y; split_ifs <;> ring
      rw [hred]
      exact double_integral_kernel_eq_autocorr hφ_meas hφ_int hφ_sq hφ_supp
        (K := fun _ => -w) measurable_const (le_of_lt hw) (fun _ _ => by rw [abs_neg, abs_of_pos hw])
    -- Term 23
    have hG1_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |renewalG1 (s / w)| ≤ 1 / w := by
      intro s hs
      unfold renewalG1
      have h0 : 0 ≤ s / w := div_nonneg hs.1 (le_of_lt hw)
      calc |∫ z in (0 : ℝ)..(s / w), renewalG z|
          = ‖∫ z in (0 : ℝ)..(s / w), renewalG z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in (0 : ℝ)..(s / w), ‖renewalG z‖ := intervalIntegral.norm_integral_le_integral_norm h0
        _ ≤ ∫ z in (0 : ℝ)..(s / w), (1 : ℝ) :=
            intervalIntegral.integral_mono_on h0 (renewalG_intervalIntegrable (le_refl 0) h0).norm
              intervalIntegrable_const (fun z hz => by rw [Real.norm_eq_abs]; exact renewalG_abs_le_one hz.1)
        _ = s / w := by simp
        _ ≤ 1 / w := div_le_div_of_nonneg_right hs.2 (le_of_lt hw)
    have hT23 : 2 * (∫ t in Set.Ici (0 : ℝ), psiF2 w φ t * psiF3 φ t) =
        ∫ s in Set.Ioo (0 : ℝ) 1, (-w * renewalG1 (s / w)) * autocorr φ s := by
      have hsupp : 2 * (∫ t in Set.Ici (0 : ℝ), psiF2 w φ t * psiF3 φ t) =
          ∫ t in Set.Icc (0 : ℝ) 1, 2 * (psiF2 w φ t * psiF3 φ t) := by
        rw [← MeasureTheory.integral_const_mul,
          ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · simp [ht, show t ∈ Set.Ici (0 : ℝ) from ht.1]
        · simp only [Set.indicator_of_notMem ht]
          by_cases ht0 : 0 ≤ t
          · have ht1 : ¬ t ≤ 1 := fun h => ht ⟨ht0, h⟩
            simp [show t ∈ Set.Ici (0 : ℝ) from ht0, psiF3, ht1]
          · simp [show t ∉ Set.Ici (0 : ℝ) from ht0]
      rw [hsupp]
      let F : ℝ → ℝ × ℝ → ℝ := fun t p =>
        if p.1 ≤ t ∧ t ≤ p.2 then -(renewalG ((t - p.1) / w) * φ p.1 * φ p.2) else 0
      have hinner_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          2 * (psiF2 w φ t * psiF3 φ t) =
          ∫ p in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), F t p ∂(volume.prod volume) := by
        intro t ht
        unfold psiF2 psiF3
        simp only [ht.2, ↓reduceIte]
        rw [show 2 * (1 / 2 * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * φ x else 0) *
            -(∫ y in Set.Icc (0 : ℝ) 1, if t ≤ y then φ y else 0)) =
            -(∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalG ((t - x) / w) * φ x else 0) *
            (∫ y in Set.Icc (0 : ℝ) 1, if t ≤ y then φ y else 0) by ring]
        rw [← Measure.prod_restrict, MeasureTheory.integral_prod (f := F t)]
        · rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_mul_const]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
          simp only [F]
          by_cases h1 : x ≤ t <;> by_cases h2 : t ≤ y <;> simp [h1, h2]
        · refine (hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn).mono' ?_ ?_
          · exact (Measurable.ite
              ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_const measurable_snd))
              (((renewalG_measurable.comp ((measurable_const.sub measurable_fst).div_const w)).mul
                (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp measurable_snd)).neg
              measurable_const).aestronglyMeasurable
          · filter_upwards with p
            rw [Real.norm_eq_abs]; simp only [F]
            split_ifs with hle
            · rw [abs_neg, abs_mul, abs_mul]
              have h1 := renewalG_abs_le_one (div_nonneg (by linarith [hle.1] : 0 ≤ t - p.1) (le_of_lt hw))
              nlinarith [mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2))]
            · rw [abs_zero]; positivity
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner_eq]
      have hF_prod : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
        have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => (1 : ℝ) * (|φ q.2.1| * |φ q.2.2|))
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
              ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
            (hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn)
        refine hdom.mono' ?_ ?_
        · exact (Measurable.ite
            ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
              (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)))
            (((renewalG_measurable.comp ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const w)).mul
              (hφ_meas.comp (measurable_fst.comp measurable_snd))).mul
              (hφ_meas.comp (measurable_snd.comp measurable_snd))).neg
            measurable_const).aestronglyMeasurable
        · filter_upwards with q
          rw [Real.norm_eq_abs]; simp only [Function.uncurry, F, one_mul]
          split_ifs with hle
          · rw [abs_neg, abs_mul, abs_mul]
            have h1 := renewalG_abs_le_one (div_nonneg (by linarith [hle.1] : 0 ≤ q.1 - q.2.1) (le_of_lt hw))
            nlinarith [mul_nonneg (abs_nonneg (φ q.2.1)) (abs_nonneg (φ q.2.2))]
          · rw [abs_zero]; positivity
      simp_rw [← Measure.prod_restrict]
      rw [MeasureTheory.integral_integral_swap hF_prod]
      have hinner_t : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
          (∫ t in Set.Icc (0 : ℝ) 1, F t p) =
          if p.1 ≤ p.2 then (-w * renewalG1 ((p.2 - p.1) / w)) * φ p.1 * φ p.2 else 0 := by
        intro p hp
        simp only [F]
        by_cases hle : p.1 ≤ p.2
        · simp only [hle, ↓reduceIte]
          have hsub : (∫ t in Set.Icc (0 : ℝ) 1, if p.1 ≤ t ∧ t ≤ p.2 then -(renewalG ((t - p.1) / w) * φ p.1 * φ p.2) else 0) =
              -(φ p.1 * φ p.2) * (∫ t in p.1..p.2, renewalG ((t - p.1) / w)) := by
            rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
            congr 1; ext t
            by_cases ht12 : t ∈ Set.Icc p.1 p.2
            · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp.1.1 ht12.1, le_trans ht12.2 hp.2.2⟩
              simp [ht01, ht12, ht12.1, ht12.2]; ring
            · simp only [Set.indicator_of_notMem ht12]
              by_cases ht01 : t ∈ Set.Icc (0 : ℝ) 1
              · simp [ht01, show ¬(p.1 ≤ t ∧ t ≤ p.2) from ht12]
              · simp [ht01]
          rw [hsub]
          have hcomp := intervalIntegral.integral_comp_mul_add
            (f := renewalG) (a := p.1) (b := p.2) (c := 1 / w)
            (div_ne_zero one_ne_zero hwne) (-p.1 / w)
          have harg : ∀ t : ℝ, (1 / w) * t + (-p.1 / w) = (t - p.1) / w := fun t => by
            field_simp [hwne]; ring
          simp_rw [harg] at hcomp; rw [sub_self, zero_div] at hcomp; rw [hcomp]
          simp only [smul_eq_mul, one_div, inv_inv]
          unfold renewalG1; ring
        · simp only [hle, ↓reduceIte]
          have h0 : ∀ t : ℝ, ¬(p.1 ≤ t ∧ t ≤ p.2) := fun t h => hle (le_trans h.1 h.2)
          simp [h0]
      rw [Measure.prod_restrict,
        MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hinner_t,
        ← Measure.prod_restrict, MeasureTheory.integral_prod]
      · exact double_integral_kernel_eq_autocorr hφ_meas hφ_int hφ_sq hφ_supp
          (K := fun s => -w * renewalG1 (s / w))
          (measurable_const.mul (renewalG1_measurable.comp (measurable_id.div_const w)))
          (by norm_num : (0 : ℝ) ≤ 1)
          (fun s hs => by
            rw [abs_mul, abs_neg, abs_of_pos hw]
            have h1 := hG1_bd s hs
            have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hw)
            field_simp [hwne] at hmul; linarith)
      · refine (hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn).mono' ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
            (((measurable_const.mul (renewalG1_measurable.comp ((measurable_snd.sub measurable_fst).div_const w))).mul
              (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp measurable_snd))
            measurable_const).aestronglyMeasurable
        · rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
          rw [Real.norm_eq_abs]; split_ifs with hle
          · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hw]
            have h1 := hG1_bd (p.2 - p.1) ⟨by linarith, by linarith [hp.1.1, hp.2.2]⟩
            have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hw)
            field_simp [hwne] at hmul
            nlinarith [mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2))]
          · rw [abs_zero]; positivity
    -- Term 22
    have hT22 : ∫ t in Set.Ici (0 : ℝ), (psiF2 w φ t) ^ 2 =
        ∫ s in Set.Ioo (0 : ℝ) 1, ((w / 2) * renewalA (s / w)) * autocorr φ s := by
      let G : ℝ → ℝ × ℝ → ℝ := fun t p =>
        if p.1 ≤ t ∧ p.2 ≤ t then (1 / 4 : ℝ) * (renewalG ((t - p.1) / w) * renewalG ((t - p.2) / w) * φ p.1 * φ p.2) else 0
      have hsq_eq : ∀ t ≥ 0, (psiF2 w φ t) ^ 2 =
          ∫ p in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), G t p ∂(volume.prod volume) := by
        intro t _
        unfold psiF2
        rw [mul_pow, sq (∫ x in Set.Icc (0 : ℝ) 1, _), ← Measure.prod_restrict, MeasureTheory.integral_prod (f := G t)]
        · rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
          simp only [G]
          by_cases h1 : x ≤ t <;> by_cases h2 : y ≤ t <;> simp [h1, h2]
          ring
        · refine ((hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn).const_mul (1 / 4)).mono' ?_ ?_
          · exact (Measurable.ite
              ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const))
              (measurable_const.mul
                ((((renewalG_measurable.comp ((measurable_const.sub measurable_fst).div_const w)).mul
                  (renewalG_measurable.comp ((measurable_const.sub measurable_snd).div_const w))).mul
                  (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp measurable_snd)))
              measurable_const).aestronglyMeasurable
          · filter_upwards with p
            rw [Real.norm_eq_abs]; simp only [G]
            split_ifs with hle
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul, abs_mul, abs_mul]
              have h1 := renewalG_abs_le_one (div_nonneg (by linarith [hle.1] : 0 ≤ t - p.1) (le_of_lt hw))
              have h2 := renewalG_abs_le_one (div_nonneg (by linarith [hle.2] : 0 ≤ t - p.2) (le_of_lt hw))
              have hp12 : |renewalG ((t - p.1) / w)| * |renewalG ((t - p.2) / w)| ≤ 1 := by
                nlinarith [abs_nonneg (renewalG ((t - p.1) / w)), abs_nonneg (renewalG ((t - p.2) / w))]
              nlinarith [mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2))]
            · rw [abs_zero]; positivity
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici hsq_eq]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hG_prod : Integrable (Function.uncurry G)
          ((volume.restrict (Set.Ici (0 : ℝ))).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
        have hdom_t : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * t))
            (Set.Ici 0) volume := by
          have hI := (integrableOn_exp_mul_Ioi (a := -(Real.log 2 / w))
            (by linarith [div_pos hlog2 hw]) (0 : ℝ)).const_mul ((1 / 2 : ℝ) * Real.exp (Real.log 2 / w))
          exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hI
        refine (hdom_t.mul_prod (hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn)).mono' ?_ ?_
        · exact (Measurable.ite
            ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
              (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst))
            (measurable_const.mul
              ((((renewalG_measurable.comp ((measurable_fst.sub (measurable_fst.comp measurable_snd)).div_const w)).mul
                (renewalG_measurable.comp ((measurable_fst.sub (measurable_snd.comp measurable_snd)).div_const w))).mul
                (hφ_meas.comp (measurable_fst.comp measurable_snd))).mul
                (hφ_meas.comp (measurable_snd.comp measurable_snd))))
            measurable_const).aestronglyMeasurable
        · rw [Measure.prod_restrict, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ici.prod (measurableSet_Icc.prod measurableSet_Icc))] with q hq
          rw [Real.norm_eq_abs]; simp only [Function.uncurry, G]
          split_ifs with hle
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul, abs_mul, abs_mul]
            have h1 := renewalG_exp_bound (div_nonneg (by linarith [hle.1] : 0 ≤ q.1 - q.2.1) (le_of_lt hw))
            have h2 := renewalG_abs_le_one (div_nonneg (by linarith [hle.2] : 0 ≤ q.1 - q.2.2) (le_of_lt hw))
            have hexp_le : Real.exp (-(Real.log 2) * ((q.1 - q.2.1) / w)) ≤
                Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * q.1) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hrew : -(Real.log 2) * ((q.1 - q.2.1) / w) = (Real.log 2 / w) * q.2.1 + (-(Real.log 2 / w) * q.1) := by
                field_simp [hwne]; ring
              rw [hrew]; nlinarith [div_pos hlog2 hw, hq.2.1.2]
            have hp12 : |renewalG ((q.1 - q.2.1) / w)| * |renewalG ((q.1 - q.2.2) / w)| ≤
                2 * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * q.1) := by
              calc |renewalG ((q.1 - q.2.1) / w)| * |renewalG ((q.1 - q.2.2) / w)|
                  ≤ |renewalG ((q.1 - q.2.1) / w)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
                _ = |renewalG ((q.1 - q.2.1) / w)| := mul_one _
                _ ≤ 2 * Real.exp (-(Real.log 2) * ((q.1 - q.2.1) / w)) := h1
                _ ≤ 2 * (Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * q.1)) := by linarith
                _ = 2 * Real.exp (Real.log 2 / w) * Real.exp (-(Real.log 2 / w) * q.1) := by ring
            nlinarith [mul_nonneg (abs_nonneg (φ q.2.1)) (abs_nonneg (φ q.2.2))]
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      simp_rw [← Measure.prod_restrict]
      rw [MeasureTheory.integral_integral_swap hG_prod]
      have hinner_A : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
          (∫ t in Set.Ici (0 : ℝ), G t p) =
          (w / 4) * renewalA (|p.2 - p.1| / w) * φ p.1 * φ p.2 := by
        intro p hp
        have hstep : ∫ t in Set.Ici (0 : ℝ), G t p =
            ((1 / 4 : ℝ) * φ p.1 * φ p.2) *
            ∫ t in Set.Ici (max p.1 p.2), renewalG ((t - p.1) / w) * renewalG ((t - p.2) / w) := by
          rw [← MeasureTheory.integral_const_mul,
            ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
          congr 1; ext t; simp only [G]
          by_cases hmax : max p.1 p.2 ≤ t
          · have ht0 : 0 ≤ t := le_trans (le_trans hp.1.1 (le_max_left _ _)) hmax
            have h1 : p.1 ≤ t := le_trans (le_max_left _ _) hmax
            have h2 : p.2 ≤ t := le_trans (le_max_right _ _) hmax
            simp [show t ∈ Set.Ici (0 : ℝ) from ht0, show t ∈ Set.Ici (max p.1 p.2) from hmax, h1, h2]
            ring
          · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (max p.1 p.2) from hmax)]
            have hnot : ¬ (p.1 ≤ t ∧ p.2 ≤ t) := fun h => hmax (max_le h.1 h.2)
            by_cases ht0 : 0 ≤ t <;> simp [show (t ∈ Set.Ici (0 : ℝ)) ↔ 0 ≤ t from Iff.rfl, ht0, hnot]
        rw [hstep]
        have hsub_A : ∫ t in Set.Ici (max p.1 p.2), renewalG ((t - p.1) / w) * renewalG ((t - p.2) / w) =
            w * renewalA (|p.2 - p.1| / w) := by
          have htr : ∫ t in Set.Ici (max p.1 p.2), renewalG ((t - p.1) / w) * renewalG ((t - p.2) / w) =
              ∫ u in Set.Ici (0 : ℝ),
                renewalG ((max p.1 p.2 + u - p.1) / w) * renewalG ((max p.1 p.2 + u - p.2) / w) := by
            rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
            have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
              (fun t => Set.indicator (Set.Ici (max p.1 p.2))
                (fun t => renewalG ((t - p.1) / w) * renewalG ((t - p.2) / w)) t) (max p.1 p.2)
            rw [← h1]; congr 1; ext u
            have hiff : max p.1 p.2 ≤ max p.1 p.2 + u ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
            by_cases hu : 0 ≤ u
            · simp [show u ∈ Set.Ici (0 : ℝ) from hu, show max p.1 p.2 + u ∈ Set.Ici (max p.1 p.2) from hiff.mpr hu]
            · simp [show u ∉ Set.Ici (0 : ℝ) from hu, show max p.1 p.2 + u ∉ Set.Ici (max p.1 p.2) from fun h => hu (hiff.mp h)]
          rw [htr]
          have hsc' : ∫ u in Set.Ici (0 : ℝ),
              renewalG ((max p.1 p.2 + u - p.1) / w) * renewalG ((max p.1 p.2 + u - p.2) / w) =
              w * ∫ s in Set.Ici (0 : ℝ),
                renewalG ((max p.1 p.2 + w * s - p.1) / w) * renewalG ((max p.1 p.2 + w * s - p.2) / w) := by
            rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
            have h1 := Measure.integral_comp_mul_left
              (fun u => Set.indicator (Set.Ici (0 : ℝ))
                (fun u => renewalG ((max p.1 p.2 + u - p.1) / w) * renewalG ((max p.1 p.2 + u - p.2) / w)) u) w
            rw [abs_of_pos (inv_pos.mpr hw), smul_eq_mul] at h1
            have h2 : (fun s => Set.indicator (Set.Ici (0 : ℝ))
                (fun u => renewalG ((max p.1 p.2 + u - p.1) / w) * renewalG ((max p.1 p.2 + u - p.2) / w)) (w * s)) =
                Set.indicator (Set.Ici (0 : ℝ))
                  (fun s => renewalG ((max p.1 p.2 + w * s - p.1) / w) * renewalG ((max p.1 p.2 + w * s - p.2) / w)) := by
              ext s
              have hiff : 0 ≤ w * s ↔ 0 ≤ s := mul_nonneg_iff_of_pos_left hw
              by_cases hs : 0 ≤ s
              · simp [show s ∈ Set.Ici (0 : ℝ) from hs, show w * s ∈ Set.Ici (0 : ℝ) from hiff.mpr hs]
              · simp [show s ∉ Set.Ici (0 : ℝ) from hs, show w * s ∉ Set.Ici (0 : ℝ) from fun h => hs (hiff.mp h)]
            rw [h2] at h1
            have h3 := congrArg (w * ·) h1
            field_simp [hwne] at h3 ⊢; linarith
          rw [hsc']; congr 1; unfold renewalA
          rcases le_total p.1 p.2 with hle | hge
          · rw [max_eq_right hle, abs_of_nonneg (by linarith)]
            congr 1; ext s
            have h1 : (p.2 + w * s - p.1) / w = s + (p.2 - p.1) / w := by field_simp [hwne]; ring
            have h2 : (p.2 + w * s - p.2) / w = s := by field_simp [hwne]; ring
            rw [h1, h2, mul_comm]
          · rw [max_eq_left hge, abs_of_nonpos (by linarith)]
            congr 1; ext s
            have h1 : (p.1 + w * s - p.1) / w = s := by field_simp [hwne]; ring
            have h2 : (p.1 + w * s - p.2) / w = s + -(p.2 - p.1) / w := by field_simp [hwne]; ring
            rw [h1, h2]
        rw [hsub_A]; ring
      rw [Measure.prod_restrict,
        MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hinner_A,
        ← Measure.prod_restrict]
      have hA_prod_int : Integrable (fun p : ℝ × ℝ => (w / 4) * renewalA (|p.2 - p.1| / w) * φ p.1 * φ p.2)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
        refine ((hφ_int.abs.integrableOn.mul_prod hφ_int.abs.integrableOn).const_mul (w / 12)).mono' ?_ ?_
        · exact (((measurable_const.mul (renewalA_measurable.comp ((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).div_const w))).mul
            (hφ_meas.comp measurable_fst)).mul (hφ_meas.comp measurable_snd)).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w / 4)]
          have hA3 := renewalA_abs_le_third (div_nonneg (abs_nonneg (p.2 - p.1)) (le_of_lt hw))
          have hnn : 0 ≤ (w / 4) * (|φ p.1| * |φ p.2|) :=
            mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          nlinarith
      rw [MeasureTheory.integral_prod _ hA_prod_int]
      -- Split `∫ x, ∫ y` into `x ≤ y` and `y < x` (symmetric!)
      have hsym_split : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
            (w / 4) * renewalA (|y - x| / w) * φ x * φ y) =
          ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
            if x ≤ y then ((w / 2) * renewalA ((y - x) / w)) * φ x * φ y else 0 := by
        have h1 : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then (w / 4) * renewalA (|p.2 - p.1| / w) * φ p.1 * φ p.2 else 0)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          (hA_prod_int.indicator (measurableSet_le measurable_fst measurable_snd)).congr
            (Filter.Eventually.of_forall (fun p => by by_cases h : p.1 ≤ p.2 <;> simp [Set.indicator, h]))
        have h2 : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then (w / 4) * renewalA (|p.2 - p.1| / w) * φ p.1 * φ p.2 else 0)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          (hA_prod_int.indicator (measurableSet_lt measurable_snd measurable_fst)).congr
            (Filter.Eventually.of_forall (fun p => by by_cases h : p.2 < p.1 <;> simp [Set.indicator, h]))
        have hswap : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              if y < x then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0) =
            ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              if x ≤ y then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0 := by
          rw [MeasureTheory.integral_integral_swap h2]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
          refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
          have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by rw [MeasureTheory.ae_iff]; simp
          filter_upwards [hne] with x hx _
          by_cases hlt : y < x
          · simp only [hlt, le_of_lt hlt, ↓reduceIte, abs_sub_comm]; ring
          · have hge : ¬ (y ≤ x) := fun h => hlt (lt_of_le_of_ne h (Ne.symm hx))
            simp [hlt, hge]
        have hadd : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              (w / 4) * renewalA (|y - x| / w) * φ x * φ y) =
            (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              if x ≤ y then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0) +
            (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              if y < x then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0) := by
          rw [← MeasureTheory.integral_add h1.integral_prod_left h2.integral_prod_left]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
          have hA_y : IntegrableOn (fun y => (w / 4) * renewalA (|y - x| / w) * φ x * φ y) (Set.Icc (0 : ℝ) 1) volume := by
            refine (hφ_int.abs.const_mul ((w / 12) * |φ x|)).integrableOn.mono' ?_ ?_
            · exact (((measurable_const.mul (renewalA_measurable.comp ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).div_const w))).mul
                measurable_const).mul hφ_meas).aestronglyMeasurable
            · filter_upwards with y
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w / 4)]
              have hA3 := renewalA_abs_le_third (div_nonneg (abs_nonneg (y - x)) (le_of_lt hw))
              have hnn : 0 ≤ (w / 4) * (|φ x| * |φ y|) :=
                mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              nlinarith
          have hya : IntegrableOn (fun y => if x ≤ y then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0) (Set.Icc (0 : ℝ) 1) volume :=
            (hA_y.indicator (measurableSet_Ici : MeasurableSet (Set.Ici x))).congr
              (Filter.Eventually.of_forall (fun y => by by_cases h : x ≤ y <;> simp [Set.indicator, h]))
          have hyb : IntegrableOn (fun y => if y < x then (w / 4) * renewalA (|y - x| / w) * φ x * φ y else 0) (Set.Icc (0 : ℝ) 1) volume :=
            (hA_y.indicator (measurableSet_Iio : MeasurableSet (Set.Iio x))).congr
              (Filter.Eventually.of_forall (fun y => by by_cases h : y < x <;> simp [Set.indicator, h]))
          rw [← MeasureTheory.integral_add hya hyb]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
          by_cases h : x ≤ y
          · simp [h, not_lt.mpr h]
          · simp [h, not_le.mp h]
        rw [hadd, hswap, ← two_mul, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
        split_ifs with hxy
        · rw [abs_of_nonneg (by linarith)]; ring
        · ring
      rw [hsym_split]
      exact double_integral_kernel_eq_autocorr hφ_meas hφ_int hφ_sq hφ_supp
        (K := fun s => (w / 2) * renewalA (s / w))
        (measurable_const.mul (renewalA_measurable.comp (measurable_id.div_const w)))
        (by positivity : 0 ≤ w / 6)
        (fun s hs => by
          rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
          have hA3 := renewalA_abs_le_third (div_nonneg hs.1 (le_of_lt hw))
          nlinarith)
    -- Combine the 4 integrals over `Ioo 0 1`
    have hint_Ioo : ∀ (K : ℝ → ℝ), Measurable K → (∃ B ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |K s| ≤ B) →
        IntegrableOn (fun s => K s * autocorr φ s) (Set.Ioo (0 : ℝ) 1) volume := by
      intro K hK ⟨B, hB, hKB⟩
      refine (integrableOn_const (C := B * ∫ x, (φ x) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
        (hK.aestronglyMeasurable.mul (autocorr_continuous hφ_int hφ_sq).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKB s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (autocorr_abs_le_energy hφ_int hφ_sq s)
        (abs_nonneg _) hB
    have hI_g := hint_Ioo (fun s => (w / 2) * renewalG (s / w))
      (measurable_const.mul (renewalG_measurable.comp (measurable_id.div_const w)))
      ⟨w / 2, by positivity, fun s hs => by
        rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
        have h1 := renewalG_abs_le_one (div_nonneg hs.1 (le_of_lt hw)); nlinarith⟩
    have hI_A := hint_Ioo (fun s => (w / 2) * renewalA (s / w))
      (measurable_const.mul (renewalA_measurable.comp (measurable_id.div_const w)))
      ⟨w / 6, by positivity, fun s hs => by
        rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
        have h1 := renewalA_abs_le_third (div_nonneg hs.1 (le_of_lt hw)); nlinarith⟩
    have hI_c := hint_Ioo (fun _ => -w) measurable_const
      ⟨w, le_of_lt hw, fun _ _ => by rw [abs_neg, abs_of_pos hw]⟩
    have hI_G1 := hint_Ioo (fun s => -w * renewalG1 (s / w))
      (measurable_const.mul (renewalG1_measurable.comp (measurable_id.div_const w)))
      ⟨1, by norm_num, fun s hs => by
        rw [abs_mul, abs_neg, abs_of_pos hw]
        have h1 := mul_le_mul_of_nonneg_left (hG1_bd s hs) (le_of_lt hw)
        field_simp [hwne] at h1; linarith⟩
    have hcomb_Ioo :
        (∫ s in Set.Ioo (0 : ℝ) 1, ((w / 2) * renewalA (s / w)) * autocorr φ s) +
        ((∫ s in Set.Ioo (0 : ℝ) 1, ((w / 2) * renewalG (s / w)) * autocorr φ s) +
         (∫ s in Set.Ioo (0 : ℝ) 1, (-w) * autocorr φ s) +
         (∫ s in Set.Ioo (0 : ℝ) 1, (-w * renewalG1 (s / w)) * autocorr φ s)) =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) -
            w - w * renewalG1 (s / w)) * autocorr φ s := by
      have hI_gc : IntegrableOn (fun s => (w / 2) * renewalG (s / w) * autocorr φ s + (-w) * autocorr φ s)
          (Set.Ioo (0 : ℝ) 1) volume := hI_g.add hI_c
      have hI_gcG1 : IntegrableOn (fun s => ((w / 2) * renewalG (s / w) * autocorr φ s + (-w) * autocorr φ s) +
          (-w) * renewalG1 (s / w) * autocorr φ s) (Set.Ioo (0 : ℝ) 1) volume := hI_gc.add hI_G1
      rw [← MeasureTheory.integral_add hI_g hI_c,
          ← MeasureTheory.integral_add hI_gc hI_G1,
          ← MeasureTheory.integral_add hI_A hI_gcG1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    rw [hT1, hT22, hT3sq, hT12, hT13, hT23]
    linarith
  -- Apply `hsingle` to `ρ` and `ρ_bar := fun x => ρ (1 - x)`
  let ρ_bar : ℝ → ℝ := fun x => ρ (1 - x)
  have hρb_meas : Measurable ρ_bar := hρ_meas.comp (measurable_const.sub measurable_id)
  have hρb_int : Integrable ρ_bar volume := hρ_int.comp_sub_left 1
  have hρb_sq : Integrable (fun x => (ρ_bar x) ^ 2) volume := hρ_sq.comp_sub_left 1
  have hρb_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ_bar x = 0 := fun x hx =>
    hρ_supp (1 - x) (fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩)
  have hs1 := hsingle ρ hρ_meas hρ_int hρ_sq hρ_supp
  have hs2 := hsingle ρ_bar hρb_meas hρb_int hρb_sq hρb_supp
  simp_rw [show ∀ s, autocorr ρ_bar s = autocorr ρ s from fun s => autocorr_rev s] at hs2
  -- Term 6: `1 - ∫_{Icc 0 1} (psiF3 ρ)^2 - ∫_{Icc 0 1} (psiF3 ρ_bar)^2 = ∫_{Ioo 0 1} (2 s) * autocorr ρ s`
  have hT6 : 1 - (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ t) ^ 2) -
      (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ_bar t) ^ 2) =
      ∫ s in Set.Ioo (0 : ℝ) 1, (2 * s) * autocorr ρ s := by
    have hmass_Icc : ∫ x in Set.Icc (0 : ℝ) 1, ρ x = 1 := by
      rw [← integral_indicator measurableSet_Icc]
      have heq : Set.indicator (Set.Icc (0 : ℝ) 1) ρ = ρ := by
        ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hρ_supp]
      rw [heq, hρ_mass]
    let A : ℝ → ℝ := fun t => ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then ρ x else 0
    let B : ℝ → ℝ := fun t => ∫ x in Set.Icc (0 : ℝ) 1, if t ≤ x then ρ x else 0
    have hAB_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t + B t = 1 := by
      intro t _
      have ha : IntegrableOn (fun x => if x ≤ t then ρ x else 0) (Set.Icc (0 : ℝ) 1) volume :=
        (hρ_int.integrableOn.indicator (measurableSet_Iic : MeasurableSet (Set.Iic t))).congr
          (Filter.Eventually.of_forall (fun x => by by_cases h : x ≤ t <;> simp [Set.indicator, h]))
      have hb : IntegrableOn (fun x => if t ≤ x then ρ x else 0) (Set.Icc (0 : ℝ) 1) volume :=
        (hρ_int.integrableOn.indicator (measurableSet_Ici : MeasurableSet (Set.Ici t))).congr
          (Filter.Eventually.of_forall (fun x => by by_cases h : t ≤ x <;> simp [Set.indicator, h]))
      dsimp only [A, B]
      rw [← MeasureTheory.integral_add ha hb]
      conv_rhs => rw [← hmass_Icc]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx _
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [le_of_lt hlt, not_le.mpr hlt]
      · simp [not_le.mpr hgt, le_of_lt hgt]
    have hF3_bar : ∀ t ∈ Set.Icc (0 : ℝ) 1, psiF3 ρ_bar t = -A (1 - t) := by
      intro t ht
      unfold psiF3
      simp only [ht.2, ↓reduceIte]
      congr 1
      dsimp only [A, ρ_bar]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun x : ℝ => Set.indicator (Set.Icc (0 : ℝ) 1) (fun u => if u ≤ 1 - t then ρ u else 0) x) volume (1 : ℝ)
      rw [← hsub]
      congr 1; ext x
      have hmem : (1 - x ∈ Set.Icc (0 : ℝ) 1) ↔ (x ∈ Set.Icc (0 : ℝ) 1) := by
        constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
      have hineq : (1 - x ≤ 1 - t) ↔ (t ≤ x) := by constructor <;> intro h <;> linarith
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [hx, hmem.mpr hx, hineq]
      · simp [hx, show 1 - x ∉ Set.Icc (0 : ℝ) 1 from fun h => hx (hmem.mp h)]
    have hbar_sq : ∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ_bar t) ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, (A t) ^ 2 := by
      have h1 : ∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ_bar t) ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, (A (1 - t)) ^ 2 := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
        rw [hF3_bar t ht, neg_sq]
      rw [h1, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun t : ℝ => Set.indicator (Set.Icc (0 : ℝ) 1) (fun u => (A u) ^ 2) t) volume (1 : ℝ)
      rw [← hsub]
      congr 1; ext t
      have hmem : (1 - t ∈ Set.Icc (0 : ℝ) 1) ↔ (t ∈ Set.Icc (0 : ℝ) 1) := by
        constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simp [ht, hmem.mpr ht]
      · simp [ht, show 1 - t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht (hmem.mp h)]
    have hB_sq : ∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ t) ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, (B t) ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      simp [psiF3, ht.2, B]
    have hB_int : IntegrableOn (fun t => (B t) ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
      have h := (psiF3_integrableOn_Ici hρ_meas hρ_int).2.mono_set (fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => ht.1)
      refine h.congr_fun (fun t ht => ?_) measurableSet_Icc
      simp [psiF3, ht.2, B]
    have hA_int : IntegrableOn (fun t => (A t) ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
      have h := (psiF3_integrableOn_Ici hρb_meas hρb_int).2.mono_set (fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => ht.1)
      have h1 : IntegrableOn (fun t => (A (1 - t)) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
        h.congr_fun (fun t ht => by dsimp only; rw [hF3_bar t ht, neg_sq]) measurableSet_Icc
      have h2 := (integrable_indicator_iff measurableSet_Icc |>.mpr h1).comp_sub_left (1 : ℝ)
      rw [← integrable_indicator_iff measurableSet_Icc]
      refine h2.congr (Filter.Eventually.of_forall (fun t => ?_))
      have hmem : (1 - t ∈ Set.Icc (0 : ℝ) 1) ↔ (t ∈ Set.Icc (0 : ℝ) 1) := by
        constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simp [ht, hmem.mpr ht]
      · simp [ht, show 1 - t ∉ Set.Icc (0 : ℝ) 1 from fun h => ht (hmem.mp h)]
    have h1_Icc : (1 : ℝ) = ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) := by simp
    have h1mB : IntegrableOn (fun t => 1 - (B t) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hB_int
    have hsub1 : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ)) - (∫ t in Set.Icc (0 : ℝ) 1, (B t) ^ 2) =
        ∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2) :=
      (MeasureTheory.integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne)) hB_int).symm
    have hsub2 : (∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2)) - (∫ t in Set.Icc (0 : ℝ) 1, (A t) ^ 2) =
        ∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2 - (A t) ^ 2) :=
      (MeasureTheory.integral_sub h1mB hA_int).symm
    have hcombine : 1 - (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ t) ^ 2) -
        (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ_bar t) ^ 2) =
        ∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2 - (A t) ^ 2) := by
      calc 1 - (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ t) ^ 2) - (∫ t in Set.Icc (0 : ℝ) 1, (psiF3 ρ_bar t) ^ 2)
          = (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ)) - (∫ t in Set.Icc (0 : ℝ) 1, (B t) ^ 2) -
              (∫ t in Set.Icc (0 : ℝ) 1, (A t) ^ 2) := by rw [← h1_Icc, hB_sq, hbar_sq]
        _ = (∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2)) - (∫ t in Set.Icc (0 : ℝ) 1, (A t) ^ 2) := by rw [hsub1]
        _ = ∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2 - (A t) ^ 2) := hsub2
    rw [hcombine]
    have h2AB : ∫ t in Set.Icc (0 : ℝ) 1, (1 - (B t) ^ 2 - (A t) ^ 2) =
        ∫ t in Set.Icc (0 : ℝ) 1, 2 * (A t * B t) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      have hs := hAB_sum t ht
      nlinarith
    rw [h2AB]
    let H : ℝ → ℝ × ℝ → ℝ := fun t p => if p.1 ≤ t ∧ t ≤ p.2 then 2 * ρ p.1 * ρ p.2 else 0
    have hH_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 * (A t * B t) = ∫ p in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), H t p ∂(volume.prod volume) := by
      intro t _
      rw [← Measure.prod_restrict, MeasureTheory.integral_prod (f := H t)]
      · dsimp only [A, B]
        rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
        simp only [H]
        by_cases h1 : x ≤ t <;> by_cases h2 : t ≤ y <;> simp [h1, h2]
        ring
      · refine ((hρ_int.abs.integrableOn.mul_prod hρ_int.abs.integrableOn).const_mul 2).mono' ?_ ?_
        · exact (Measurable.ite
            ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_const measurable_snd))
            ((measurable_const.mul (hρ_meas.comp measurable_fst)).mul (hρ_meas.comp measurable_snd))
            measurable_const).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs]; simp only [H]
          split_ifs
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf; exact le_refl _
          · rw [abs_zero]; positivity
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hH_eq]
    have hH_prod : Integrable (Function.uncurry H)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
      have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => (2 : ℝ) * (|ρ q.2.1| * |ρ q.2.2|))
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) :=
        (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
          (hρ_int.abs.integrableOn.mul_prod hρ_int.abs.integrableOn)
      refine hdom.mono' ?_ ?_
      · exact (Measurable.ite
          ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
            (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)))
          ((measurable_const.mul (hρ_meas.comp (measurable_fst.comp measurable_snd))).mul
            (hρ_meas.comp (measurable_snd.comp measurable_snd)))
          measurable_const).aestronglyMeasurable
      · filter_upwards with q
        rw [Real.norm_eq_abs]; simp only [Function.uncurry, H]
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf; exact le_refl _
        · rw [abs_zero]; positivity
    simp_rw [← Measure.prod_restrict]
    rw [MeasureTheory.integral_integral_swap hH_prod]
    have hinner_t : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
        (∫ t in Set.Icc (0 : ℝ) 1, H t p) =
        if p.1 ≤ p.2 then (2 * (p.2 - p.1)) * ρ p.1 * ρ p.2 else 0 := by
      intro p hp
      simp only [H]
      by_cases hle : p.1 ≤ p.2
      · simp only [hle, ↓reduceIte]
        have heq : (∫ t in Set.Icc (0 : ℝ) 1, if p.1 ≤ t ∧ t ≤ p.2 then 2 * ρ p.1 * ρ p.2 else 0) =
            ∫ _ in Set.Icc p.1 p.2, (2 * ρ p.1 * ρ p.2) := by
          rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht12 : t ∈ Set.Icc p.1 p.2
          · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp.1.1 ht12.1, le_trans ht12.2 hp.2.2⟩
            simp [ht01, ht12, ht12.1, ht12.2]
          · simp only [Set.indicator_of_notMem ht12]
            by_cases ht01 : t ∈ Set.Icc (0 : ℝ) 1
            · simp [ht01, show ¬(p.1 ≤ t ∧ t ≤ p.2) from ht12]
            · simp [ht01]
        rw [heq, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hle]
        ring
      · simp only [hle, ↓reduceIte]
        have h0 : ∀ t : ℝ, ¬(p.1 ≤ t ∧ t ≤ p.2) := fun t h => hle (le_trans h.1 h.2)
        simp [h0]
    rw [Measure.prod_restrict,
      MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hinner_t,
      ← Measure.prod_restrict, MeasureTheory.integral_prod]
    · exact double_integral_kernel_eq_autocorr hρ_meas hρ_int hρ_sq hρ_supp
        (K := fun s => 2 * s) (measurable_const.mul measurable_id)
        (by norm_num : (0 : ℝ) ≤ 2) (fun s hs => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs.1]; linarith [hs.2])
    · refine ((hρ_int.abs.integrableOn.mul_prod hρ_int.abs.integrableOn).const_mul 2).mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
          (((measurable_const.mul (measurable_snd.sub measurable_fst)).mul (hρ_meas.comp measurable_fst)).mul
            (hρ_meas.comp measurable_snd))
          measurable_const).aestronglyMeasurable
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        rw [Real.norm_eq_abs]; split_ifs with hle
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
          nlinarith [hp.1.1, hp.2.2, mul_nonneg (abs_nonneg (ρ p.1)) (abs_nonneg (ρ p.2))]
        · rw [abs_zero]; positivity
  -- Assemble `1 - hs1 - hs2` using `hT6` and combine the `Ioo 0 1` integrals!
  have hI_2s : IntegrableOn (fun s => (2 * s) * autocorr ρ s) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := 2 * ∫ x, (ρ x) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
      ((measurable_const.mul measurable_id).aestronglyMeasurable.mul (autocorr_continuous hρ_int hρ_sq).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (le_of_lt hs.1)]
    have h1 := autocorr_abs_le_energy hρ_int hρ_sq s
    have h2 : 0 ≤ ∫ x, (ρ x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    nlinarith [hs.2, abs_nonneg (autocorr ρ s)]
  have hI_rest : IntegrableOn (fun s =>
      ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w - w * renewalG1 (s / w)) * autocorr ρ s)
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (w / 2 + w / 6 + w + 1) * ∫ x, (ρ x) ^ 2)
      (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
    · exact (((((measurable_const.mul (renewalG_measurable.comp (measurable_id.div_const w))).add
        (measurable_const.mul (renewalA_measurable.comp (measurable_id.div_const w)))).sub
        measurable_const).sub
        (measurable_const.mul (renewalG1_measurable.comp (measurable_id.div_const w)))).aestronglyMeasurable.mul
        (autocorr_continuous hρ_int hρ_sq).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have hG := renewalG_abs_le_one (div_nonneg (le_of_lt hs.1) (le_of_lt hw))
      have hA := renewalA_abs_le_third (div_nonneg (le_of_lt hs.1) (le_of_lt hw))
      have hG1 : |w * renewalG1 (s / w)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hw]
        unfold renewalG1
        have h0 : 0 ≤ s / w := div_nonneg (le_of_lt hs.1) (le_of_lt hw)
        have hle1 : |∫ z in (0 : ℝ)..(s / w), renewalG z| ≤ 1 / w := by
          calc |∫ z in (0 : ℝ)..(s / w), renewalG z|
              = ‖∫ z in (0 : ℝ)..(s / w), renewalG z‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ z in (0 : ℝ)..(s / w), ‖renewalG z‖ := intervalIntegral.norm_integral_le_integral_norm h0
            _ ≤ ∫ z in (0 : ℝ)..(s / w), (1 : ℝ) :=
                intervalIntegral.integral_mono_on h0 (renewalG_intervalIntegrable (le_refl 0) h0).norm
                  intervalIntegrable_const (fun z hz => by rw [Real.norm_eq_abs]; exact renewalG_abs_le_one hz.1)
            _ = s / w := by simp
            _ ≤ 1 / w := div_le_div_of_nonneg_right (le_of_lt hs.2) (le_of_lt hw)
        have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hw)
        field_simp [hwne] at this; linarith
      have htri : |(w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w - w * renewalG1 (s / w)| ≤
          w / 2 + w / 6 + w + 1 := by
        have h1 : |(w / 2) * renewalG (s / w)| ≤ w / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]; nlinarith
        have h2 : |(w / 2) * renewalA (s / w)| ≤ w / 6 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]; nlinarith
        have h3 := abs_add_le ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w) (-(w * renewalG1 (s / w)))
        have h4 := abs_add_le ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w)) (-w)
        have h5 := abs_add_le ((w / 2) * renewalG (s / w)) ((w / 2) * renewalA (s / w))
        rw [abs_neg] at h3 h4; rw [abs_of_pos hw] at h4
        have heq1 : ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w) + -(w * renewalG1 (s / w)) =
            (w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w - w * renewalG1 (s / w) := by ring
        have heq2 : (w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) + -w =
            (w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w := by ring
        rw [heq1] at h3; rw [heq2] at h4; linarith
      exact mul_le_mul htri (autocorr_abs_le_energy hρ_int hρ_sq s) (abs_nonneg _) (by positivity)
  have hcombine :
      (∫ s in Set.Ioo (0 : ℝ) 1, (2 * s) * autocorr ρ s) -
      2 * (∫ s in Set.Ioo (0 : ℝ) 1,
        ((w / 2) * renewalG (s / w) + (w / 2) * renewalA (s / w) - w - w * renewalG1 (s / w)) * autocorr ρ s) =
      ∫ s in Set.Ioo (0 : ℝ) 1, w * renewalH (s / w) * autocorr ρ s := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hI_2s (hI_rest.const_mul 2)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
    unfold renewalH
    field_simp [hwne]; ring
  linarith

/-! ## Section 4: Paper 78 Proposition 4.2 (Signed Multi-Atom Dual Lower Bound) -/

/-- One-end covering lower bound: for compactly supported `e_i` on `[0, T]` (`T ≥ 1`) satisfying
`∑_i p_i ∫ x, φ_i(x) e_i(u + x) ≥ 0` for all `u ∈ [0, T]`,
`- ∑_i p_i ∫_{t ≥ 0} ψ_{w, φ_i}(t)^2 ≤ ∑_i p_i ∫_{t ∈ [0, T]} (2 e_i(t) + e_i(t)^2)`. -/
lemma one_end_covering_dual_lb
    {K : ℕ} {p : Fin K → ℝ} {T w : ℝ} (hT : 1 ≤ T) (hw : 0 < w)
    (hp : ∀ i, 0 ≤ p i)
    {φ e : Fin K → ℝ → ℝ}
    (hφ_meas : ∀ i, 0 < p i → Measurable (φ i))
    (hφ_int : ∀ i, 0 < p i → Integrable (φ i) volume)
    (hφ_sq : ∀ i, 0 < p i → Integrable (fun x => (φ i x) ^ 2) volume)
    (hφ_supp : ∀ i, 0 < p i → ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → φ i x = 0)
    (hφ_mass : ∀ i, 0 < p i → ∫ x, φ i x = 1)
    (he_meas : ∀ i, 0 < p i → Measurable (e i))
    (he_int : ∀ i, 0 < p i → Integrable (e i) volume)
    (he_sq : ∀ i, 0 < p i → Integrable (fun t => (e i t) ^ 2) volume)
    (he_supp : ∀ i, 0 < p i → ∀ t, t ∉ Set.Icc (0 : ℝ) T → e i t = 0)
    (hcov : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ i, p i * ∫ x, φ i x * e i (u + x)) :
    -(∑ i, p i * ∫ t in Set.Ici (0 : ℝ), (psiDual w (φ i) t) ^ 2) ≤
      ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2) := by
  -- Step 1: Pointwise completion of the square on `Ici 0`:
  -- `-(psiDual)^2 ≤ 2 e + e^2 - 2 e (1 + psiDual)`
  have hsq_lb : ∀ i, 0 < p i →
      (∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t)) -
      (∫ t in Set.Ici (0 : ℝ), (psiDual w (φ i) t) ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2) := by
    intro i hpi
    have hψ := psiDual_integrableOn_Ici hw (hφ_meas i hpi) (hφ_int i hpi) (hφ_sq i hpi)
    have heIci : IntegrableOn (e i) (Set.Ici (0 : ℝ)) volume := (he_int i hpi).integrableOn
    have he2Ici : IntegrableOn (fun t => (e i t) ^ 2) (Set.Ici (0 : ℝ)) volume := (he_sq i hpi).integrableOn
    have heψ_int : IntegrableOn (fun t => e i t * psiDual w (φ i) t) (Set.Ici (0 : ℝ)) volume := by
      refine ((he2Ici.add hψ.2).div_const 2).mono' (heIci.aestronglyMeasurable.mul hψ.1.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|e i t| - |psiDual w (φ i) t|), sq_abs (e i t), sq_abs (psiDual w (φ i) t)]
    have hT_to_Ici : ∀ (f : ℝ → ℝ), (∀ t, t ∉ Set.Icc (0 : ℝ) T → f t = 0) →
        ∫ t in Set.Icc (0 : ℝ) T, f t = ∫ t in Set.Ici (0 : ℝ), f t := by
      intro f hf
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ici]
      congr 1; ext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) T
      · simp [ht, show t ∈ Set.Ici (0 : ℝ) from ht.1]
      · simp only [Set.indicator_of_notMem ht]
        by_cases ht0 : 0 ≤ t
        · simp [show t ∈ Set.Ici (0 : ℝ) from ht0, hf t ht]
        · simp [show t ∉ Set.Ici (0 : ℝ) from ht0]
    have hrew1 : ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t) =
        ∫ t in Set.Ici (0 : ℝ), 2 * e i t * (1 + psiDual w (φ i) t) :=
      hT_to_Ici _ (fun t ht => by simp [he_supp i hpi t ht])
    have hrew2 : ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2) =
        ∫ t in Set.Ici (0 : ℝ), (2 * e i t + (e i t) ^ 2) :=
      hT_to_Ici _ (fun t ht => by simp [he_supp i hpi t ht])
    rw [hrew1, hrew2]
    have hprod_int : IntegrableOn (fun t => 2 * e i t * (1 + psiDual w (φ i) t)) (Set.Ici (0 : ℝ)) volume := by
      have heq : (fun t => 2 * e i t * (1 + psiDual w (φ i) t)) =
          fun t => 2 * e i t + 2 * (e i t * psiDual w (φ i) t) := by ext t; ring
      rw [heq]; exact (heIci.const_mul 2).add (heψ_int.const_mul 2)
    rw [← MeasureTheory.integral_sub hprod_int hψ.2]
    refine MeasureTheory.setIntegral_mono_on (hprod_int.sub hψ.2) ((heIci.const_mul 2).add he2Ici)
      measurableSet_Ici (fun t _ => ?_)
    nlinarith [sq_nonneg (e i t - psiDual w (φ i) t)]
  -- Step 2: Evaluate `∫_{Icc 0 T} 2 e_i (1 + psiDual w φ_i)` via `two_mul_one_add_psiDual` + Fubini!
  have hcross_eq : ∀ i, 0 < p i →
      ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t) =
        w * (∫ x, φ i x * e i (0 + x)) +
        ∫ u in Set.Icc (0 : ℝ) T, renewalR (u / w) * (∫ x, φ i x * e i (u + x)) := by
    intro i hpi
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) T,
        2 * e i t * (1 + psiDual w (φ i) t) =
        w * (φ i t * e i t) +
        e i t * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * φ i x else 0) := by
      intro t ht
      have h2 := two_mul_one_add_psiDual (w := w) (hφ_int i hpi) (hφ_supp i hpi) (hφ_mass i hpi) ht.1
      calc 2 * e i t * (1 + psiDual w (φ i) t)
          = e i t * (2 * (1 + psiDual w (φ i) t)) := by ring
        _ = e i t * (w * φ i t + ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * φ i x else 0) := by rw [h2]
        _ = w * (φ i t * e i t) + e i t * (∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * φ i x else 0) := by ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr]
    have hterm1_int : IntegrableOn (fun t => w * (φ i t * e i t)) (Set.Icc (0 : ℝ) T) volume :=
      ((integrable_mul_of_sq_integrable (hφ_int i hpi) (he_int i hpi) (hφ_sq i hpi) (he_sq i hpi)).const_mul w).integrableOn
    have hterm2_prod : Integrable (fun q : ℝ × ℝ =>
          if q.2 ≤ q.1 then e i q.1 * renewalR ((q.1 - q.2) / w) * φ i q.2 else 0)
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      refine (((he_int i hpi).abs.integrableOn.mul_prod (hφ_int i hpi).abs.integrableOn).const_mul 3).mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((((he_meas i hpi).comp measurable_fst).mul
            (renewalR_measurable.comp ((measurable_fst.sub measurable_snd).div_const w))).mul
            ((hφ_meas i hpi).comp measurable_snd))
          measurable_const).aestronglyMeasurable
      · filter_upwards with q
        rw [Real.norm_eq_abs]
        split_ifs with hle
        · rw [abs_mul, abs_mul]
          have hR0 := renewalR_ge_one (div_nonneg (by linarith : 0 ≤ q.1 - q.2) (le_of_lt hw))
          have hR3 := renewalR_le_three (div_nonneg (by linarith : 0 ≤ q.1 - q.2) (le_of_lt hw))
          rw [abs_of_nonneg (by linarith : 0 ≤ renewalR ((q.1 - q.2) / w))]
          nlinarith [mul_nonneg (abs_nonneg (e i q.1)) (abs_nonneg (φ i q.2))]
        · rw [abs_zero]; positivity
    have hterm2_int : IntegrableOn
        (fun t => e i t * ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * φ i x else 0)
        (Set.Icc (0 : ℝ) T) volume := by
      refine hterm2_prod.integral_prod_left.congr (Filter.Eventually.of_forall (fun t => ?_))
      dsimp only
      symm
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
      split_ifs <;> ring
    rw [MeasureTheory.integral_add hterm1_int hterm2_int, MeasureTheory.integral_const_mul]
    congr 1
    · congr 1
      simp only [zero_add]
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) T
      · simp [ht]
      · simp [ht, he_supp i hpi t ht]
    · have hrew_lhs : (∫ t in Set.Icc (0 : ℝ) T,
          e i t * ∫ x in Set.Icc (0 : ℝ) 1, if x ≤ t then renewalR ((t - x) / w) * φ i x else 0) =
          ∫ t in Set.Icc (0 : ℝ) T, ∫ x in Set.Icc (0 : ℝ) 1,
            if x ≤ t then e i t * renewalR ((t - x) / w) * φ i x else 0 := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
        split_ifs <;> ring
      rw [hrew_lhs, MeasureTheory.integral_integral_swap hterm2_prod]
      -- Substitute `u = t - x` in the inner `t`-integral for each `x ∈ [0, 1]`
      have hinner_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (∫ t in Set.Icc (0 : ℝ) T, if x ≤ t then e i t * renewalR ((t - x) / w) * φ i x else 0) =
          ∫ u in Set.Icc (0 : ℝ) T, renewalR (u / w) * (φ i x * e i (u + x)) := by
        intro x hx
        have hfull : (∫ t in Set.Icc (0 : ℝ) T, if x ≤ t then e i t * renewalR ((t - x) / w) * φ i x else 0) =
            ∫ t, if x ≤ t then e i t * renewalR ((t - x) / w) * φ i x else 0 := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) T
          · simp [ht]
          · simp [ht, he_supp i hpi t ht]
        rw [hfull]
        have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun t : ℝ => if x ≤ t then e i t * renewalR ((t - x) / w) * φ i x else 0) x
        rw [← htr]
        rw [← integral_indicator measurableSet_Icc]
        congr 1; ext u
        have hiff : x ≤ u + x ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
        by_cases hu : u ∈ Set.Icc (0 : ℝ) T
        · simp only [Set.indicator_of_mem hu, hiff, hu.1, ↓reduceIte, add_sub_cancel_right]
          ring
        · simp only [Set.indicator_of_notMem hu, hiff]
          split_ifs with hu0
          · have huT : T < u := by by_contra hle; push Not at hle; exact hu ⟨hu0, hle⟩
            have hux : u + x ∉ Set.Icc (0 : ℝ) T := fun h => by linarith [hx.1, h.2]
            simp [he_supp i hpi (u + x) hux]
          · rfl
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner_u]
      -- Swap `x ∈ Icc 0 1` and `u ∈ Icc 0 T`
      have hux_prod : Integrable (fun p : ℝ × ℝ => renewalR (p.2 / w) * (φ i p.1 * e i (p.2 + p.1)))
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
        rw [MeasureTheory.integrable_prod_iff]
        · refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
            have hdom : IntegrableOn (fun u => 3 * |φ i x| * |e i (u + x)|) (Set.Icc (0 : ℝ) T) volume :=
              (((he_int i hpi).abs.comp_add_right x).const_mul (3 * |φ i x|)).integrableOn
            refine hdom.mono' ?_ ?_
            · exact ((renewalR_measurable.comp (measurable_id.div_const w)).aestronglyMeasurable.mul
                (aestronglyMeasurable_const.mul ((he_int i hpi).comp_add_right x).integrableOn.aestronglyMeasurable))
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hR0 := renewalR_ge_one (div_nonneg hu.1 (le_of_lt hw))
              have hR3 := renewalR_le_three (div_nonneg hu.1 (le_of_lt hw))
              rw [abs_of_nonneg (by linarith)]
              nlinarith [mul_nonneg (abs_nonneg (φ i x)) (abs_nonneg (e i (u + x)))]
          · have hdom : IntegrableOn (fun x => 3 * (∫ v, |e i v|) * |φ i x|) (Set.Icc (0 : ℝ) 1) volume :=
              ((hφ_int i hpi).abs.const_mul (3 * ∫ v, |e i v|)).integrableOn
            refine hdom.mono' ?_ ?_
            · -- Measurability via replacing `e i` by its measurable `mk`!
              let em := (he_int i hpi).aestronglyMeasurable.mk (e i)
              have hem_meas : Measurable em := (he_int i hpi).aestronglyMeasurable.measurable_mk
              have hem_ae : e i =ᵐ[volume] em := (he_int i hpi).aestronglyMeasurable.ae_eq_mk
              have hsm : StronglyMeasurable (fun x => ∫ u in Set.Icc (0 : ℝ) T,
                  ‖renewalR (u / w) * (φ i x * em (u + x))‖) :=
                (((renewalR_measurable.comp (measurable_snd.div_const w)).mul
                  ((hφ_meas i hpi).comp measurable_fst |>.mul
                    (hem_meas.comp (measurable_snd.add measurable_fst)))).norm.stronglyMeasurable.integral_prod_right)
              refine hsm.aestronglyMeasurable.congr ?_
              filter_upwards with x
              refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
              have htr : (fun u => e i (u + x)) =ᵐ[volume] (fun u => em (u + x)) :=
                (MeasureTheory.measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp hem_ae
              filter_upwards [htr] with u hu _; rw [hu]
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
              have hle1 : ∫ u in Set.Icc (0 : ℝ) T, ‖renewalR (u / w) * (φ i x * e i (u + x))‖ ≤
                  ∫ u in Set.Icc (0 : ℝ) T, 3 * |φ i x| * |e i (u + x)| := by
                refine MeasureTheory.setIntegral_mono_on ?_
                  (((he_int i hpi).abs.comp_add_right x).const_mul (3 * |φ i x|)).integrableOn measurableSet_Icc ?_
                · refine (((he_int i hpi).abs.comp_add_right x).const_mul (3 * |φ i x|)).integrableOn.mono' ?_ ?_
                  · exact ((renewalR_measurable.comp (measurable_id.div_const w)).aestronglyMeasurable.mul
                      (aestronglyMeasurable_const.mul ((he_int i hpi).comp_add_right x).integrableOn.aestronglyMeasurable)).norm
                  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
                    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul]
                    have hR0 := renewalR_ge_one (div_nonneg hu.1 (le_of_lt hw))
                    have hR3 := renewalR_le_three (div_nonneg hu.1 (le_of_lt hw))
                    rw [abs_of_nonneg (by linarith)]
                    nlinarith [mul_nonneg (abs_nonneg (φ i x)) (abs_nonneg (e i (u + x)))]
                · intro u hu
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  have hR0 := renewalR_ge_one (div_nonneg hu.1 (le_of_lt hw))
                  have hR3 := renewalR_le_three (div_nonneg hu.1 (le_of_lt hw))
                  rw [abs_of_nonneg (by linarith)]
                  nlinarith [mul_nonneg (abs_nonneg (φ i x)) (abs_nonneg (e i (u + x)))]
              have hle2 : ∫ u in Set.Icc (0 : ℝ) T, 3 * |φ i x| * |e i (u + x)| ≤
                  3 * |φ i x| * ∫ v, |e i v| := by
                rw [MeasureTheory.integral_const_mul]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc ∫ u in Set.Icc (0 : ℝ) T, |e i (u + x)|
                    ≤ ∫ u, |e i (u + x)| :=
                      MeasureTheory.setIntegral_le_integral ((he_int i hpi).abs.comp_add_right x)
                        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                  _ = ∫ v, |e i v| := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun v => |e i v|) x
              linarith
        · exact ((renewalR_measurable.comp (measurable_snd.div_const w)).mul
              (((hφ_meas i hpi).comp measurable_fst).mul
                ((he_meas i hpi).comp (measurable_snd.add measurable_fst)))).aestronglyMeasurable
      rw [MeasureTheory.integral_integral_swap hux_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [hx]
      · simp [hx, hφ_supp i hpi x hx]
  -- Step 3: Sum over `i` with weights `p i`!
  have hsum_cross_nn : 0 ≤ ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t) := by
    have heq : ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t) =
        w * (∑ i, p i * ∫ x, φ i x * e i (0 + x)) +
        ∫ u in Set.Icc (0 : ℝ) T, renewalR (u / w) * (∑ i, p i * ∫ x, φ i x * e i (u + x)) := by
      have hterm : ∀ i : Fin K,
          p i * ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t) =
          w * (p i * ∫ x, φ i x * e i (0 + x)) +
          ∫ u in Set.Icc (0 : ℝ) T, p i * (renewalR (u / w) * ∫ x, φ i x * e i (u + x)) := by
        intro i
        rcases eq_or_lt_of_le (hp i) with h0 | hpos
        · simp [← h0]
        · rw [hcross_eq i hpos, mul_add, MeasureTheory.integral_const_mul]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [← integral_finset_sum']
      · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      · intro i _
        rcases eq_or_lt_of_le (hp i) with h0 | hpos
        · simp [← h0]
        · have hdom : IntegrableOn (fun u => p i * (3 * (Real.sqrt (∫ x, (φ i x) ^ 2) * Real.sqrt (∫ t, (e i t) ^ 2))))
              (Set.Icc (0 : ℝ) T) volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
          refine hdom.mono' ?_ ?_
          · have hcont : Continuous (fun u => ∫ x, φ i x * e i (u + x)) := by
              have h1 : (fun u => ∫ x, φ i x * e i (u + x)) = fun u => ∫ x, φ i x * (fun v => e i (-v)) ((-u) - x) := by
                ext u; congr 1; ext x; simp [add_comm]
              rw [h1]
              exact (continuous_convolution_of_sq_integrable (hφ_int i hpos) (he_int i hpos).comp_neg
                (hφ_sq i hpos) (he_sq i hpos).comp_neg).comp continuous_neg
            exact (aestronglyMeasurable_const.mul
              ((renewalR_measurable.comp (measurable_id.div_const w)).aestronglyMeasurable.mul hcont.aestronglyMeasurable))
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i), abs_mul]
            have hR0 := renewalR_ge_one (div_nonneg hu.1 (le_of_lt hw))
            have hR3 := renewalR_le_three (div_nonneg hu.1 (le_of_lt hw))
            rw [abs_of_nonneg (by linarith)]
            have hcs := abs_integral_mul_le_sqrt_mul_sqrt (hφ_int i hpos) ((he_int i hpos).comp_add_left u)
              (hφ_sq i hpos) ((he_sq i hpos).comp_add_left u)
            rw [MeasureTheory.integral_add_left_eq_self (μ := volume) (fun v => (e i v) ^ 2) u] at hcs
            have hnn : 0 ≤ Real.sqrt (∫ x, (φ i x) ^ 2) * Real.sqrt (∫ v, (e i v) ^ 2) := by positivity
            have h3 : renewalR (u / w) * |∫ x, φ i x * e i (u + x)| ≤
                3 * (Real.sqrt (∫ x, (φ i x) ^ 2) * Real.sqrt (∫ v, (e i v) ^ 2)) :=
              mul_le_mul hR3 hcs (abs_nonneg _) (by norm_num)
            exact mul_le_mul_of_nonneg_left h3 (hp i)
    rw [heq]
    have h1 : 0 ≤ w * ∑ i, p i * ∫ x, φ i x * e i (0 + x) :=
      mul_nonneg (le_of_lt hw) (hcov 0 ⟨le_refl 0, by linarith⟩)
    have h2 : 0 ≤ ∫ u in Set.Icc (0 : ℝ) T, renewalR (u / w) * ∑ i, p i * ∫ x, φ i x * e i (u + x) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun u hu =>
        mul_nonneg (by linarith [renewalR_ge_one (div_nonneg hu.1 (le_of_lt hw))]) (hcov u hu))
    linarith
  have hsum_sq : (∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, 2 * e i t * (1 + psiDual w (φ i) t)) -
      (∑ i, p i * ∫ t in Set.Ici (0 : ℝ), (psiDual w (φ i) t) ^ 2) ≤
      ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hsq_lb i hpos) (le_of_lt hpos)
  linarith

/-- **Paper 78 Proposition 4.2 (Signed Multi-Atom Dual Lower Bound)**:
For any finite probability mixture of (possibly signed) `L^1 ∩ L^2` windows `ρ_i` on `[0, 1]`
with `∫ ρ_i = 1` and nonnegative mixed autocorrelation `∑_i p_i (ρ_i * ρ̃_i)(s) ≥ 0`, paired with
compactly supported excess boundary profiles `e_i, e'_i` on `[0, T]` (`T ≥ 1`) covering both ends:
`a * b ≥ 8 / 9`, where `a = ∑_i p_i ‖ρ_i‖_2^2` and
`b = 1 + ∑_i p_i ∫_0^T (2 e_i + e_i^2 + 2 e'_i + (e'_i)^2)`. -/
theorem prop_4_2_signed_dual_bound
    {K : ℕ} {p : Fin K → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {ρ e e' : Fin K → ℝ → ℝ}
    (hρ_int : ∀ i, 0 < p i → Integrable (ρ i) volume)
    (hρ_sq : ∀ i, 0 < p i → Integrable (fun x => (ρ i x) ^ 2) volume)
    (hρ_supp : ∀ i, 0 < p i → ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ i x = 0)
    (hρ_mass : ∀ i, 0 < p i → ∫ x, ρ i x = 1)
    (he_int : ∀ i, 0 < p i → Integrable (e i) volume)
    (he_sq : ∀ i, 0 < p i → Integrable (fun t => (e i t) ^ 2) volume)
    (he_supp : ∀ i, 0 < p i → ∀ t, t ∉ Set.Icc (0 : ℝ) T → e i t = 0)
    (he'_int : ∀ i, 0 < p i → Integrable (e' i) volume)
    (he'_sq : ∀ i, 0 < p i → Integrable (fun t => (e' i t) ^ 2) volume)
    (he'_supp : ∀ i, 0 < p i → ∀ t, t ∉ Set.Icc (0 : ℝ) T → e' i t = 0)
    (hR_nn : ∀ s : ℝ, 0 ≤ ∑ i, p i * autocorr (ρ i) s)
    (hcovL : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ i, p i * ∫ x, ρ i x * e i (u + x))
    (hcovR : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ i, p i * ∫ x, ρ i (1 - x) * e' i (u + x)) :
    8 / 9 ≤ (∑ i, p i * ∫ x, (ρ i x) ^ 2) *
      (1 + ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2 + 2 * e' i t + (e' i t) ^ 2)) := by
  -- Replace active `ρ i`, `e i`, `e' i` with measurable a.e.-equal representatives supported on `[0,1]` / `[0,T]`
  let ρm : Fin K → ℝ → ℝ := fun i =>
    if h : 0 < p i then Set.indicator (Set.Icc (0 : ℝ) 1) ((hρ_int i h).aestronglyMeasurable.mk (ρ i)) else 0
  let em : Fin K → ℝ → ℝ := fun i =>
    if h : 0 < p i then Set.indicator (Set.Icc (0 : ℝ) T) ((he_int i h).aestronglyMeasurable.mk (e i)) else 0
  let e'm : Fin K → ℝ → ℝ := fun i =>
    if h : 0 < p i then Set.indicator (Set.Icc (0 : ℝ) T) ((he'_int i h).aestronglyMeasurable.mk (e' i)) else 0
  have hρ_ae : ∀ i (h : 0 < p i), ρ i =ᵐ[volume] ρm i := by
    intro i h
    filter_upwards [(hρ_int i h).aestronglyMeasurable.ae_eq_mk] with x hx
    simp only [ρm, dite_eq_left h]
    by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hm, hx]
    · simp [hm, hρ_supp i h x hm]
  have he_ae : ∀ i (h : 0 < p i), e i =ᵐ[volume] em i := by
    intro i h
    filter_upwards [(he_int i h).aestronglyMeasurable.ae_eq_mk] with t ht
    simp only [em, dite_eq_left h]
    by_cases hm : t ∈ Set.Icc (0 : ℝ) T
    · simp [hm, ht]
    · simp [hm, he_supp i h t hm]
  have he'_ae : ∀ i (h : 0 < p i), e' i =ᵐ[volume] e'm i := by
    intro i h
    filter_upwards [(he'_int i h).aestronglyMeasurable.ae_eq_mk] with t ht
    simp only [e'm, dite_eq_left h]
    by_cases hm : t ∈ Set.Icc (0 : ℝ) T
    · simp [hm, ht]
    · simp [hm, he'_supp i h t hm]
  have hρm_meas : ∀ i, 0 < p i → Measurable (ρm i) := fun i h => by
    simp only [ρm, dite_eq_left h]; exact (hρ_int i h).aestronglyMeasurable.measurable_mk.indicator measurableSet_Icc
  have hem_meas : ∀ i, 0 < p i → Measurable (em i) := fun i h => by
    simp only [em, dite_eq_left h]; exact (he_int i h).aestronglyMeasurable.measurable_mk.indicator measurableSet_Icc
  have he'm_meas : ∀ i, 0 < p i → Measurable (e'm i) := fun i h => by
    simp only [e'm, dite_eq_left h]; exact (he'_int i h).aestronglyMeasurable.measurable_mk.indicator measurableSet_Icc
  have hρm_int : ∀ i, 0 < p i → Integrable (ρm i) volume := fun i h => (hρ_int i h).congr (hρ_ae i h)
  have hρm_sq : ∀ i, 0 < p i → Integrable (fun x => (ρm i x) ^ 2) volume := fun i h =>
    (hρ_sq i h).congr (by filter_upwards [hρ_ae i h] with x hx; rw [hx])
  have hρm_supp : ∀ i, 0 < p i → ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρm i x = 0 := fun i h x hx => by
    simp [ρm, dite_eq_left h, hx]
  have hρm_mass : ∀ i, 0 < p i → ∫ x, ρm i x = 1 := fun i h => by
    rw [← integral_congr_ae (hρ_ae i h)]; exact hρ_mass i h
  have hem_int : ∀ i, 0 < p i → Integrable (em i) volume := fun i h => (he_int i h).congr (he_ae i h)
  have hem_sq : ∀ i, 0 < p i → Integrable (fun t => (em i t) ^ 2) volume := fun i h =>
    (he_sq i h).congr (by filter_upwards [he_ae i h] with t ht; rw [ht])
  have hem_supp : ∀ i, 0 < p i → ∀ t, t ∉ Set.Icc (0 : ℝ) T → em i t = 0 := fun i h t ht => by
    simp [em, dite_eq_left h, ht]
  have he'm_int : ∀ i, 0 < p i → Integrable (e'm i) volume := fun i h => (he'_int i h).congr (he'_ae i h)
  have he'm_sq : ∀ i, 0 < p i → Integrable (fun t => (e'm i t) ^ 2) volume := fun i h =>
    (he'_sq i h).congr (by filter_upwards [he'_ae i h] with t ht; rw [ht])
  have he'm_supp : ∀ i, 0 < p i → ∀ t, t ∉ Set.Icc (0 : ℝ) T → e'm i t = 0 := fun i h t ht => by
    simp [e'm, dite_eq_left h, ht]
  set a : ℝ := ∑ i, p i * ∫ x, (ρ i x) ^ 2
  set b : ℝ := 1 + ∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * e i t + (e i t) ^ 2 + 2 * e' i t + (e' i t) ^ 2)
  have ha_eq : a = ∑ i, p i * autocorr (ρm i) 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · rw [autocorr_zero]; congr 1
      exact integral_congr_ae (by filter_upwards [hρ_ae i hpos] with x hx; rw [hx])
  have ha_ge_one : 1 ≤ a := by
    calc (1 : ℝ) = ∑ i, p i * 1 := by simp [hp_sum]
      _ ≤ ∑ i, p i * ∫ x, (ρ i x) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rcases eq_or_lt_of_le (hp i) with h0 | hpos
          · simp [← h0]
          · exact mul_le_mul_of_nonneg_left
              (autocorr_pos_of_mass_one (hρ_int i hpos) (hρ_sq i hpos) (hρ_supp i hpos) (hρ_mass i hpos))
              (le_of_lt hpos)
  have ha_pos : 0 < a := by linarith
  -- Choose optimal scale `w = 4 / (3 * a) > 0`
  set w : ℝ := 4 / (3 * a)
  have hw : 0 < w := by positivity
  have hwne : w ≠ 0 := ne_of_gt hw
  -- Left and right one-end bounds using `one_end_covering_dual_lb`
  have hcovL_m : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ i, p i * ∫ x, ρm i x * em i (u + x) := by
    intro u hu
    have heq : ∑ i, p i * ∫ x, ρm i x * em i (u + x) = ∑ i, p i * ∫ x, ρ i x * e i (u + x) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · congr 1; refine (integral_congr_ae ?_).symm
        have htr := (MeasureTheory.measurePreserving_add_left volume u).quasiMeasurePreserving.ae_eq_comp (he_ae i hpos)
        filter_upwards [hρ_ae i hpos, htr] with x h1 h2
        dsimp only [Function.comp_def] at h2; rw [h1, h2]
    rw [heq]; exact hcovL u hu
  have hcovR_m : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ i, p i * ∫ x, ρm i (1 - x) * e'm i (u + x) := by
    intro u hu
    have heq : ∑ i, p i * ∫ x, ρm i (1 - x) * e'm i (u + x) = ∑ i, p i * ∫ x, ρ i (1 - x) * e' i (u + x) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · congr 1; refine (integral_congr_ae ?_).symm
        have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae_eq_comp (hρ_ae i hpos)
        have h2 := (MeasureTheory.measurePreserving_add_left volume u).quasiMeasurePreserving.ae_eq_comp (he'_ae i hpos)
        filter_upwards [h1, h2] with x hx1 hx2
        dsimp only [Function.comp_def] at hx1 hx2
        rw [hx1, hx2]
    rw [heq]; exact hcovR u hu
  have hL := one_end_covering_dual_lb hT hw hp hρm_meas hρm_int hρm_sq hρm_supp hρm_mass
    hem_meas hem_int hem_sq hem_supp hcovL_m
  have hR := one_end_covering_dual_lb hT hw hp
    (φ := fun i x => ρm i (1 - x))
    (fun i h => (hρm_meas i h).comp (measurable_const.sub measurable_id))
    (fun i h => (hρm_int i h).comp_sub_left 1)
    (fun i h => (hρm_sq i h).comp_sub_left 1)
    (fun i h x hx => hρm_supp i h (1 - x) (fun h1 => hx ⟨by linarith [h1.2], by linarith [h1.1]⟩))
    (fun i h => by rw [MeasureTheory.integral_sub_left_eq_self (ρm i) volume 1]; exact hρm_mass i h)
    he'm_meas he'm_int he'm_sq he'm_supp hcovR_m
  -- Rewrite `b` in terms of `em` and `e'm`
  have hb_eq : b = 1 + (∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * em i t + (em i t) ^ 2)) +
      (∑ i, p i * ∫ t in Set.Icc (0 : ℝ) T, (2 * e'm i t + (e'm i t) ^ 2)) := by
    dsimp only [b]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · rw [← mul_add]; congr 1
      have hi1 : IntegrableOn (fun t => 2 * em i t + (em i t) ^ 2) (Set.Icc (0 : ℝ) T) volume :=
        ((hem_int i hpos).const_mul 2).integrableOn.add (hem_sq i hpos).integrableOn
      have hi2 : IntegrableOn (fun t => 2 * e'm i t + (e'm i t) ^ 2) (Set.Icc (0 : ℝ) T) volume :=
        ((he'm_int i hpos).const_mul 2).integrableOn.add (he'm_sq i hpos).integrableOn
      rw [← MeasureTheory.integral_add hi1 hi2]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [he_ae i hpos, he'_ae i hpos] with t h1 h2 _
      rw [h1, h2]; ring
  -- Combine `hL`, `hR`, and `dual_quadratic_identity`!
  have hb_ge_dual : (∑ i, p i *
      (1 - (∫ t in Set.Ici (0 : ℝ), (psiDual w (ρm i) t) ^ 2) -
           (∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρm i (1 - x)) t) ^ 2))) ≤ b := by
    have hsum1 : ∑ i, p i * (1 - (∫ t in Set.Ici (0 : ℝ), (psiDual w (ρm i) t) ^ 2) -
        (∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρm i (1 - x)) t) ^ 2)) =
        1 - (∑ i, p i * ∫ t in Set.Ici (0 : ℝ), (psiDual w (ρm i) t) ^ 2) -
            (∑ i, p i * ∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρm i (1 - x)) t) ^ 2) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hp_sum]
    linarith
  have hdual_sum : (∑ i, p i *
      (1 - (∫ t in Set.Ici (0 : ℝ), (psiDual w (ρm i) t) ^ 2) -
           (∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρm i (1 - x)) t) ^ 2))) =
      (∫ s in Set.Ioo (0 : ℝ) 1, w * renewalH (s / w) * (∑ i, p i * autocorr (ρm i) s)) -
      (w ^ 2 / 2) * a := by
    have hterm : ∀ i : Fin K,
        p i * (1 - (∫ t in Set.Ici (0 : ℝ), (psiDual w (ρm i) t) ^ 2) -
                   (∫ t in Set.Ici (0 : ℝ), (psiDual w (fun x => ρm i (1 - x)) t) ^ 2)) =
        (∫ s in Set.Ioo (0 : ℝ) 1, p i * (w * renewalH (s / w) * autocorr (ρm i) s)) -
        (w ^ 2 / 2) * (p i * autocorr (ρm i) 0) := by
      intro i
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · rw [dual_quadratic_identity (hρm_meas i hpos) (hρm_int i hpos) (hρm_sq i hpos)
          (hρm_supp i hpos) (hρm_mass i hpos) hw, mul_sub, MeasureTheory.integral_const_mul]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ha_eq]
    congr 1
    rw [← integral_finset_sum']
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    · intro i _
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · refine (integrableOn_const (C := p i * (2 + 2 * w + 2 + w + w / 3) * ∫ x, (ρm i x) ^ 2)
          (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · exact (aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.mul (renewalH_measurable.comp (measurable_id.div_const w)).aestronglyMeasurable).mul
              (autocorr_continuous (hρm_int i hpos) (hρm_sq i hpos)).aestronglyMeasurable))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i), abs_mul, abs_mul, abs_of_pos hw]
          have hH_le : w * |renewalH (s / w)| ≤ 2 + 2 * w + 2 + w + w / 3 := by
            unfold renewalH
            have h0 : 0 ≤ s / w := div_nonneg (le_of_lt hs.1) (le_of_lt hw)
            have hG := renewalG_abs_le_one h0
            have hA := renewalA_abs_le_third h0
            have hG1 : |renewalG1 (s / w)| ≤ 1 / w := by
              unfold renewalG1
              calc |∫ z in (0 : ℝ)..(s / w), renewalG z|
                  = ‖∫ z in (0 : ℝ)..(s / w), renewalG z‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ z in (0 : ℝ)..(s / w), ‖renewalG z‖ := intervalIntegral.norm_integral_le_integral_norm h0
                _ ≤ ∫ z in (0 : ℝ)..(s / w), (1 : ℝ) :=
                    intervalIntegral.integral_mono_on h0 (renewalG_intervalIntegrable (le_refl 0) h0).norm
                      intervalIntegrable_const (fun z hz => by rw [Real.norm_eq_abs]; exact renewalG_abs_le_one hz.1)
                _ = s / w := by simp
                _ ≤ 1 / w := div_le_div_of_nonneg_right (le_of_lt hs.2) (le_of_lt hw)
            have htri : |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w) - renewalA (s / w)| ≤
                2 * (1 / w) + 2 + 2 * (1 / w) + 1 + 1 / 3 := by
              have h1 : |2 * (s / w)| ≤ 2 * (1 / w) := by
                rw [abs_of_nonneg (by positivity)]
                have := div_le_div_of_nonneg_right (le_of_lt hs.2) (le_of_lt hw); linarith
              have h2 := abs_add_le (2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)) (-renewalA (s / w))
              have h3 := abs_add_le (2 * (s / w) + 2 + 2 * renewalG1 (s / w)) (-renewalG (s / w))
              have h4 := abs_add_le (2 * (s / w) + 2) (2 * renewalG1 (s / w))
              have h5 := abs_add_le (2 * (s / w)) 2
              rw [abs_neg] at h2 h3
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
              have h2' : |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w) - renewalA (s / w)| ≤
                  |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)| + |renewalA (s / w)| := by
                simpa [sub_eq_add_neg] using h2
              have h3' : |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)| ≤
                  |2 * (s / w) + 2 + 2 * renewalG1 (s / w)| + |renewalG (s / w)| := by
                simpa [sub_eq_add_neg] using h3
              have h5' : |2 * (s / w) + 2| ≤ |2 * (s / w)| + 2 := by simpa using h5
              linarith
            have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt hw)
            have hsimp : w * (2 * (1 / w) + 2 + 2 * (1 / w) + 1 + 1 / 3) = 2 + 2 * w + 2 + w + w / 3 := by
              field_simp [hwne]
            linarith
          have hauto := autocorr_abs_le_energy (hρm_int i hpos) (hρm_sq i hpos) s
          have hmul1 : w * |renewalH (s / w)| * |autocorr (ρm i) s| ≤
              (2 + 2 * w + 2 + w + w / 3) * ∫ x, (ρm i x) ^ 2 :=
            mul_le_mul hH_le hauto (abs_nonneg _) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (hp i)
          linarith
  -- Apply `renewalH (s / w) ≥ 8 / 3` and `∑ p_i autocorr (ρm i) s ≥ 0` and `∫_0^1 R = 1 / 2`!
  have hRm_nn : ∀ s : ℝ, 0 ≤ ∑ i, p i * autocorr (ρm i) s := by
    intro s
    have heq : ∑ i, p i * autocorr (ρm i) s = ∑ i, p i * autocorr (ρ i) s := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · congr 1; unfold autocorr; refine (integral_congr_ae ?_).symm
        have htr := (MeasureTheory.measurePreserving_sub_right volume s).quasiMeasurePreserving.ae_eq_comp (hρ_ae i hpos)
        filter_upwards [hρ_ae i hpos, htr] with y h1 h2
        dsimp only [Function.comp_def] at h2; rw [h1, h2]
    rw [heq]; exact hR_nn s
  have hRm_int : IntegrableOn (fun s => ∑ i, p i * autocorr (ρm i) s) (Set.Ioo (0 : ℝ) 1) volume := by
    refine integrable_finset_sum' _ (fun i _ => ?_)
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · exact ((autocorr_continuous (hρm_int i hpos) (hρm_sq i hpos)).const_mul (p i)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
  have hRm_half : ∫ s in Set.Ioo (0 : ℝ) 1, ∑ i, p i * autocorr (ρm i) s = 1 / 2 := by
    rw [integral_finset_sum']
    · calc ∑ i, ∫ s in Set.Ioo (0 : ℝ) 1, p i * autocorr (ρm i) s
          = ∑ i, p i * (1 / 2) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases eq_or_lt_of_le (hp i) with h0 | hpos
              · simp [← h0]
              · rw [MeasureTheory.integral_const_mul,
                  autocorr_integral_half (hρm_int i hpos) (hρm_sq i hpos) (hρm_supp i hpos) (hρm_mass i hpos)]
        _ = (∑ i, p i) * (1 / 2) := (Finset.sum_mul ..).symm
        _ = 1 / 2 := by rw [hp_sum, one_mul]
    · intro i _
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]
      · exact ((autocorr_continuous (hρm_int i hpos) (hρm_sq i hpos)).const_mul (p i)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
  have hH_int : IntegrableOn (fun s => w * renewalH (s / w) * ∑ i, p i * autocorr (ρm i) s)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hrew : (fun s => w * renewalH (s / w) * ∑ i, p i * autocorr (ρm i) s) =
        fun s => ∑ i, p i * (w * renewalH (s / w) * autocorr (ρm i) s) := by
      ext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew]
    refine integrable_finset_sum' _ (fun i _ => ?_)
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · refine (integrableOn_const (C := p i * (2 + 2 * w + 2 + w + w / 3) * ∫ x, (ρm i x) ^ 2)
        (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
      · exact (aestronglyMeasurable_const.mul
          ((aestronglyMeasurable_const.mul (renewalH_measurable.comp (measurable_id.div_const w)).aestronglyMeasurable).mul
            (autocorr_continuous (hρm_int i hpos) (hρm_sq i hpos)).aestronglyMeasurable))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i), abs_mul, abs_mul, abs_of_pos hw]
        have h0 : 0 ≤ s / w := div_nonneg (le_of_lt hs.1) (le_of_lt hw)
        have hG := renewalG_abs_le_one h0
        have hA := renewalA_abs_le_third h0
        have hG1 : |renewalG1 (s / w)| ≤ 1 / w := by
          unfold renewalG1
          calc |∫ z in (0 : ℝ)..(s / w), renewalG z|
              = ‖∫ z in (0 : ℝ)..(s / w), renewalG z‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ z in (0 : ℝ)..(s / w), ‖renewalG z‖ := intervalIntegral.norm_integral_le_integral_norm h0
            _ ≤ ∫ z in (0 : ℝ)..(s / w), (1 : ℝ) :=
                intervalIntegral.integral_mono_on h0 (renewalG_intervalIntegrable (le_refl 0) h0).norm
                  intervalIntegrable_const (fun z hz => by rw [Real.norm_eq_abs]; exact renewalG_abs_le_one hz.1)
            _ = s / w := by simp
            _ ≤ 1 / w := div_le_div_of_nonneg_right (le_of_lt hs.2) (le_of_lt hw)
        have htri : |renewalH (s / w)| ≤ 2 * (1 / w) + 2 + 2 * (1 / w) + 1 + 1 / 3 := by
          unfold renewalH
          have h1 : |2 * (s / w)| ≤ 2 * (1 / w) := by
            rw [abs_of_nonneg (by positivity)]
            have := div_le_div_of_nonneg_right (le_of_lt hs.2) (le_of_lt hw); linarith
          have h2 := abs_add_le (2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)) (-renewalA (s / w))
          have h3 := abs_add_le (2 * (s / w) + 2 + 2 * renewalG1 (s / w)) (-renewalG (s / w))
          have h4 := abs_add_le (2 * (s / w) + 2) (2 * renewalG1 (s / w))
          have h5 := abs_add_le (2 * (s / w)) 2
          rw [abs_neg] at h2 h3; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
          have h2' : |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w) - renewalA (s / w)| ≤
              |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)| + |renewalA (s / w)| := by
            simpa [sub_eq_add_neg] using h2
          have h3' : |2 * (s / w) + 2 + 2 * renewalG1 (s / w) - renewalG (s / w)| ≤
              |2 * (s / w) + 2 + 2 * renewalG1 (s / w)| + |renewalG (s / w)| := by
            simpa [sub_eq_add_neg] using h3
          have h5' : |2 * (s / w) + 2| ≤ |2 * (s / w)| + 2 := by simpa using h5
          linarith
        have hH_le : w * |renewalH (s / w)| ≤ 2 + 2 * w + 2 + w + w / 3 := by
          have := mul_le_mul_of_nonneg_left htri (le_of_lt hw)
          have hsimp : w * (2 * (1 / w) + 2 + 2 * (1 / w) + 1 + 1 / 3) = 2 + 2 * w + 2 + w + w / 3 := by
            field_simp [hwne]
          linarith
        have hmul1 := mul_le_mul hH_le (autocorr_abs_le_energy (hρm_int i hpos) (hρm_sq i hpos) s)
          (abs_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (hp i)
        linarith
  have hI_ge : (4 / 3 : ℝ) * w ≤ ∫ s in Set.Ioo (0 : ℝ) 1, w * renewalH (s / w) * (∑ i, p i * autocorr (ρm i) s) := by
    have hlb := MeasureTheory.setIntegral_mono_on (hRm_int.const_mul ((8 / 3 : ℝ) * w)) hH_int measurableSet_Ioo
      (fun s hs => by
        have hH := renewalH_ge_eight_thirds (div_nonneg (le_of_lt hs.1) (le_of_lt hw))
        have hR := hRm_nn s
        have hmul : (8 / 3 : ℝ) * w ≤ w * renewalH (s / w) := by nlinarith
        exact mul_le_mul_of_nonneg_right hmul hR)
    rw [MeasureTheory.integral_const_mul, hRm_half] at hlb
    linarith
  have hb_ge : (4 / 3 : ℝ) * w - (w ^ 2 / 2) * a ≤ b := by linarith
  have hopt : (4 / 3 : ℝ) * w - (w ^ 2 / 2) * a = 8 / (9 * a) := by
    dsimp only [w]; field_simp [ne_of_gt ha_pos]; ring
  rw [hopt] at hb_ge
  have hmul := mul_le_mul_of_nonneg_left hb_ge (le_of_lt ha_pos)
  have hsimp : a * (8 / (9 * a)) = 8 / 9 := by field_simp [ne_of_gt ha_pos]
  linarith

/-! ## Section 5: Paper 78 Theorem D (Sharp Universal Barrier for All WT-Triples) -/

/-- **Paper 78 Theorem D (Sharp Universal Barrier for All WT-Triples, COT Conjectures 5.2-5.3)**:
Every WT-triple `(υ, α, β)` satisfies `α * β ≥ 8 / 9` and `2 * √(α * β) ≥ 4 * √2 / 3`. -/
theorem theorem_D_wt_triple_lower_bound_proof {υ α β : ℝ} (h : IsWTTriple υ α β) :
    8 / 9 ≤ α * β ∧ 4 * Real.sqrt 2 / 3 ≤ 2 * Real.sqrt (α * β) := by
  rcases h with ⟨hυ, hα, hβ, K, σ, p, w, t,
    _, hσ, hp, hp_sum, hw_int, ht_int, hw_sq, ht_sq, hw_supp, ht_supp,
    ht_mid, hw_mass, ht_energy, hw_energy, hw_autocorr_nn, hcover⟩
  have hυne : υ ≠ 0 := ne_of_gt hυ
  -- Step 1: Rescale to `υ' = 1`, `σ' = σ / υ ≥ 2`, `α' = α / υ`, `β' = β * υ`
  set σ' : ℝ := σ / υ
  have hσ' : 2 ≤ σ' := by
    dsimp only [σ']; rw [le_div_iff₀ hυ]; linarith
  let w' : Fin K → ℝ → ℝ := fun i x => υ * w i (υ * x)
  let t' : Fin K → ℝ → ℝ := fun i x => t i (υ * x)
  have hw'_int : ∀ i, Integrable (w' i) volume := fun i =>
    ((hw_int i).comp_mul_left' hυne).const_mul υ
  have ht'_int : ∀ i, Integrable (t' i) volume := fun i =>
    (ht_int i).comp_mul_left' hυne
  have hw'_sq : ∀ i, 0 < p i → Integrable (fun x => (w' i x) ^ 2) volume := fun i hpi => by
    have heq : (fun x => (w' i x) ^ 2) = fun x => υ ^ 2 * (w i (υ * x)) ^ 2 := by ext x; dsimp [w']; ring
    rw [heq]; exact ((hw_sq i hpi).comp_mul_left' hυne).const_mul (υ ^ 2)
  have ht'_sq : ∀ i, 0 < p i → Integrable (fun x => (t' i x) ^ 2) volume := fun i hpi =>
    (ht_sq i hpi).comp_mul_left' hυne
  have hw'_supp : ∀ i x, x ∉ Set.Icc (0 : ℝ) 1 → w' i x = 0 := fun i x hx => by
    dsimp [w']
    have hnot : υ * x ∉ Set.Icc 0 υ := fun h1 =>
      hx ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
    rw [hw_supp i (υ * x) hnot, mul_zero]
  have ht'_supp : ∀ i x, x ∉ Set.Icc (-1 : ℝ) σ' → t' i x = 0 := fun i x hx => by
    dsimp [t']
    have hnot : υ * x ∉ Set.Icc (-υ) σ := fun h1 =>
      hx ⟨by nlinarith [h1.1], by dsimp [σ']; rw [le_div_iff₀ hυ]; linarith [h1.2]⟩
    exact ht_supp i (υ * x) hnot
  have ht'_mid : ∀ i x, x ∈ Set.Ioo (0 : ℝ) (σ' - 1) → t' i x = 1 := fun i x hx => by
    dsimp [t']
    refine ht_mid i (υ * x) ⟨by positivity [hx.1], ?_⟩
    have h1 : υ * (σ' - 1) = σ - υ := by dsimp [σ']; field_simp [hυne]
    nlinarith [hx.2]
  have hw'_mass : ∀ i, ∫ x, w' i x = 1 := fun i => by
    dsimp [w']
    rw [integral_const_mul, Measure.integral_comp_mul_left (w i) υ, abs_of_pos (inv_pos.mpr hυ),
      smul_eq_mul, hw_mass i]
    field_simp [hυne]
  have hw'_energy : ∑ i, p i * ∫ x, (w' i x) ^ 2 ≤ β * υ := by
    have hterm : ∀ i, ∫ x, (w' i x) ^ 2 = υ * ∫ y, (w i y) ^ 2 := fun i => by
      have heq : (fun x => (w' i x) ^ 2) = fun x => υ ^ 2 * (w i (υ * x)) ^ 2 := by ext x; dsimp [w']; ring
      rw [heq, integral_const_mul, Measure.integral_comp_mul_left (fun y => (w i y) ^ 2) υ,
        abs_of_pos (inv_pos.mpr hυ), smul_eq_mul]
      field_simp [hυne]
    simp_rw [hterm, show ∀ i, p i * (υ * ∫ y, (w i y) ^ 2) = υ * (p i * ∫ y, (w i y) ^ 2) from fun _ => by ring,
      ← Finset.mul_sum]
    nlinarith
  have ht'_energy : ∑ i, p i * ∫ x, (t' i x) ^ 2 ≤ σ' + α / υ := by
    have hterm : ∀ i, ∫ x, (t' i x) ^ 2 = υ⁻¹ * ∫ y, (t i y) ^ 2 := fun i => by
      dsimp [t']
      rw [Measure.integral_comp_mul_left (fun y => (t i y) ^ 2) υ, abs_of_pos (inv_pos.mpr hυ), smul_eq_mul]
    simp_rw [hterm, show ∀ i, p i * (υ⁻¹ * ∫ y, (t i y) ^ 2) = υ⁻¹ * (p i * ∫ y, (t i y) ^ 2) from fun _ => by ring,
      ← Finset.mul_sum]
    have h1 : υ⁻¹ * (σ + α) = σ' + α / υ := by dsimp [σ']; field_simp [hυne]
    rw [← h1]
    exact mul_le_mul_of_nonneg_left ht_energy (inv_nonneg.mpr (le_of_lt hυ))
  have hw'_auto_nn : ∀ s : ℝ, 0 ≤ ∑ i, p i * autocorr (w' i) s := by
    intro s
    have hterm : ∀ i, autocorr (w' i) s = υ * ∫ y, w i y * w i (y - υ * s) := fun i => by
      unfold autocorr; dsimp [w']
      have heq : (fun y => υ * w i (υ * y) * (υ * w i (υ * (y - s)))) =
          fun y => υ ^ 2 * (w i (υ * y) * w i (υ * y - υ * s)) := by
        ext y; rw [show υ * (y - s) = υ * y - υ * s by ring]; ring
      rw [heq, integral_const_mul,
        Measure.integral_comp_mul_left (fun y => w i y * w i (y - υ * s)) υ,
        abs_of_pos (inv_pos.mpr hυ), smul_eq_mul]
      field_simp [hυne]
    simp_rw [hterm, show ∀ i, p i * (υ * ∫ y, w i y * w i (y - υ * s)) =
      υ * (p i * ∫ y, w i y * w i (y - υ * s)) from fun _ => by ring, ← Finset.mul_sum]
    exact mul_nonneg (le_of_lt hυ) (hw_autocorr_nn (υ * s))
  have hcover' : ∀ x ∈ Set.Icc (0 : ℝ) σ', 1 ≤ ∑ i, p i * ∫ y, w' i y * t' i (x - y) := by
    have hopen : ∀ x ∈ Set.Ioo (0 : ℝ) σ', 1 ≤ ∑ i, p i * ∫ y, w' i y * t' i (x - y) := by
      intro x hx
      have hterm : ∀ i, ∫ y, w' i y * t' i (x - y) = ∫ u, w i u * t i (υ * x - u) := fun i => by
        dsimp [w', t']
        have heq : (fun y => υ * w i (υ * y) * t i (υ * (x - y))) =
            fun y => υ * (w i (υ * y) * t i (υ * x - υ * y)) := by
          ext y; rw [show υ * (x - y) = υ * x - υ * y by ring]; ring
        rw [heq, integral_const_mul,
          Measure.integral_comp_mul_left (fun u => w i u * t i (υ * x - u)) υ,
          abs_of_pos (inv_pos.mpr hυ), smul_eq_mul]
        field_simp [hυne]
      simp_rw [hterm]
      refine hcover (υ * x) ⟨mul_pos hυ hx.1, ?_⟩
      have h1 : υ * σ' = σ := by dsimp [σ']; field_simp [hυne]
      nlinarith [hx.2]
    -- Extend from open `(0, σ')` to closed `[0, σ']` via `L^2` convolution continuity!
    have hcont : Continuous (fun x : ℝ => ∑ i, p i * ∫ y, w' i y * t' i (x - y)) := by
      refine continuous_finset_sum' _ (fun i _ => ?_)
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · simp [← h0]; exact continuous_const
      · exact continuous_const.mul (continuous_convolution_of_sq_integrable
          (hw'_int i) (ht'_int i) (hw'_sq i hpos) (ht'_sq i hpos))
    intro x hx
    have hmem : x ∈ closure (Set.Ioo (0 : ℝ) σ') := by
      rw [closure_Ioo (by linarith : (0 : ℝ) ≠ σ')]
      exact hx
    exact isClosed_le continuous_const hcont |>.closure_subset_iff.mpr hopen hmem
  -- Step 2: Set `ρ i x := w' i (1 - x)`, `e i t := 1_{[0,1]} (t' i (t - 1) - 1)`, `e' i t := 1_{[0,1]} (t' i (σ' - t) - 1)`
  let ρ : Fin K → ℝ → ℝ := fun i x => w' i (1 - x)
  let e : Fin K → ℝ → ℝ := fun i z => if z ∈ Set.Icc (0 : ℝ) 1 then t' i (z - 1) - 1 else 0
  let e' : Fin K → ℝ → ℝ := fun i z => if z ∈ Set.Icc (0 : ℝ) 1 then t' i (σ' - z) - 1 else 0
  have hρ_int : ∀ i, 0 < p i → Integrable (ρ i) volume := fun i _ => (hw'_int i).comp_sub_left 1
  have hρ_sq : ∀ i, 0 < p i → Integrable (fun x => (ρ i x) ^ 2) volume := fun i h => (hw'_sq i h).comp_sub_left 1
  have hρ_supp : ∀ i, 0 < p i → ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → ρ i x = 0 := fun i _ x hx =>
    hw'_supp i (1 - x) (fun h1 => hx ⟨by linarith [h1.2], by linarith [h1.1]⟩)
  have hρ_mass : ∀ i, 0 < p i → ∫ x, ρ i x = 1 := fun i _ => by
    dsimp [ρ]; rw [MeasureTheory.integral_sub_left_eq_self (w' i) volume 1]; exact hw'_mass i
  have he_int : ∀ i, 0 < p i → Integrable (e i) volume := fun i _ => by
    have heq : e i = Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => t' i (z - 1) - 1) := by
      ext z; by_cases h : z ∈ Set.Icc (0 : ℝ) 1
      · simp only [e, h, ↓reduceIte, Set.indicator_of_mem]
      · simp only [e, h, ↓reduceIte, Set.indicator_of_notMem h]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact ((ht'_int i).comp_sub_right 1).integrableOn.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have he_sq : ∀ i, 0 < p i → Integrable (fun z => (e i z) ^ 2) volume := fun i hpi => by
    have heq : (fun z => (e i z) ^ 2) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => (t' i (z - 1)) ^ 2 - 2 * t' i (z - 1) + 1) := by
      ext z; by_cases h : z ∈ Set.Icc (0 : ℝ) 1
      · simp only [e, h, ↓reduceIte, Set.indicator_of_mem]; ring
      · simp only [e, h, ↓reduceIte, Set.indicator_of_notMem h]; norm_num
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (((ht'_sq i hpi).comp_sub_right 1).integrableOn.sub
      (((ht'_int i).comp_sub_right 1).const_mul 2).integrableOn).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have he'_int : ∀ i, 0 < p i → Integrable (e' i) volume := fun i _ => by
    have heq : e' i = Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => t' i (σ' - z) - 1) := by
      ext z; by_cases h : z ∈ Set.Icc (0 : ℝ) 1
      · simp only [e', h, ↓reduceIte, Set.indicator_of_mem]
      · simp only [e', h, ↓reduceIte, Set.indicator_of_notMem h]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact ((ht'_int i).comp_sub_left σ').integrableOn.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have he'_sq : ∀ i, 0 < p i → Integrable (fun z => (e' i z) ^ 2) volume := fun i hpi => by
    have heq : (fun z => (e' i z) ^ 2) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => (t' i (σ' - z)) ^ 2 - 2 * t' i (σ' - z) + 1) := by
      ext z; by_cases h : z ∈ Set.Icc (0 : ℝ) 1
      · simp only [e', h, ↓reduceIte, Set.indicator_of_mem]; ring
      · simp only [e', h, ↓reduceIte, Set.indicator_of_notMem h]; norm_num
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (((ht'_sq i hpi).comp_sub_left σ').integrableOn.sub
      (((ht'_int i).comp_sub_left σ').const_mul 2).integrableOn).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  -- Verify covering at left end (`u ∈ [0, 1]`) and right end (`u ∈ [0, 1]`)
  have hcovL : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ i, p i * ∫ x, ρ i x * e i (u + x) := by
    intro u hu
    have hterm : ∀ i, 0 < p i → ∫ x, ρ i x * e i (u + x) = (∫ y, w' i y * t' i (u - y)) - 1 := by
      intro i hpi
      have h1 : ∫ x, ρ i x * e i (u + x) = (∫ x, ρ i x * (1 + e i (u + x))) - 1 := by
        have hadd : (fun x => ρ i x * (1 + e i (u + x))) = fun x => ρ i x + ρ i x * e i (u + x) := by
          ext x; ring
        rw [hadd, integral_add (hρ_int i hpi)
          (integrable_mul_of_sq_integrable (hρ_int i hpi) ((he_int i hpi).comp_add_left u)
            (hρ_sq i hpi) ((he_sq i hpi).comp_add_left u)), hρ_mass i hpi]
        ring
      rw [h1]; congr 1
      dsimp only [ρ]
      have hsub := MeasureTheory.integral_sub_left_eq_self (fun y => w' i y * (1 + e i (u + (1 - y)))) volume (1 : ℝ)
      simp only [sub_sub_cancel] at hsub
      rw [hsub]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ u := by rw [MeasureTheory.ae_iff]; simp
      have hne2 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ u - (σ' - 1) := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne, hne2] with y hy hy2
      by_cases hy01 : y ∈ Set.Icc (0 : ℝ) 1
      · dsimp only [e]
        by_cases hmem : u + (1 - y) ∈ Set.Icc (0 : ℝ) 1
        · simp only [hmem, ↓reduceIte, add_sub_cancel]; congr 2; ring
        · simp only [hmem, ↓reduceIte, add_zero, mul_one]
          have hgt : 1 < u + (1 - y) := by
            by_contra hle; push Not at hle
            exact hmem ⟨by linarith [hu.1, hy01.2], hle⟩
          have hmid : u - y ∈ Set.Ioo (0 : ℝ) (σ' - 1) :=
            ⟨by linarith, lt_of_le_of_ne (by linarith [hu.2, hy01.1, hσ']) (fun h => hy2 (by linarith))⟩
          rw [ht'_mid i (u - y) hmid, mul_one]
      · simp [hw'_supp i y hy01]
    have hsum_eq : ∑ i, p i * ∫ x, ρ i x * e i (u + x) =
        (∑ i, p i * ∫ y, w' i y * t' i (u - y)) - 1 := by
      calc ∑ i, p i * ∫ x, ρ i x * e i (u + x)
          = ∑ i, (p i * (∫ y, w' i y * t' i (u - y)) - p i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases eq_or_lt_of_le (hp i) with h0 | hpos
              · simp [← h0]
              · rw [hterm i hpos]; ring
        _ = (∑ i, p i * ∫ y, w' i y * t' i (u - y)) - 1 := by rw [Finset.sum_sub_distrib, hp_sum]
    rw [hsum_eq]
    linarith [hcover' u ⟨hu.1, by linarith [hu.2, hσ']⟩]
  have hcovR : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ i, p i * ∫ x, ρ i (1 - x) * e' i (u + x) := by
    intro u hu
    have hterm : ∀ i, 0 < p i → ∫ x, ρ i (1 - x) * e' i (u + x) = (∫ y, w' i y * t' i ((σ' - u) - y)) - 1 := by
      intro i hpi
      have hrew : ∀ x, ρ i (1 - x) = w' i x := fun x => by dsimp [ρ]; simp
      simp_rw [hrew]
      have h1 : ∫ x, w' i x * e' i (u + x) = (∫ x, w' i x * (1 + e' i (u + x))) - 1 := by
        have hadd : (fun x => w' i x * (1 + e' i (u + x))) = fun x => w' i x + w' i x * e' i (u + x) := by
          ext x; ring
        rw [hadd, integral_add (hw'_int i)
          (integrable_mul_of_sq_integrable (hw'_int i) ((he'_int i hpi).comp_add_left u)
            (hw'_sq i hpi) ((he'_sq i hpi).comp_add_left u)), hw'_mass i]
        ring
      rw [h1]; congr 1
      refine integral_congr_ae ?_
      have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
      have hne2 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 - u := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne1, hne2] with x hx1 hx2
      by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
      · dsimp only [e']
        by_cases hmem : u + x ∈ Set.Icc (0 : ℝ) 1
        · simp only [hmem, ↓reduceIte, add_sub_cancel]; congr 2; ring
        · simp only [hmem, ↓reduceIte, add_zero, mul_one]
          have hgt : 1 < u + x := by
            by_contra hle; push Not at hle
            exact hmem ⟨by linarith [hu.1, hx01.1], hle⟩
          have hxlt : x < 1 := lt_of_le_of_ne hx01.2 hx1
          have hmid : (σ' - u) - x ∈ Set.Ioo (0 : ℝ) (σ' - 1) :=
            ⟨by linarith [hu.2, hxlt, hσ'], by linarith⟩
          rw [ht'_mid i ((σ' - u) - x) hmid, mul_one]
      · simp [hw'_supp i x hx01]
    have hsum_eq : ∑ i, p i * ∫ x, ρ i (1 - x) * e' i (u + x) =
        (∑ i, p i * ∫ y, w' i y * t' i ((σ' - u) - y)) - 1 := by
      calc ∑ i, p i * ∫ x, ρ i (1 - x) * e' i (u + x)
          = ∑ i, (p i * (∫ y, w' i y * t' i ((σ' - u) - y)) - p i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases eq_or_lt_of_le (hp i) with h0 | hpos
              · simp [← h0]
              · rw [hterm i hpos]; ring
        _ = (∑ i, p i * ∫ y, w' i y * t' i ((σ' - u) - y)) - 1 := by rw [Finset.sum_sub_distrib, hp_sum]
    rw [hsum_eq]
    linarith [hcover' (σ' - u) ⟨by linarith [hu.2, hσ'], by linarith [hu.1]⟩]
  -- Step 3: Apply Proposition 4.2 with `T = 1`!
  have hprop := prop_4_2_signed_dual_bound (T := 1) (le_refl 1) hp hp_sum
    hρ_int hρ_sq hρ_supp hρ_mass
    he_int he_sq (fun i _ t ht => by simp only [e, ht, ↓reduceIte])
    he'_int he'_sq (fun i _ t ht => by simp only [e', ht, ↓reduceIte])
    (fun s => by
      have heq : ∀ i, autocorr (ρ i) s = autocorr (w' i) s := fun i => autocorr_rev s
      simp_rw [heq]; exact hw'_auto_nn s)
    hcovL hcovR
  -- Step 4: Match `a ≤ β * υ` and `b ≤ α / υ`
  set a : ℝ := ∑ i, p i * ∫ x, (ρ i x) ^ 2
  set b : ℝ := 1 + ∑ i, p i * ∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2)
  have ha_le : a ≤ β * υ := by
    have heq : a = ∑ i, p i * ∫ x, (w' i x) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1; dsimp [ρ]
      exact MeasureTheory.integral_sub_left_eq_self (fun x => (w' i x) ^ 2) volume (1 : ℝ)
    linarith
  have ha_pos : 0 < a := by
    have h1 : 1 ≤ a := by
      calc (1 : ℝ) = ∑ i, p i * 1 := by simp [hp_sum]
        _ ≤ ∑ i, p i * ∫ x, (ρ i x) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rcases eq_or_lt_of_le (hp i) with h0 | hpos
            · simp [← h0]
            · exact mul_le_mul_of_nonneg_left
                (autocorr_pos_of_mass_one (hρ_int i hpos) (hρ_sq i hpos) (hρ_supp i hpos) (hρ_mass i hpos))
                (le_of_lt hpos)
    linarith
  have hb_le : b ≤ α / υ := by
    -- For each active `i`, `∫ (t' i)^2 = (σ' - 1) + ∫_{Icc 0 1} ((1 + e i)^2 + (1 + e' i)^2)`
    -- `= σ' + 1 + ∫_{Icc 0 1} (2 e i + e i^2 + 2 e' i + e' i^2)`!
    have ht_decomp : ∀ i, 0 < p i →
        ∫ x, (t' i x) ^ 2 = σ' + 1 +
          ∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2) := by
      intro i hpi
      have hsupp_Icc : ∫ x, (t' i x) ^ 2 = ∫ x in Set.Icc (-1 : ℝ) σ', (t' i x) ^ 2 := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; ext x
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) σ'
        · simp [hx]
        · simp [hx, ht'_supp i x hx]
      rw [hsupp_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ σ')]
      have hint_full : ∀ c d : ℝ, IntervalIntegrable (fun x => (t' i x) ^ 2) volume c d :=
        fun c d => (ht'_sq i hpi).intervalIntegrable
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint_full (-1) 0) (hint_full 0 σ')
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint_full 0 (σ' - 1)) (hint_full (σ' - 1) σ')
      have hmid_val : ∫ x in (0 : ℝ)..(σ' - 1), (t' i x) ^ 2 = σ' - 1 := by
        have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) (σ' - 1) → (t' i x) ^ 2 = 1 := by
          have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ σ' - 1 := by rw [MeasureTheory.ae_iff]; simp
          filter_upwards [hne] with x hx hmem
          rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ σ' - 1)] at hmem
          rw [ht'_mid i x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩, one_pow]
        rw [intervalIntegral.integral_congr_ae hcongr]
        simp
      have hleft_val : ∫ x in (-1 : ℝ)..0, (t' i x) ^ 2 =
          ∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e i z + (e i z) ^ 2) := by
        have htr := intervalIntegral.integral_comp_sub_right
          (f := fun x : ℝ => (t' i x) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [zero_sub, sub_self] at htr
        rw [← htr, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun z hz => ?_)
        simp only [e, hz, ↓reduceIte]; ring
      have hright_val : ∫ x in (σ' - 1)..σ', (t' i x) ^ 2 =
          ∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e' i z + (e' i z) ^ 2) := by
        have htr := intervalIntegral.integral_comp_sub_left
          (f := fun x : ℝ => (t' i x) ^ 2) σ' (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero] at htr
        rw [← htr, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun z hz => ?_)
        simp only [e', hz, ↓reduceIte]; ring
      have hiL : IntegrableOn (fun z => 1 + 2 * e i z + (e i z) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add ((he_int i hpi).const_mul 2).integrableOn).add
          (he_sq i hpi).integrableOn
      have hiR : IntegrableOn (fun z => 1 + 2 * e' i z + (e' i z) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add ((he'_int i hpi).const_mul 2).integrableOn).add
          (he'_sq i hpi).integrableOn
      have hadd_LR : (∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e i z + (e i z) ^ 2)) +
          (∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e' i z + (e' i z) ^ 2)) =
          2 + ∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2) := by
        have hbody_int : IntegrableOn (fun z => 2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2)
            (Set.Icc (0 : ℝ) 1) volume :=
          ((((he_int i hpi).const_mul 2).integrableOn.add (he_sq i hpi).integrableOn).add
            ((he'_int i hpi).const_mul 2).integrableOn).add (he'_sq i hpi).integrableOn
        have h2 : (2 : ℝ) = ∫ _ in Set.Icc (0 : ℝ) 1, (2 : ℝ) := by simp
        calc (∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e i z + (e i z) ^ 2)) +
              (∫ z in Set.Icc (0 : ℝ) 1, (1 + 2 * e' i z + (e' i z) ^ 2))
            = ∫ z in Set.Icc (0 : ℝ) 1, ((1 + 2 * e i z + (e i z) ^ 2) + (1 + 2 * e' i z + (e' i z) ^ 2)) :=
              (MeasureTheory.integral_add hiL hiR).symm
          _ = ∫ z in Set.Icc (0 : ℝ) 1, (2 + (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2)) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun z _ => by ring)
          _ = (∫ _ in Set.Icc (0 : ℝ) 1, (2 : ℝ)) +
              (∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2)) :=
              MeasureTheory.integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hbody_int
          _ = 2 + ∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2) := by rw [← h2]
      linarith
    have hsum_t : ∑ i, p i * ∫ x, (t' i x) ^ 2 = σ' + b := by
      have hterm : ∀ i, p i * ∫ x, (t' i x) ^ 2 =
          p i * (σ' + 1) + p i * ∫ z in Set.Icc (0 : ℝ) 1, (2 * e i z + (e i z) ^ 2 + 2 * e' i z + (e' i z) ^ 2) := by
        intro i
        rcases eq_or_lt_of_le (hp i) with h0 | hpos
        · simp [← h0]
        · rw [ht_decomp i hpos]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      dsimp only [b]; ring
    linarith
  have hb_pos : 0 < b := by
    by_contra hle; push Not at hle
    have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) hle
    linarith
  have hab_ge : 8 / 9 ≤ α * β := by
    have hmul : a * b ≤ (β * υ) * (α / υ) :=
      mul_le_mul ha_le hb_le (le_of_lt hb_pos) (by positivity)
    have hsimp : (β * υ) * (α / υ) = α * β := by field_simp [hυne]
    linarith
  refine ⟨hab_ge, ?_⟩
  have hsqrt : Real.sqrt (8 / 9) ≤ Real.sqrt (α * β) := Real.sqrt_le_sqrt hab_ge
  have h89 : 2 * Real.sqrt (8 / 9) = 4 * Real.sqrt 2 / 3 := by
    rw [show (8 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  linarith

/-! ## Section 6: Discrete Symmetric Hou-Zhao Lower Bound (Akwei Theorem 4.4 / Open Question (i) Lower Half) -/

/-- Every discrete symmetric Hou-Zhao certificate `(a, b)` satisfies `a * b ≥ 8 / 9` and
`√(a * b) ≥ 2 * √2 / 3`, proved by exact step-function embedding into Proposition 4.2. -/
theorem discrete_hz_cert_lower_bound {a b : ℝ} (h : IsDiscreteSymmetricHZCert a b) :
    8 / 9 ≤ a * b ∧ 2 * Real.sqrt 2 / 3 ≤ Real.sqrt (a * b) := by
  rcases h with ⟨K, m, M, p, kern, w, hK, hm, hp, hp_sum, hkern_nn, hkern_sum, hkern_sym,
    hw_nn, hw_one, hcov_disc, ha_eq, hb_eq⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  set T : ℝ := max 1 ((M : ℝ) / (m : ℝ))
  have hT : 1 ≤ T := le_max_left _ _
  have hMT : (M : ℝ) / (m : ℝ) ≤ T := le_max_right _ _
  -- Step-function windows `ρ j` on `[0, 1)` and boundary excess `e j` on `[0, T]`
  let ρ : Fin K → ℝ → ℝ := fun j x =>
    if 0 ≤ x ∧ x < 1 then
      (m : ℝ) * kern j ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩
    else 0
  let e : Fin K → ℝ → ℝ := fun j t =>
    if 0 ≤ t ∧ t ≤ T then w j (Nat.floor ((m : ℝ) * t)) - 1 else 0
  -- Helper: integral of a step function constant on each `[i/m, (i+1)/m)`
  have hbin_meas : ∀ (f : Fin m → ℝ),
      Measurable (fun x : ℝ => if 0 ≤ x ∧ x < 1 then f ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ else 0) := by
    intro f
    have hidx : Measurable (fun x : ℝ => (⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ : Fin m)) := by
      refine measurable_to_countable' (fun i => ?_)
      have h1 : Measurable (fun x : ℝ => Nat.floor ((m : ℝ) * x)) :=
        (Monotone.measurable Nat.floor_mono).comp (measurable_const.mul measurable_id)
      have h2 : Measurable (fun n : ℕ => (⟨min n (m - 1), by omega⟩ : Fin m)) := measurable_of_countable _
      exact (h2.comp h1) (measurableSet_singleton i)
    exact Measurable.ite (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))
      ((measurable_of_countable f).comp hidx) measurable_const
  have hbin_int_sum : ∀ (f : Fin m → ℝ),
      (∫ x, if 0 ≤ x ∧ x < 1 then f ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ else 0) =
      (1 / (m : ℝ)) * ∑ i : Fin m, f i := by
    intro f
    have hrew : (fun x : ℝ => if 0 ≤ x ∧ x < 1 then f ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ else 0) =
        fun x => ∑ i : Fin m, Set.indicator (Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) (fun _ => f i) x := by
      ext x
      by_cases hx : 0 ≤ x ∧ x < 1
      · simp only [hx, and_self, ↓reduceIte]
        have hfl_lt : Nat.floor ((m : ℝ) * x) < m := by
          rw [Nat.floor_lt (mul_nonneg (le_of_lt hm_pos) hx.1)]
          nlinarith [hx.2]
        let i₀ : Fin m := ⟨Nat.floor ((m : ℝ) * x), hfl_lt⟩
        have hmin_eq : min (Nat.floor ((m : ℝ) * x)) (m - 1) = i₀.1 := Nat.min_eq_left (by omega)
        have hx_in : x ∈ Set.Ico ((i₀.1 : ℝ) / (m : ℝ)) (((i₀.1 : ℝ) + 1) / (m : ℝ)) := by
          constructor
          · rw [div_le_iff₀ hm_pos]; linarith [Nat.floor_le (mul_nonneg (le_of_lt hm_pos) hx.1)]
          · rw [lt_div_iff₀ hm_pos]; linarith [Nat.lt_floor_add_one ((m : ℝ) * x)]
        rw [Finset.sum_eq_single i₀]
        · simp only [Set.indicator_of_mem hx_in]; congr 1; exact Fin.ext hmin_eq
        · intro i _ hne
          have hnot : x ∉ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
            intro hi
            have h1 : (i.1 : ℝ) ≤ (m : ℝ) * x := by have := (div_le_iff₀ hm_pos).mp hi.1; linarith
            have h2 : (m : ℝ) * x < (i.1 : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp hi.2; linarith
            have heq : Nat.floor ((m : ℝ) * x) = i.1 := (Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) hx.1)).mpr ⟨h1, h2⟩
            exact hne (Fin.ext heq.symm)
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hx, ↓reduceIte]
        symm; refine Finset.sum_eq_zero (fun i _ => ?_)
        have hnot : x ∉ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
          intro hi
          apply hx
          refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) hi.1, ?_⟩
          have hi1 : ((i.1 : ℝ) + 1) / (m : ℝ) ≤ 1 := by
            rw [div_le_one hm_pos]
            have : i.1 + 1 ≤ m := i.2
            exact_mod_cast this
          exact lt_of_lt_of_le hi.2 hi1
        simp [hnot]
    rw [hrew, integral_finset_sum' _ (fun i _ =>
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)))]
    have hvol : ∀ i : Fin m,
        ∫ x, Set.indicator (Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ))) (fun _ => f i) x =
        (1 / (m : ℝ)) * f i := fun i => by
      rw [integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith : (i.1 : ℝ) ≤ (i.1 : ℝ) + 1) (le_of_lt hm_pos))]
      ring
    simp_rw [hvol, ← Finset.mul_sum]
  -- Integrability & support of `ρ j` and `e j`
  have hρ_int : ∀ j, Integrable (ρ j) volume := fun j => by
    have hbdd : ∀ x, ‖ρ j x‖ ≤ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (m : ℝ)) x := by
      intro x; rw [Real.norm_eq_abs]; dsimp [ρ]
      by_cases hx : 0 ≤ x ∧ x < 1
      · simp only [hx, and_self, ↓reduceIte, show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1, le_of_lt hx.2⟩,
          Set.indicator_of_mem]
        have hk1 : kern j ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ ≤ 1 := by
          rw [← hkern_sum j]
          exact Finset.single_le_sum (fun i _ => hkern_nn j i) (Finset.mem_univ _)
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hm_pos) (hkern_nn j _))]
        nlinarith
      · simp only [hx, ↓reduceIte, abs_zero]
        by_cases h2 : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [h2, le_of_lt hm_pos]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).mono'
      (hbin_meas (fun i => (m : ℝ) * kern j i)).aestronglyMeasurable (Filter.Eventually.of_forall hbdd)
  have hρ_sq : ∀ j, Integrable (fun x => (ρ j x) ^ 2) volume := fun j => by
    have hbdd : ∀ x, ‖(ρ j x) ^ 2‖ ≤ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (m : ℝ) ^ 2) x := by
      intro x; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp [ρ]
      by_cases hx : 0 ≤ x ∧ x < 1
      · simp only [hx, and_self, ↓reduceIte, show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1, le_of_lt hx.2⟩,
          Set.indicator_of_mem]
        have hk1 : kern j ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ ≤ 1 := by
          rw [← hkern_sum j]
          exact Finset.single_le_sum (fun i _ => hkern_nn j i) (Finset.mem_univ _)
        have hle : (m : ℝ) * kern j ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ ≤ (m : ℝ) := by nlinarith
        exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hm_pos) (hkern_nn j _)) hle 2
      · simp only [hx, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
        by_cases h2 : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [h2]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).mono'
      ((hbin_meas (fun i => (m : ℝ) * kern j i)).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall hbdd)
  have hρ_mass : ∀ j, ∫ x, ρ j x = 1 := fun j => by
    dsimp [ρ]; rw [hbin_int_sum (fun i => (m : ℝ) * kern j i), ← Finset.mul_sum, hkern_sum j]
    field_simp [hm_ne]
  have hρ_energy : ∀ j, ∫ x, (ρ j x) ^ 2 = (m : ℝ) * ∑ i : Fin m, (kern j i) ^ 2 := fun j => by
    have heq : (fun x => (ρ j x) ^ 2) = fun x =>
        if 0 ≤ x ∧ x < 1 then ((m : ℝ) * kern j ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩) ^ 2 else 0 := by
      ext x; dsimp [ρ]; split_ifs <;> simp
    rw [heq, hbin_int_sum (fun i => ((m : ℝ) * kern j i) ^ 2)]
    simp_rw [mul_pow, ← Finset.mul_sum]
    field_simp [hm_ne]
  -- `e j` as a finite sum of bin indicators over `q ∈ Finset.range M`!
  have he_eq_sum : ∀ j, ∀ᵐ t ∂volume,
      e j t = ∑ q ∈ Finset.range M,
        Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => w j q - 1) t := by
    intro j
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with t ht
    by_cases ht_in : 0 ≤ t ∧ t < (M : ℝ) / (m : ℝ)
    · have htT : t ≤ T := le_trans (le_of_lt ht_in.2) hMT
      simp only [e, ht_in.1, htT, and_self, ↓reduceIte]
      set q₀ := Nat.floor ((m : ℝ) * t)
      have hq₀_lt : q₀ < M := by
        rw [Nat.floor_lt (mul_nonneg (le_of_lt hm_pos) ht_in.1)]
        have hlt := (lt_div_iff₀ hm_pos).mp ht_in.2; linarith
      have ht_mem : t ∈ Set.Ico ((q₀ : ℝ) / (m : ℝ)) (((q₀ : ℝ) + 1) / (m : ℝ)) := by
        constructor
        · rw [div_le_iff₀ hm_pos]; linarith [Nat.floor_le (mul_nonneg (le_of_lt hm_pos) ht_in.1)]
        · rw [lt_div_iff₀ hm_pos]; linarith [Nat.lt_floor_add_one ((m : ℝ) * t)]
      rw [Finset.sum_eq_single q₀]
      · simp [ht_mem]
      · intro q _ hne_q
        have hnot : t ∉ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)) := by
          intro hq
          have h1 : (q : ℝ) ≤ (m : ℝ) * t := by have := (div_le_iff₀ hm_pos).mp hq.1; linarith
          have h2 : (m : ℝ) * t < (q : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp hq.2; linarith
          exact hne_q ((Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) ht_in.1)).mpr ⟨h1, h2⟩).symm
        simp [hnot]
      · intro h; exact (h (Finset.mem_range.mpr hq₀_lt)).elim
    · have hrhs : ∑ q ∈ Finset.range M,
          Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => w j q - 1) t = 0 := by
        refine Finset.sum_eq_zero (fun q hq => ?_)
        have hqM : q < M := Finset.mem_range.mp hq
        have hnot : t ∉ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)) := by
          intro hmem; apply ht_in
          refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) hmem.1, ?_⟩
          have hq1 : ((q : ℝ) + 1) / (m : ℝ) ≤ (M : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show q + 1 ≤ M by omega)) (le_of_lt hm_pos)
          exact lt_of_lt_of_le hmem.2 hq1
        simp [hnot]
      rw [hrhs]
      dsimp only [e]
      split_ifs with h0T
      · have hge : (M : ℝ) / (m : ℝ) ≤ t := by
          by_contra hlt; push Not at hlt; exact ht_in ⟨h0T.1, hlt⟩
        have hfl : M ≤ Nat.floor ((m : ℝ) * t) := by
          rw [Nat.le_floor_iff (mul_nonneg (le_of_lt hm_pos) h0T.1)]
          rw [div_le_iff₀ hm_pos] at hge; linarith
        rw [hw_one j _ hfl, sub_self]
      · rfl
  have he_int : ∀ j, Integrable (e j) volume := fun j => by
    refine (integrable_finset_sum' (Finset.range M)
      (f := fun q => Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => w j q - 1))
      (fun q _ => (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)))).congr ?_
    filter_upwards [he_eq_sum j] with t ht; exact ht.symm
  have he_sq : ∀ j, Integrable (fun t => (e j t) ^ 2) volume := fun j => by
    have hsq_ae : (fun t => (e j t) ^ 2) =ᵐ[volume] fun t =>
        ∑ q ∈ Finset.range M,
          Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => (w j q - 1) ^ 2) t := by
      filter_upwards [he_eq_sum j] with t ht
      rw [ht]
      by_cases hmem : ∃ q ∈ Finset.range M, t ∈ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))
      · rcases hmem with ⟨q₀, hq₀, ht₀⟩
        have hdisj : ∀ q ∈ Finset.range M, q ≠ q₀ →
            t ∉ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)) := by
          intro q _ hne hq
          have h1 : (q : ℝ) ≤ (m : ℝ) * t := by have := (div_le_iff₀ hm_pos).mp hq.1; linarith
          have h2 : (m : ℝ) * t < (q : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp hq.2; linarith
          have h3 : (q₀ : ℝ) ≤ (m : ℝ) * t := by have := (div_le_iff₀ hm_pos).mp ht₀.1; linarith
          have h4 : (m : ℝ) * t < (q₀ : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp ht₀.2; linarith
          have : q = q₀ := by
            have := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q] : 0 ≤ (m : ℝ) * t)).mpr ⟨h1, h2⟩
            have := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q] : 0 ≤ (m : ℝ) * t)).mpr ⟨h3, h4⟩
            omega
          exact hne this
        rw [Finset.sum_eq_single q₀ (fun q hq hne => by simp [hdisj q hq hne]) (fun h => (h hq₀).elim),
          Finset.sum_eq_single q₀ (fun q hq hne => by simp [hdisj q hq hne]) (fun h => (h hq₀).elim)]
        simp [ht₀]
      · push Not at hmem
        rw [Finset.sum_eq_zero (fun q hq => by simp [hmem q hq]),
          Finset.sum_eq_zero (fun q hq => by simp [hmem q hq])]
        simp
    exact (integrable_finset_sum' _ (fun q _ =>
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)))).congr hsq_ae.symm
  -- Exact boundary energy match: `∫_{Icc 0 T} (2 e_j + e_j^2) = (1/m) ∑_{q < M} ((w j q)^2 - 1)`!
  have he_energy : ∀ j, ∫ t in Set.Icc (0 : ℝ) T, (2 * e j t + (e j t) ^ 2) =
      (1 / (m : ℝ)) * ∑ q ∈ Finset.range M, ((w j q) ^ 2 - 1) := by
    intro j
    have hIcc : ∫ t in Set.Icc (0 : ℝ) T, (2 * e j t + (e j t) ^ 2) = ∫ t, (2 * e j t + (e j t) ^ 2) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) T
      · simp [ht]
      · simp [ht, e, show ¬ (0 ≤ t ∧ t ≤ T) from ht]
    rw [hIcc]
    have hae : (fun t => 2 * e j t + (e j t) ^ 2) =ᵐ[volume] fun t =>
        ∑ q ∈ Finset.range M,
          Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => (w j q) ^ 2 - 1) t := by
      filter_upwards [he_eq_sum j] with t ht
      rw [ht]
      by_cases hmem : ∃ q ∈ Finset.range M, t ∈ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))
      · rcases hmem with ⟨q₀, hq₀, ht₀⟩
        have hdisj : ∀ q ∈ Finset.range M, q ≠ q₀ →
            t ∉ Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ)) := by
          intro q _ hne hq
          have h1 : (q : ℝ) ≤ (m : ℝ) * t := by have := (div_le_iff₀ hm_pos).mp hq.1; linarith
          have h2 : (m : ℝ) * t < (q : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp hq.2; linarith
          have h3 : (q₀ : ℝ) ≤ (m : ℝ) * t := by have := (div_le_iff₀ hm_pos).mp ht₀.1; linarith
          have h4 : (m : ℝ) * t < (q₀ : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp ht₀.2; linarith
          have : q = q₀ := by
            have := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q] : 0 ≤ (m : ℝ) * t)).mpr ⟨h1, h2⟩
            have := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q] : 0 ≤ (m : ℝ) * t)).mpr ⟨h3, h4⟩
            omega
          exact hne this
        rw [Finset.sum_eq_single q₀ (fun q hq hne => by simp [hdisj q hq hne]) (fun h => (h hq₀).elim),
          Finset.sum_eq_single q₀ (fun q hq hne => by simp [hdisj q hq hne]) (fun h => (h hq₀).elim)]
        simp only [Set.indicator_of_mem ht₀]; ring
      · push Not at hmem
        rw [Finset.sum_eq_zero (fun q hq => by simp [hmem q hq]),
          Finset.sum_eq_zero (fun q hq => by simp [hmem q hq])]
        ring
    rw [integral_congr_ae hae, integral_finset_sum' _ (fun q _ =>
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)))]
    have hvol : ∀ q : ℕ,
        ∫ t, Set.indicator (Set.Ico ((q : ℝ) / (m : ℝ)) (((q : ℝ) + 1) / (m : ℝ))) (fun _ => (w j q) ^ 2 - 1) t =
        (1 / (m : ℝ)) * ((w j q) ^ 2 - 1) := fun q => by
      rw [integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith : (q : ℝ) ≤ (q : ℝ) + 1) (le_of_lt hm_pos))]
      ring
    simp_rw [hvol, ← Finset.mul_sum]
  -- Exact symmetry `ρ j (1 - x) =ᵐ[volume] ρ j x`!
  have hρ_sym : ∀ j, (fun x => ρ j (1 - x)) =ᵐ[volume] ρ j := by
    intro j
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin (m + 1), x ≠ (i.1 : ℝ) / (m : ℝ) := by
      rw [MeasureTheory.ae_all_iff]
      intro i; rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with x hx
    by_cases hx01 : 0 < x ∧ x < 1
    · have h1x : 0 ≤ 1 - x ∧ 1 - x < 1 := ⟨by linarith [hx01.2], by linarith [hx01.1]⟩
      have hx0 : 0 ≤ x ∧ x < 1 := ⟨le_of_lt hx01.1, hx01.2⟩
      simp only [ρ, h1x, hx0, and_self, ↓reduceIte]
      set q := Nat.floor ((m : ℝ) * x)
      have hmx_nn : 0 ≤ (m : ℝ) * x := mul_nonneg (le_of_lt hm_pos) (le_of_lt hx01.1)
      have hq_lt : q < m := by
        rw [Nat.floor_lt hmx_nn]; nlinarith [hx01.2]
      have hq_lt_strict : (q : ℝ) < (m : ℝ) * x := by
        have hle := Nat.floor_le hmx_nn
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hxm := hx ⟨q, by omega⟩
        apply hxm; field_simp [hm_ne]; linarith
      have hq_ub : (m : ℝ) * x < (q : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * x)
      have hfl_rev : Nat.floor ((m : ℝ) * (1 - x)) = m - 1 - q := by
        rw [Nat.floor_eq_iff (by nlinarith [hx01.2])]
        have hsub : ((m - 1 - q : ℕ) : ℝ) = (m : ℝ) - 1 - (q : ℝ) := by
          have : q + 1 ≤ m := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        constructor <;> linarith
      have hmin1 : min (Nat.floor ((m : ℝ) * (1 - x))) (m - 1) = m - 1 - q := by
        rw [hfl_rev]; exact Nat.min_eq_left (by omega)
      have hmin2 : min q (m - 1) = q := Nat.min_eq_left (by omega)
      have hrev_eq : (⟨min (Nat.floor ((m : ℝ) * (1 - x))) (m - 1), by omega⟩ : Fin m) =
          (⟨min q (m - 1), by omega⟩ : Fin m).rev := by
        apply Fin.ext
        simp only [Fin.val_rev, hmin1, hmin2]
        omega
      rw [hrev_eq, hkern_sym j]
    · have hnot0 : x ≠ 0 := by simpa using hx ⟨0, by omega⟩
      have hnot1 : x ≠ 1 := by
        have := hx ⟨m, by omega⟩; simp only [div_self hm_ne] at this; exact this
      have hnot_x : ¬ (0 ≤ x ∧ x < 1) := fun h => hx01 ⟨lt_of_le_of_ne h.1 (Ne.symm hnot0), h.2⟩
      have hnot_1x : ¬ (0 ≤ 1 - x ∧ 1 - x < 1) := fun h =>
        hx01 ⟨by linarith [h.2], lt_of_le_of_ne (by linarith [h.1]) hnot1⟩
      simp only [ρ, hnot_1x, hnot_x, ↓reduceIte]
  -- Exact continuous covering for EVERY `u ∈ [0, T]`: convex combination of discrete shifts `q` and `q + 1`!
  have hcov_cont : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∑ j, p j * ∫ x, ρ j x * e j (u + x) := by
    intro u hu
    set q := Nat.floor ((m : ℝ) * u)
    set θ : ℝ := (m : ℝ) * u - (q : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith [Nat.floor_le (mul_nonneg (le_of_lt hm_pos) hu.1)]
    have hθ1 : θ < 1 := by dsimp [θ]; linarith [Nat.lt_floor_add_one ((m : ℝ) * u)]
    have hinner : ∀ j, ∫ x, ρ j x * e j (u + x) =
        ((1 - θ) * ∑ i : Fin m, kern j i * w j (q + i.1) +
         θ * ∑ i : Fin m, kern j i * w j (q + 1 + i.1)) - 1 := by
      intro j
      have h1 : ∫ x, ρ j x * e j (u + x) = (∫ x, ρ j x * (1 + e j (u + x))) - 1 := by
        have hadd : (fun x => ρ j x * (1 + e j (u + x))) = fun x => ρ j x + ρ j x * e j (u + x) := by ext x; ring
        rw [hadd, integral_add (hρ_int j)
          (integrable_mul_of_sq_integrable (hρ_int j) ((he_int j).comp_add_left u)
            (hρ_sq j) ((he_sq j).comp_add_left u)), hρ_mass j]
        ring
      rw [h1]; congr 1
      have hstep : ∀ x : ℝ, ρ j x * (1 + e j (u + x)) =
          ∑ i : Fin m, Set.indicator (Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)))
            (fun y => (m : ℝ) * kern j i * w j (Nat.floor ((m : ℝ) * (u + y)))) x := by
        intro x
        by_cases hx : 0 ≤ x ∧ x < 1
        · have hfl_lt : Nat.floor ((m : ℝ) * x) < m := by
            rw [Nat.floor_lt (mul_nonneg (le_of_lt hm_pos) hx.1)]; nlinarith [hx.2]
          let i₀ : Fin m := ⟨Nat.floor ((m : ℝ) * x), hfl_lt⟩
          have hx_in : x ∈ Set.Ico ((i₀.1 : ℝ) / (m : ℝ)) (((i₀.1 : ℝ) + 1) / (m : ℝ)) := by
            constructor
            · rw [div_le_iff₀ hm_pos]; linarith [Nat.floor_le (mul_nonneg (le_of_lt hm_pos) hx.1)]
            · rw [lt_div_iff₀ hm_pos]; linarith [Nat.lt_floor_add_one ((m : ℝ) * x)]
          rw [Finset.sum_eq_single i₀]
          · simp only [Set.indicator_of_mem hx_in, ρ, hx, and_self, ↓reduceIte, e]
            have hmin : min (Nat.floor ((m : ℝ) * x)) (m - 1) = i₀.1 := Nat.min_eq_left (by omega)
            have hidx : (⟨min (Nat.floor ((m : ℝ) * x)) (m - 1), by omega⟩ : Fin m) = i₀ := Fin.ext hmin
            rw [hidx]
            by_cases huxT : 0 ≤ u + x ∧ u + x ≤ T
            · simp [huxT]
            · simp only [huxT, ↓reduceIte, add_zero, mul_one]
              have hgt : T < u + x := by by_contra hle; push Not at hle; exact huxT ⟨by linarith [hu.1, hx.1], hle⟩
              have hflM : M ≤ Nat.floor ((m : ℝ) * (u + x)) := by
                rw [Nat.le_floor_iff (mul_nonneg (le_of_lt hm_pos) (add_nonneg hu.1 hx.1))]
                have : (M : ℝ) / (m : ℝ) < u + x := lt_of_le_of_lt hMT hgt
                rw [div_lt_iff₀ hm_pos] at this; linarith
              rw [hw_one j _ hflM, mul_one]
          · intro i _ hne
            have hnot : x ∉ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
              intro hi
              have h1' : (i.1 : ℝ) ≤ (m : ℝ) * x := by have := (div_le_iff₀ hm_pos).mp hi.1; linarith
              have h2' : (m : ℝ) * x < (i.1 : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp hi.2; linarith
              exact hne (Fin.ext ((Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) hx.1)).mpr ⟨h1', h2'⟩).symm)
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [ρ, hx, ↓reduceIte, zero_mul]
          symm; refine Finset.sum_eq_zero (fun i _ => ?_)
          have hnot : x ∉ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
            intro hi; apply hx
            refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) hi.1, ?_⟩
            have hi1 : ((i.1 : ℝ) + 1) / (m : ℝ) ≤ 1 := by
              rw [div_le_one hm_pos]; exact_mod_cast (show i.1 + 1 ≤ m from i.2)
            exact lt_of_lt_of_le hi.2 hi1
          simp [hnot]
      simp_rw [hstep]
      -- On each bin `[i/m, (i+1)/m)`, split at `(i + 1 - θ)/m`!
      have hbin_eval : ∀ i : Fin m,
          ∫ y, Set.indicator (Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)))
            (fun y => (m : ℝ) * kern j i * w j (Nat.floor ((m : ℝ) * (u + y)))) y =
          (1 - θ) * (kern j i * w j (q + i.1)) + θ * (kern j i * w j (q + 1 + i.1)) := by
        intro i
        set a₁ : ℝ := (i.1 : ℝ) / (m : ℝ)
        set mid : ℝ := ((i.1 : ℝ) + (1 - θ)) / (m : ℝ)
        set b₁ : ℝ := ((i.1 : ℝ) + 1) / (m : ℝ)
        have hsplit : Set.indicator (Set.Ico a₁ b₁)
            (fun y => (m : ℝ) * kern j i * w j (Nat.floor ((m : ℝ) * (u + y)))) =
            Set.indicator (Set.Ico a₁ mid) (fun _ => (m : ℝ) * kern j i * w j (q + i.1)) +
            Set.indicator (Set.Ico mid b₁) (fun _ => (m : ℝ) * kern j i * w j (q + 1 + i.1)) := by
          ext y; simp only [Pi.add_apply]
          by_cases h1 : y ∈ Set.Ico a₁ mid
          · have hnot2 : y ∉ Set.Ico mid b₁ := fun h => by linarith [h1.2, h.1]
            have hin : y ∈ Set.Ico a₁ b₁ := ⟨h1.1, lt_of_lt_of_le h1.2 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos))⟩
            simp only [Set.indicator_of_mem hin, Set.indicator_of_mem h1, Set.indicator_of_notMem hnot2, add_zero]
            have hfl : Nat.floor ((m : ℝ) * (u + y)) = q + i.1 := by
              have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) h1.1
              rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) (add_nonneg hu.1 hy0))]
              have ha_le : (i.1 : ℝ) ≤ (m : ℝ) * y := by have := (div_le_iff₀ hm_pos).mp h1.1; linarith
              have hm_lt : (m : ℝ) * y < (i.1 : ℝ) + (1 - θ) := by have := (lt_div_iff₀ hm_pos).mp h1.2; linarith
              push_cast; constructor <;> (dsimp [θ] at *; linarith)
            rw [hfl]
          · by_cases h2 : y ∈ Set.Ico mid b₁
            · have hin : y ∈ Set.Ico a₁ b₁ := ⟨le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)) h2.1, h2.2⟩
              simp only [Set.indicator_of_mem hin, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
              have hfl : Nat.floor ((m : ℝ) * (u + y)) = q + 1 + i.1 := by
                have hy0 : 0 ≤ y := le_trans (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (le_of_lt hm_pos)) h2.1
                rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) (add_nonneg hu.1 hy0))]
                have hm_le : (i.1 : ℝ) + (1 - θ) ≤ (m : ℝ) * y := by have := (div_le_iff₀ hm_pos).mp h2.1; linarith
                have hb_lt : (m : ℝ) * y < (i.1 : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp h2.2; linarith
                push_cast; constructor <;> (dsimp [θ] at *; linarith)
              rw [hfl]
            · have hnot : y ∉ Set.Ico a₁ b₁ := fun hin => by
                by_cases hlt : y < mid
                · exact h1 ⟨hin.1, hlt⟩
                · exact h2 ⟨not_lt.mp hlt, hin.2⟩
              simp [hnot, h1, h2]
        have hI1 : Integrable (Set.indicator (Set.Ico a₁ mid) (fun _ => (m : ℝ) * kern j i * w j (q + i.1))) volume :=
          (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne))
        have hI2 : Integrable (Set.indicator (Set.Ico mid b₁) (fun _ => (m : ℝ) * kern j i * w j (q + 1 + i.1))) volume :=
          (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne))
        rw [hsplit]
        simp only [Pi.add_apply]
        rw [integral_add hI1 hI2,
          integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
          MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul,
          Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)),
          Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos))]
        field_simp [hm_ne]; ring
      have hbin_int : ∀ i : Fin m, Integrable
          (Set.indicator (Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)))
            (fun y => (m : ℝ) * kern j i * w j (Nat.floor ((m : ℝ) * (u + y))))) volume := by
        intro i
        set a₁ : ℝ := (i.1 : ℝ) / (m : ℝ)
        set mid : ℝ := ((i.1 : ℝ) + (1 - θ)) / (m : ℝ)
        set b₁ : ℝ := ((i.1 : ℝ) + 1) / (m : ℝ)
        have hsplit : Set.indicator (Set.Ico a₁ b₁)
            (fun y => (m : ℝ) * kern j i * w j (Nat.floor ((m : ℝ) * (u + y)))) =
            Set.indicator (Set.Ico a₁ mid) (fun _ => (m : ℝ) * kern j i * w j (q + i.1)) +
            Set.indicator (Set.Ico mid b₁) (fun _ => (m : ℝ) * kern j i * w j (q + 1 + i.1)) := by
          ext y; simp only [Pi.add_apply]
          by_cases h1 : y ∈ Set.Ico a₁ mid
          · have hnot2 : y ∉ Set.Ico mid b₁ := fun h => by linarith [h1.2, h.1]
            have hin : y ∈ Set.Ico a₁ b₁ := ⟨h1.1, lt_of_lt_of_le h1.2 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos))⟩
            simp only [Set.indicator_of_mem hin, Set.indicator_of_mem h1, Set.indicator_of_notMem hnot2, add_zero]
            have hfl : Nat.floor ((m : ℝ) * (u + y)) = q + i.1 := by
              have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) h1.1
              rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) (add_nonneg hu.1 hy0))]
              have ha_le : (i.1 : ℝ) ≤ (m : ℝ) * y := by have := (div_le_iff₀ hm_pos).mp h1.1; linarith
              have hm_lt : (m : ℝ) * y < (i.1 : ℝ) + (1 - θ) := by have := (lt_div_iff₀ hm_pos).mp h1.2; linarith
              push_cast; constructor <;> (dsimp [θ] at *; linarith)
            rw [hfl]
          · by_cases h2 : y ∈ Set.Ico mid b₁
            · have hin : y ∈ Set.Ico a₁ b₁ := ⟨le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)) h2.1, h2.2⟩
              simp only [Set.indicator_of_mem hin, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
              have hfl : Nat.floor ((m : ℝ) * (u + y)) = q + 1 + i.1 := by
                have hy0 : 0 ≤ y := le_trans (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (le_of_lt hm_pos)) h2.1
                rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt hm_pos) (add_nonneg hu.1 hy0))]
                have hm_le : (i.1 : ℝ) + (1 - θ) ≤ (m : ℝ) * y := by have := (div_le_iff₀ hm_pos).mp h2.1; linarith
                have hb_lt : (m : ℝ) * y < (i.1 : ℝ) + 1 := by have := (lt_div_iff₀ hm_pos).mp h2.2; linarith
                push_cast; constructor <;> (dsimp [θ] at *; linarith)
              rw [hfl]
            · have hnot : y ∉ Set.Ico a₁ b₁ := fun hin => by
                by_cases hlt : y < mid
                · exact h1 ⟨hin.1, hlt⟩
                · exact h2 ⟨not_lt.mp hlt, hin.2⟩
              simp [hnot, h1, h2]
        rw [hsplit]
        exact ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne))).add
          ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)))
      rw [integral_finset_sum' _ (fun i _ => hbin_int i)]
      simp_rw [hbin_eval, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner]
    have hsum : ∑ j, p j * (((1 - θ) * ∑ i : Fin m, kern j i * w j (q + i.1) +
          θ * ∑ i : Fin m, kern j i * w j (q + 1 + i.1)) - 1) =
        (1 - θ) * (∑ j, p j * ∑ i : Fin m, kern j i * w j (q + i.1)) +
        θ * (∑ j, p j * ∑ i : Fin m, kern j i * w j (q + 1 + i.1)) - 1 := by
      simp_rw [mul_sub, mul_one, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_sum]
      congr 1; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsum]
    have hq1 := hcov_disc q
    have hq2 := hcov_disc (q + 1)
    nlinarith
  -- Apply Proposition 4.2 with `e' = e`!
  have hprop := prop_4_2_signed_dual_bound hT hp hp_sum
    (fun j _ => hρ_int j) (fun j _ => hρ_sq j)
    (fun j _ x hx => by
      dsimp [ρ]
      have hnot : ¬ (0 ≤ x ∧ x < 1) := fun h => hx ⟨h.1, le_of_lt h.2⟩
      simp [hnot])
    (fun j _ => hρ_mass j)
    (fun j _ => he_int j) (fun j _ => he_sq j)
    (fun j _ t ht => by dsimp [e]; simp [show ¬ (0 ≤ t ∧ t ≤ T) from ht])
    (fun j _ => he_int j) (fun j _ => he_sq j)
    (fun j _ t ht => by dsimp [e]; simp [show ¬ (0 ≤ t ∧ t ≤ T) from ht])
    (fun s => Finset.sum_nonneg (fun j _ => mul_nonneg (hp j)
      (integral_nonneg (fun y => mul_nonneg
        (by dsimp [ρ]; split_ifs <;> [exact mul_nonneg (le_of_lt hm_pos) (hkern_nn j _); exact le_refl 0])
        (by dsimp [ρ]; split_ifs <;> [exact mul_nonneg (le_of_lt hm_pos) (hkern_nn j _); exact le_refl 0])))))
    hcov_cont
    (fun u hu => by
      have heq : ∑ j, p j * ∫ x, ρ j (1 - x) * e j (u + x) = ∑ j, p j * ∫ x, ρ j x * e j (u + x) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hρ_sym j] with x hx; rw [hx]
      rw [heq]; exact hcov_cont u hu)
  have ha_match : ∑ j, p j * ∫ x, (ρ j x) ^ 2 = a := by
    rw [ha_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hρ_energy j]; ring
  have hb_match : 1 + ∑ j, p j * ∫ t in Set.Icc (0 : ℝ) T, (2 * e j t + (e j t) ^ 2 + 2 * e j t + (e j t) ^ 2) = b := by
    rw [hb_eq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h2 : (fun t => 2 * e j t + (e j t) ^ 2 + 2 * e j t + (e j t) ^ 2) =
        fun t => 2 * (2 * e j t + (e j t) ^ 2) := by ext t; ring
    rw [h2, MeasureTheory.integral_const_mul, he_energy j]; ring
  rw [ha_match, hb_match] at hprop
  refine ⟨hprop, ?_⟩
  have hsqrt : Real.sqrt (8 / 9) ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hprop
  have h89 : Real.sqrt (8 / 9) = 2 * Real.sqrt 2 / 3 := by
    rw [show (8 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  linarith

end Erdos30
