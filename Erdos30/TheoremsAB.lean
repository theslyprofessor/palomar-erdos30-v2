module

public import Erdos30.RenewalKernel

/-!
# Paper 78 Theorems A and B: Universal All-`k` Diameter and All-`N` Cardinality Bounds
-/

@[expose] public section

namespace Erdos30

open scoped BigOperators
open MeasureTheory Set Filter

/-! =========================================================================
    PART 1: PAPER 78 (ERDOS #30) - SIDON SETS & GAMMA-GOLOMB RULERS
    ========================================================================= -/



/-- Every Sidon set is a `1`-Golomb ruler. -/
theorem isGammaGolomb_one_of_isSidonSet {A : Finset ℕ} (hS : IsSidonSet A) :
    IsGammaGolomb 1 A := by
  intro d hd
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_filter, Finset.mem_product] at hp hq
  rcases hp with ⟨⟨hp1, hp2⟩, hpd⟩
  rcases hq with ⟨⟨hq1, hq2⟩, hqd⟩
  have hsum : p.1 + q.2 = q.1 + p.2 := by omega
  have hpne : p.1 ≠ p.2 := by omega
  rcases le_total p.1 q.2 with h1 | h1 <;> rcases le_total q.1 p.2 with h2 | h2
  · have ⟨he1, he2⟩ := hS p.1 hp1 q.2 hq2 q.1 hq1 p.2 hp2 h1 h2 hsum
    exact Prod.ext he1 he2.symm
  · have ⟨he1, he2⟩ := hS p.1 hp1 q.2 hq2 p.2 hp2 q.1 hq1 h1 h2 (by omega)
    exact (hpne he1).elim
  · have ⟨he1, he2⟩ := hS q.2 hq2 p.1 hp1 q.1 hq1 p.2 hp2 h1 h2 (by omega)
    exact (hpne he2).elim
  · have ⟨he1, he2⟩ := hS q.2 hq2 p.1 hp1 p.2 hp2 q.1 hq1 h1 h2 (by omega)
    exact Prod.ext he2 he1.symm

/-- Shifting a `γ`-Golomb ruler downward by `c` (when `∀ a ∈ A, c ≤ a`) preserves cardinality
    and the `γ`-Golomb property. -/
private lemma shift_down_card_and_golomb {γ c : ℕ} {A : Finset ℕ}
    (hG : IsGammaGolomb γ A) (hc : ∀ a ∈ A, c ≤ a) :
    (A.image (· - c)).card = A.card ∧ IsGammaGolomb γ (A.image (· - c)) := by
  have hinj : Set.InjOn (· - c) (A : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hca : c ≤ a := hc a ha
    have hcb : c ≤ b := hc b hb
    omega
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro d hd
  let S := ((A.image (· - c)) ×ˢ (A.image (· - c))).filter
    (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)
  let T := (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 + c, p.2 + c))
    · intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image] at hp
      rcases hp with ⟨⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩, hdiff⟩
      have hca : c ≤ a := hc a ha
      have hcb : c ≤ b := hc b hb
      have hp1 : p.1 + c = a := by omega
      have hp2 : p.2 + c = b := by omega
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨by rwa [hp1], by rwa [hp2]⟩, ?_⟩
      omega
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
  exact le_trans hcard (hG d hd)

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C a b : ℝ}
    (hm : Measurable f) (hbd : ∀ x, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  have h : IntegrableOn f (Set.uIoc a b) volume := by
    refine IntegrableOn.of_bound (by rw [Set.uIoc]; exact measure_Ioc_lt_top)
      (hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd x)
  exact intervalIntegrable_iff.mpr h

private lemma my_intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    have hsum_eq : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hjt
    rw [hsum_eq]
    exact (hf j (Finset.mem_insert_self j t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma my_intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    have hsum_eq : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hjt
    rw [hsum_eq, intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t))
      (my_intervalIntegrable_finset_sum t (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hjt]

private lemma my_continuous_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j t hjt ih =>
    have hsum_eq : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hjt
    rw [hsum_eq]
    exact (hf j (Finset.mem_insert_self j t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Section 1.1: Scaled Linear Window, Smoothed Indicators & Master Continuous Renewal Inequality -/

/-- Scaled one-sided linear window `W_H(y) = (1/H) * linWindow (y / H)` supported on `[0, H]`. -/
private noncomputable def scaledW (H y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ H then (2 / H) * (1 - y / H) else 0

private lemma scaledW_eq_linWindow {H : ℝ} (hH : 0 < H) (y : ℝ) :
    scaledW H y = (1 / H) * Erdos30.linWindow (y / H) := by
  unfold scaledW Erdos30.linWindow
  have hiff : (0 ≤ y ∧ y ≤ H) ↔ (0 ≤ y / H ∧ y / H ≤ 1) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨div_nonneg h1 hH.le, (div_le_one hH).mpr h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith),
             (div_le_one hH).mp h2⟩
  by_cases h : 0 ≤ y ∧ y ≤ H
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
      ite_eq_left_iff.mpr (fun hn => (hn (hiff.mp h)).elim)]; ring
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim),
      ite_eq_right_iff.mpr (fun hp => (h (hiff.mpr hp)).elim), mul_zero]

private lemma scaledW_nonneg {H : ℝ} (hH : 0 < H) (y : ℝ) : 0 ≤ scaledW H y := by
  unfold scaledW
  split_ifs with h
  · have h1 : y / H ≤ 1 := (div_le_one hH).mpr h.2
    have h2 : 0 ≤ 1 - y / H := by linarith
    positivity
  · rfl

private lemma scaledW_le {H : ℝ} (hH : 0 < H) (y : ℝ) : scaledW H y ≤ 2 / H := by
  unfold scaledW
  split_ifs with h
  · have h0 : 0 ≤ y / H := div_nonneg h.1 hH.le
    have h1 : 1 - y / H ≤ 1 := by linarith
    have h2H : 0 ≤ 2 / H := by positivity
    nlinarith
  · positivity

private lemma scaledW_measurable (H : ℝ) : Measurable (scaledW H) := by
  unfold scaledW
  exact Measurable.ite (measurableSet_Icc) (by fun_prop) measurable_const

/-- Explicit antiderivative of `scaledW H`: continuous everywhere on `ℝ`. -/
private noncomputable def scaledWAntideriv (H u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if u ≤ H then 2 * (u / H) - (u / H) ^ 2
  else 1

private lemma scaledWAntideriv_continuous {H : ℝ} (hH : 0 < H) :
    Continuous (scaledWAntideriv H) := by
  have hHne : H ≠ 0 := ne_of_gt hH
  have h1 : Continuous (fun u : ℝ => if u ≤ H then 2 * (u / H) - (u / H) ^ 2 else 1) := by
    apply Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    intro u hu
    dsimp only [id] at hu
    rw [hu, div_self hHne]
    ring
  apply Continuous.if_le continuous_const h1 continuous_id continuous_const
  intro u hu
  dsimp only [id] at hu
  rw [hu, ite_eq_left_iff.mpr (fun hn => (hn hH.le).elim)]
  simp

/-- Smoothed unit-cell indicator `φ_a(z) = ∫_a^{a+1} W_H(x - z) dx`. -/
private noncomputable def smoothedAtom (H : ℝ) (a : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (a : ℝ)..((a : ℝ) + 1), scaledW H (x - z)

private lemma smoothedAtom_eq_antideriv {H : ℝ} (hH : 0 < H) (a : ℕ) (z : ℝ) :
    smoothedAtom H a z = scaledWAntideriv H ((a : ℝ) + 1 - z) - scaledWAntideriv H ((a : ℝ) - z) := by
  unfold smoothedAtom
  have hsh : ∫ x in (a : ℝ)..((a : ℝ) + 1), scaledW H (x - z) =
      ∫ u in ((a : ℝ) - z)..((a : ℝ) + 1 - z), scaledW H u := by
    have h := intervalIntegral.integral_comp_sub_right (f := scaledW H) z
      (a := (a : ℝ)) (b := (a : ℝ) + 1)
    exact h
  rw [hsh]
  suffices hgen : ∀ u v : ℝ, u ≤ v →
      ∫ t in u..v, scaledW H t = scaledWAntideriv H v - scaledWAntideriv H u from
    hgen ((a : ℝ) - z) ((a : ℝ) + 1 - z) (by linarith)
  intro u v huv
  have hsub : ∀ p q : ℝ, 0 ≤ p → q ≤ H → p ≤ q →
      ∫ t in p..q, scaledW H t = (2 * (q / H) - (q / H) ^ 2) - (2 * (p / H) - (p / H) ^ 2) := by
    intro p q hp hq hpq
    have heq : EqOn (scaledW H) (fun t => (2 / H) * (1 - t / H)) (uIcc p q) := by
      intro t ht
      rw [Set.uIcc_of_le hpq] at ht
      simp [scaledW, le_trans hp ht.1, le_trans ht.2 hq]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ t ∈ uIcc p q, HasDerivAt (fun s : ℝ => 2 * (s / H) - (s / H) ^ 2)
        ((2 / H) * (1 - t / H)) t := by
      intro t _
      have hHne : H ≠ 0 := ne_of_gt hH
      have h1 : HasDerivAt (fun s : ℝ => s / H) (1 / H) t := (hasDerivAt_id' t).div_const H
      have h2 := (h1.const_mul 2).sub (h1.pow 2)
      convert h2 using 1
      simp; field_simp [hHne]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => (2 / H) * (1 - t / H))).intervalIntegrable p q)
  have hzero_le : ∀ p q : ℝ, q ≤ 0 → p ≤ q → ∫ t in p..q, scaledW H t = 0 := by
    intro p q hq hpq
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc p q → scaledW H t = 0 := by
      filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by
        simp)] with t ht hmem
      rw [Set.uIoc_of_le hpq] at hmem
      have hlt0 : t < 0 := lt_of_le_of_ne (le_trans hmem.2 hq) ht
      simp [scaledW, not_le.mpr hlt0]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hzero_ge : ∀ p q : ℝ, H ≤ p → p ≤ q → ∫ t in p..q, scaledW H t = 0 := by
    intro p q hp hpq
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc p q → scaledW H t = 0 := by
      filter_upwards with t hmem
      rw [Set.uIoc_of_le hpq] at hmem
      have hgtH : H < t := lt_of_le_of_lt hp hmem.1
      simp [scaledW, not_le.mpr hgtH]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hint_all : ∀ p q : ℝ, IntervalIntegrable (scaledW H) volume p q := fun p q =>
    intervalIntegrable_of_measurable_bounded (scaledW_measurable H) fun t => by
      rw [abs_of_nonneg (scaledW_nonneg hH t)]; exact scaledW_le hH t
  -- Split `[u, v]` at `0` and `H`
  by_cases hv0 : v ≤ 0
  · rw [hzero_le u v hv0 huv]
    simp [scaledWAntideriv, hv0, le_trans huv hv0]
  · push Not at hv0
    by_cases huH : H ≤ u
    · rw [hzero_ge u v huH huv]
      have hvH : ¬ v ≤ H → scaledWAntideriv H v = 1 := fun h => by
        simp [scaledWAntideriv, not_le.mpr hv0, h]
      by_cases hvH' : v ≤ H
      · have huv_eq : u = H ∧ v = H := ⟨le_antisymm (le_trans huv hvH') huH, le_antisymm hvH' (le_trans huH huv)⟩
        rw [huv_eq.1, huv_eq.2, sub_self]
      · by_cases huH' : u ≤ H
        · have hu_eq : u = H := le_antisymm huH' huH
          rw [hu_eq, hvH hvH']
          simp [scaledWAntideriv, not_le.mpr hH, div_self (ne_of_gt hH)]
          ring
        · rw [hvH hvH']
          simp [scaledWAntideriv, not_le.mpr (lt_of_lt_of_le hH huH), huH']
    · push Not at huH
      -- Now `u < H` and `0 < v`. Clamp to `[max u 0, min v H]`.
      set a0 := max u 0
      set b0 := min v H
      have ha0_ge : 0 ≤ a0 := le_max_right _ _
      have hb0_le : b0 ≤ H := min_le_right _ _
      have hab0 : a0 ≤ b0 := max_le (le_min huv (le_of_lt huH)) (le_min (le_of_lt hv0) hH.le)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_all u a0) (hint_all a0 b0)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_all u b0) (hint_all b0 v)
      have hL : ∫ t in u..a0, scaledW H t = 0 := by
        by_cases hu0 : u ≤ 0
        · rw [show a0 = 0 from max_eq_right hu0]; exact hzero_le u 0 le_rfl hu0
        · rw [show a0 = u from max_eq_left (le_of_lt (not_le.mp hu0)), intervalIntegral.integral_same]
      have hR : ∫ t in b0..v, scaledW H t = 0 := by
        by_cases hvH : v ≤ H
        · rw [show b0 = v from min_eq_left hvH, intervalIntegral.integral_same]
        · rw [show b0 = H from min_eq_right (le_of_lt (not_le.mp hvH))]
          exact hzero_ge H v le_rfl (le_of_lt (not_le.mp hvH))
      have hM := hsub a0 b0 ha0_ge hb0_le hab0
      have htotal : ∫ t in u..v, scaledW H t =
          (2 * (b0 / H) - (b0 / H) ^ 2) - (2 * (a0 / H) - (a0 / H) ^ 2) := by linarith
      rw [htotal]
      have hA_eq : scaledWAntideriv H u = 2 * (a0 / H) - (a0 / H) ^ 2 := by
        by_cases hu0 : u ≤ 0
        · simp [scaledWAntideriv, hu0, a0]
        · simp [scaledWAntideriv, hu0, le_of_lt huH, a0, max_eq_left (le_of_lt (not_le.mp hu0))]
      have hB_eq : scaledWAntideriv H v = 2 * (b0 / H) - (b0 / H) ^ 2 := by
        by_cases hvH : v ≤ H
        · simp [scaledWAntideriv, not_le.mpr hv0, hvH, b0]
        · simp [scaledWAntideriv, not_le.mpr hv0, hvH, b0, min_eq_right (le_of_lt (not_le.mp hvH)),
            div_self (ne_of_gt hH)]
          ring
      rw [hA_eq, hB_eq]

private lemma smoothedAtom_continuous {H : ℝ} (hH : 0 < H) (a : ℕ) :
    Continuous (smoothedAtom H a) := by
  have heq : smoothedAtom H a =
      fun z => scaledWAntideriv H ((a : ℝ) + 1 - z) - scaledWAntideriv H ((a : ℝ) - z) := by
    ext z; exact smoothedAtom_eq_antideriv hH a z
  rw [heq]
  exact ((scaledWAntideriv_continuous hH).comp (continuous_const.sub continuous_id)).sub
    ((scaledWAntideriv_continuous hH).comp (continuous_const.sub continuous_id))

/-- `renewalOmega` is bounded on `[0, M]` for any `M ≥ 0`. -/
private lemma renewalOmega_bounded_on_Icc {M : ℝ} (_hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Set.Icc (0 : ℝ) M, |Erdos30.renewalOmega z| ≤ C := by
  have hcont : ContinuousOn (fun z => |Erdos30.renewalOmega z|) (Set.Icc 1 (max 1 M)) :=
    ((Erdos30.renewalR_continuousOn_Ici_one.sub continuousOn_const).mono
      (fun _ (hz : _ ∈ Set.Icc 1 (max 1 M)) => hz.1)).abs
  obtain ⟨z0, _, hz0_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 1 M)) hcont
  refine ⟨max (Real.exp 1) (|Erdos30.renewalOmega z0|),
    le_trans (le_of_lt (Real.exp_pos 1)) (le_max_left _ _), ?_⟩
  intro z hz
  by_cases hz1 : z < 1
  · have hR : Erdos30.renewalR z = Real.exp z :=
      Erdos30.renewalR_on_Ico_zero_one hz.1 hz1
    have hge : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz.1
    have hle : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt hz1)
    have habs : |Erdos30.renewalOmega z| ≤ Real.exp 1 := by
      simp only [Erdos30.renewalOmega, hR]
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact le_trans habs (le_max_left _ _)
  · push Not at hz1
    exact le_trans (hz0_max ⟨hz1, le_trans hz.2 (le_max_right 1 M)⟩) (le_max_right _ _)

/-- `renewalOmega ((z + H) / H)` is interval-integrable and square-interval-integrable on `[-H, N]`. -/
private lemma renewalOmega_scaled_intervalIntegrable {H N : ℝ} (hH : 0 < H) (hN : 0 ≤ N) :
    IntervalIntegrable (fun z => Erdos30.renewalOmega ((z + H) / H)) volume (-H) N := by
  have hHne : H ≠ 0 := ne_of_gt hH
  have h1 : IntervalIntegrable Erdos30.renewalOmega volume 0 (1 + N / H) :=
    (Erdos30.renewalR_intervalIntegrable le_rfl (by positivity)).sub intervalIntegrable_const
  have h2 := (h1.comp_add_right (1 : ℝ)).comp_mul_left (c := 1 / H)
  have hlo : (0 - 1 : ℝ) / (1 / H) = -H := by field_simp [hHne]; ring
  have hhi : (1 + N / H - 1) / (1 / H) = N := by field_simp [hHne]; ring
  have harg : (fun z : ℝ => Erdos30.renewalOmega ((1 / H) * z + 1)) =
      fun z => Erdos30.renewalOmega ((z + H) / H) := by
    ext z; congr 1; field_simp [hHne]
  rw [hlo, hhi, harg] at h2
  exact h2

private lemma renewalOmega_scaled_sq_intervalIntegrable {H N : ℝ} (hH : 0 < H) (hN : 0 ≤ N) :
    IntervalIntegrable (fun z => (Erdos30.renewalOmega ((z + H) / H)) ^ 2) volume (-H) N := by
  have hHne : H ≠ 0 := ne_of_gt hH
  have h1 : IntervalIntegrable (fun u => (Erdos30.renewalOmega u) ^ 2) volume 0 (1 + N / H) := by
    have heq : (fun u => (Erdos30.renewalOmega u) ^ 2) =
        fun u => (Erdos30.renewalR u) ^ 2 - 2 * Erdos30.renewalR u + 1 := by
      ext u; simp [Erdos30.renewalOmega]; ring
    rw [heq]
    exact ((Erdos30.renewalR_sq_intervalIntegrable le_rfl (by positivity)).sub
      ((Erdos30.renewalR_intervalIntegrable le_rfl (by positivity)).const_mul 2)).add
      intervalIntegrable_const
  have h2 := (h1.comp_add_right (1 : ℝ)).comp_mul_left (c := 1 / H)
  have hlo : (0 - 1 : ℝ) / (1 / H) = -H := by field_simp [hHne]; ring
  have hhi : (1 + N / H - 1) / (1 / H) = N := by field_simp [hHne]; ring
  have harg : (fun z : ℝ => (Erdos30.renewalOmega ((1 / H) * z + 1)) ^ 2) =
      fun z => (Erdos30.renewalOmega ((z + H) / H)) ^ 2 := by
    ext z; congr 2; field_simp [hHne]
  rw [hlo, hhi, harg] at h2
  exact h2

/-- Key Fubini covering lemma for a single atom `a < N`:
    `∫ z in (-H)..N, smoothedAtom H a z * renewalOmega ((z + H) / H) = 1`. -/
private lemma smoothedAtom_inner_table_eq_one {H : ℝ} (hH : 0 < H) {N a : ℕ} (ha : a < N) :
    ∫ z in (-H)..(N : ℝ), smoothedAtom H a z * Erdos30.renewalOmega ((z + H) / H) = 1 := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hHN : -H ≤ (N : ℝ) := by linarith
  have haN : (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
  -- Express as double set integral on `Ioc a (a + 1)` and `Ioc (-H) N`
  set μ := volume.restrict (Set.Ioc (a : ℝ) ((a : ℝ) + 1))
  set ν := volume.restrict (Set.Ioc (-H) (N : ℝ))
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hT_int : Integrable (fun z => Erdos30.renewalOmega ((z + H) / H)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hHN).mp
      (renewalOmega_scaled_intervalIntegrable hH hN0)
  obtain ⟨C, hC0, hCbd⟩ := renewalOmega_bounded_on_Icc (M := 1 + (N : ℝ) / H) (by positivity)
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => scaledW H (p.1 - p.2) * Erdos30.renewalOmega ((p.2 + H) / H))
      (μ.prod ν) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => scaledW H (p.1 - p.2)) (μ.prod ν) :=
      ((scaledW_measurable H).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Erdos30.renewalOmega ((p.2 + H) / H)) (μ.prod ν) :=
      hT_int.aestronglyMeasurable.comp_snd
    refine Integrable.of_bound (hm1.mul hm2) ((2 / H) * C) ?_
    have hsupp : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.2 ∈ Set.Ioc (-H) (N : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hsupp] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledW_nonneg hH _)]
    have harg_mem : (p.2 + H) / H ∈ Set.Icc (0 : ℝ) (1 + (N : ℝ) / H) := by
      constructor
      · exact div_nonneg (by linarith [hp.1]) hH.le
      · rw [add_div, div_self (ne_of_gt hH)]
        linarith [div_le_div_of_nonneg_right hp.2 hH.le]
    exact mul_le_mul (scaledW_le hH _) (hCbd _ harg_mem) (abs_nonneg _) (by positivity)
  -- Rewrite LHS as `∫ z, (∫ x, ... ∂μ) ∂ν` and swap
  have hlhs : ∫ z in (-H)..(N : ℝ), smoothedAtom H a z * Erdos30.renewalOmega ((z + H) / H) =
      ∫ z, (∫ x, scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) ∂μ) ∂ν := by
    rw [intervalIntegral.integral_of_le hHN]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z _
    dsimp only
    unfold smoothedAtom
    rw [intervalIntegral.integral_of_le (by linarith : (a : ℝ) ≤ (a : ℝ) + 1),
      ← MeasureTheory.integral_mul_const]
  rw [hlhs, ← MeasureTheory.integral_integral_swap hprod_int]
  -- Evaluate the inner integral for each `x ∈ (a, a + 1] ⊆ [0, N]`
  have hinner : ∀ x ∈ Set.Ioc (a : ℝ) ((a : ℝ) + 1),
      ∫ z, scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) ∂ν = 1 := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) (le_of_lt hx.1)
    have hxN : x ≤ (N : ℝ) := le_trans hx.2 haN
    rw [← intervalIntegral.integral_of_le hHN]
    -- Split `[-H, N]` into `[-H, x - H]`, `[x - H, x]`, `[x, N]`
    have hint_f : ∀ p q : ℝ, -H ≤ p → p ≤ (N : ℝ) → -H ≤ q → q ≤ (N : ℝ) →
        IntervalIntegrable (fun z => scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H))
          volume p q := by
      intro p q hp1 hp2 hq1 hq2
      have hbase : IntervalIntegrable (fun z => Erdos30.renewalOmega ((z + H) / H)) volume p q :=
        (renewalOmega_scaled_intervalIntegrable hH hN0).mono_set
          (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; exact ⟨hp1, hp2⟩)
            (by rw [Set.mem_uIcc]; left; exact ⟨hq1, hq2⟩))
      have hm : AEStronglyMeasurable (fun z => scaledW H (x - z)) volume :=
        ((scaledW_measurable H).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      have hsub_int : IntegrableOn (fun z => scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H))
          (Set.uIoc p q) volume := by
        have hdom : IntegrableOn (fun z => (2 / H) * |Erdos30.renewalOmega ((z + H) / H)|)
            (Set.uIoc p q) volume := by
          have h1 := (hbase.norm.const_mul (2 / H)).1
          have h2 := (hbase.norm.const_mul (2 / H)).2
          rcases le_total p q with hpq | hqp
          · rw [Set.uIoc_of_le hpq]; simpa [Real.norm_eq_abs] using h1
          · rw [Set.uIoc_of_ge hqp]; simpa [Real.norm_eq_abs] using h2
        refine hdom.mono' ((hm.mono_measure Measure.restrict_le_self).mul
          (intervalIntegrable_iff.mp hbase).aestronglyMeasurable) ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledW_nonneg hH _)]
        exact mul_le_mul_of_nonneg_right (scaledW_le hH _) (abs_nonneg _)
      exact intervalIntegrable_iff.mpr hsub_int
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_f (-H) (x - H) le_rfl hHN (by linarith) (by linarith))
      (hint_f (x - H) x (by linarith) (by linarith) (by linarith) hxN)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_f (-H) x le_rfl hHN (by linarith) hxN)
      (hint_f x (N : ℝ) (by linarith) hxN hHN le_rfl)
    have hL0 : ∫ z in (-H)..(x - H),
        scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) = 0 := by
      have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-H) (x - H) →
          scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) = 0 := by
        filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ z ≠ x - H} = 0 by
          simp)] with z hz hmem
        rw [Set.uIoc_of_le (by linarith : -H ≤ x - H)] at hmem
        have hgt : H < x - z := by linarith [lt_of_le_of_ne hmem.2 hz]
        simp [scaledW, not_le.mpr hgt]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hR0 : ∫ z in x..(N : ℝ),
        scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) = 0 := by
      have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc x (N : ℝ) →
          scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) = 0 := by
        filter_upwards with z hmem
        rw [Set.uIoc_of_le hxN] at hmem
        have hlt : x - z < 0 := by linarith [hmem.1]
        simp [scaledW, not_le.mpr hlt]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hM1 : ∫ z in (x - H)..x,
        scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) = 1 := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun z => scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H))
        x (a := (0 : ℝ)) (b := H)
      rw [sub_zero] at hsub
      rw [← hsub]
      have hcongr : EqOn
          (fun y => scaledW H (x - (x - y)) * Erdos30.renewalOmega (((x - y) + H) / H))
          (fun y => ((2 / H) * (1 - y / H)) * Erdos30.renewalOmega ((x - y + H) / H))
          (uIcc 0 H) := by
        intro y hy
        rw [Set.uIcc_of_le hH.le] at hy
        dsimp only
        have hsuby : x - (x - y) = y := by ring
        rw [hsuby]
        simp [scaledW, hy.1, hy.2]
      rw [intervalIntegral.integral_congr hcongr]
      exact Erdos30.volterra_covering_identity hH hx0 hxN
    linarith
  have hfinal : ∫ x, (∫ z, scaledW H (x - z) * Erdos30.renewalOmega ((z + H) / H) ∂ν) ∂μ =
      ∫ _x, (1 : ℝ) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc hinner
  rw [hfinal, ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)]
  simp

/-- Key autocorrelation evaluation for `scaledW H`:
    for `x, y ∈ [0, N]`, `∫ z in (-H)..N, scaledW H (x - z) * scaledW H (y - z) = (1/H) * linAutocorr ((x - y) / H)`. -/
private lemma scaledW_inner_autocorr {H N x y : ℝ} (hH : 0 < H)
    (hx0 : 0 ≤ x) (hxN : x ≤ N) (_hy0 : 0 ≤ y) (_hyN : y ≤ N) :
    ∫ z in (-H)..N, scaledW H (x - z) * scaledW H (y - z) =
      (1 / H) * Erdos30.linAutocorr ((x - y) / H) := by
  have hHne : H ≠ 0 := ne_of_gt hH
  have hHN : -H ≤ N := by linarith
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun z => scaledW H (x - z) * scaledW H (y - z)) volume p q := by
    intro p q
    have hm1 : Measurable (fun z => scaledW H (x - z)) :=
      (scaledW_measurable H).comp (measurable_const.sub measurable_id)
    have hm2 : Measurable (fun z => scaledW H (y - z)) :=
      (scaledW_measurable H).comp (measurable_const.sub measurable_id)
    exact intervalIntegrable_of_measurable_bounded (hm1.mul hm2) fun z => by
      rw [abs_mul, abs_of_nonneg (scaledW_nonneg hH _), abs_of_nonneg (scaledW_nonneg hH _)]
      exact mul_le_mul (scaledW_le hH _) (scaledW_le hH _) (scaledW_nonneg hH _) (by positivity)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint (-H) (x - H)) (hint (x - H) x)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint (-H) x) (hint x N)
  have hL0 : ∫ z in (-H)..(x - H), scaledW H (x - z) * scaledW H (y - z) = 0 := by
    have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-H) (x - H) →
        scaledW H (x - z) * scaledW H (y - z) = 0 := by
      filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ z ≠ x - H} = 0 by
        simp)] with z hz hmem
      rw [Set.uIoc_of_le (by linarith : -H ≤ x - H)] at hmem
      have hgt : H < x - z := by linarith [lt_of_le_of_ne hmem.2 hz]
      simp [scaledW, not_le.mpr hgt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hR0 : ∫ z in x..N, scaledW H (x - z) * scaledW H (y - z) = 0 := by
    have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc x N →
        scaledW H (x - z) * scaledW H (y - z) = 0 := by
      filter_upwards with z hmem
      rw [Set.uIoc_of_le hxN] at hmem
      have hlt : x - z < 0 := by linarith [hmem.1]
      simp [scaledW, not_le.mpr hlt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hM : ∫ z in (x - H)..x, scaledW H (x - z) * scaledW H (y - z) =
      (1 / H) * Erdos30.linAutocorr ((x - y) / H) := by
    -- Substitute `u = (x - z) / H`, i.e., `z = x - H * u`
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun u : ℝ => Erdos30.linWindow u * Erdos30.linWindow (u - (x - y) / H))
      (a := x - H) (b := x) (c := -(1 / H)) (d := x / H)
      (neg_ne_zero.mpr (div_ne_zero one_ne_zero hHne))
    have hlo : -(1 / H) * (x - H) + x / H = 1 := by field_simp [hHne]; ring
    have hhi : -(1 / H) * x + x / H = 0 := by field_simp [hHne]; ring
    rw [hlo, hhi, intervalIntegral.integral_symm 0 1,
      Erdos30.linWindow_autocorr_exact ((x - y) / H)] at hcomp
    have hsmul : (-(1 / H))⁻¹ • -Erdos30.linAutocorr ((x - y) / H) =
        H * Erdos30.linAutocorr ((x - y) / H) := by
      simp only [smul_eq_mul]; field_simp [hHne]
    rw [hsmul] at hcomp
    have harg : ∀ z : ℝ,
        scaledW H (x - z) * scaledW H (y - z) =
        (1 / H ^ 2) * (Erdos30.linWindow (-(1 / H) * z + x / H) *
          Erdos30.linWindow (-(1 / H) * z + x / H - (x - y) / H)) := by
      intro z
      rw [scaledW_eq_linWindow hH (x - z), scaledW_eq_linWindow hH (y - z)]
      have hu1 : (x - z) / H = -(1 / H) * z + x / H := by field_simp [hHne]; ring
      have hu2 : (y - z) / H = -(1 / H) * z + x / H - (x - y) / H := by field_simp [hHne]; ring
      rw [hu1, hu2]; ring
    simp_rw [harg]
    rw [intervalIntegral.integral_const_mul, hcomp]
    field_simp [hHne]
  linarith

/-- Discrete kernel `K_H(d) = (1 / H) * ∫_0^1 ∫_0^1 linAutocorr ((d + u - v) / H) dv du`. -/
private noncomputable def discreteKernel (H : ℝ) (d : ℤ) : ℝ :=
  (1 / H) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    Erdos30.linAutocorr (((d : ℝ) + u - v) / H)

private lemma discreteKernel_nonneg {H : ℝ} (hH : 0 < H) (d : ℤ) : 0 ≤ discreteKernel H d := by
  unfold discreteKernel
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro u _
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro v _
  exact Erdos30.linAutocorr_nonneg _

private lemma linAutocorr_continuous : Continuous Erdos30.linAutocorr := by
  have heq : Erdos30.linAutocorr =
      fun s => (2 / 3 : ℝ) * (max 0 (1 - |s|)) ^ 2 * (2 + min 1 |s|) := by
    ext s
    unfold Erdos30.linAutocorr
    split_ifs with h
    · rw [max_eq_right (by linarith), min_eq_right h]
    · push Not at h
      rw [max_eq_left (by linarith)]
      ring
  rw [heq]
  fun_prop

private lemma discreteKernel_zero_le {H : ℝ} (hH : 0 < H) :
    discreteKernel H 0 ≤ 4 / (3 * H) := by
  unfold discreteKernel
  have h1 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      Erdos30.linAutocorr ((((0 : ℤ) : ℝ) + u - v) / H) ≤
      ∫ _u in (0 : ℝ)..1, (4 / 3 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · have hcont : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1,
          Erdos30.linAutocorr ((((0 : ℤ) : ℝ) + u - v) / H)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u v => Erdos30.linAutocorr ((((0 : ℤ) : ℝ) + u - v) / H))
        exact linAutocorr_continuous.comp (by fun_prop)
      exact hcont.intervalIntegrable 0 1
    · exact intervalIntegrable_const
    · intro u _
      have hv : ∫ v in (0 : ℝ)..1, Erdos30.linAutocorr ((((0 : ℤ) : ℝ) + u - v) / H) ≤
          ∫ _v in (0 : ℝ)..1, (4 / 3 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        · exact (linAutocorr_continuous.comp (by fun_prop)).intervalIntegrable 0 1
        · exact intervalIntegrable_const
        · intro v _; exact Erdos30.linAutocorr_le_four_thirds _
      simpa using hv
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / H)
  calc discreteKernel H 0 ≤ (1 / H) * (4 / 3) := hmul
    _ = 4 / (3 * H) := by ring

private lemma smoothedAtom_abs_le_one {H : ℝ} (hH : 0 < H) (b : ℕ) (z : ℝ) :
    |smoothedAtom H b z| ≤ 1 := by
  rw [smoothedAtom_eq_antideriv hH b z]
  have hanti_bd : ∀ u, 0 ≤ scaledWAntideriv H u ∧ scaledWAntideriv H u ≤ 1 := fun u => by
    unfold scaledWAntideriv
    split_ifs with h1 h2
    · constructor <;> norm_num
    · have ht0 : 0 ≤ u / H := div_nonneg (le_of_lt (not_le.mp h1)) hH.le
      have ht1 : u / H ≤ 1 := (div_le_one hH).mpr h2
      constructor <;> nlinarith
    · constructor <;> norm_num
  have ha1 := hanti_bd ((b : ℝ) + 1 - z)
  have ha2 := hanti_bd ((b : ℝ) - z)
  rw [abs_le]; constructor <;> linarith

private lemma scaledW_inner_smoothedAtom {H : ℝ} (hH : 0 < H) {N b : ℕ} (hb : b < N)
    {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    ∫ z in Set.Ioc (-H) (N : ℝ), scaledW H (x - z) * smoothedAtom H b z =
      (1 / H) * ∫ y in (b : ℝ)..((b : ℝ) + 1), Erdos30.linAutocorr ((x - y) / H) := by
  have hHN : -H ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hbN : (b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hb
  set μb := volume.restrict (Set.Ioc (b : ℝ) ((b : ℝ) + 1))
  set ν := volume.restrict (Set.Ioc (-H) (N : ℝ))
  have : IsFiniteMeasure μb := ⟨by simp [μb]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hprod2 : Integrable (fun p : ℝ × ℝ => scaledW H (x - p.2) * scaledW H (p.1 - p.2))
      (μb.prod ν) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => scaledW H (x - p.2)) :=
      (scaledW_measurable H).comp (measurable_const.sub measurable_snd)
    have hm2 : Measurable (fun p : ℝ × ℝ => scaledW H (p.1 - p.2)) :=
      (scaledW_measurable H).comp (measurable_fst.sub measurable_snd)
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 / H) * (2 / H)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledW_nonneg hH _),
      abs_of_nonneg (scaledW_nonneg hH _)]
    exact mul_le_mul (scaledW_le hH _) (scaledW_le hH _) (scaledW_nonneg hH _) (by positivity)
  have hrew : ∫ z, scaledW H (x - z) * smoothedAtom H b z ∂ν =
      ∫ z, (∫ y, scaledW H (x - z) * scaledW H (y - z) ∂μb) ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z _
    dsimp only
    unfold smoothedAtom
    rw [intervalIntegral.integral_of_le (by linarith : (b : ℝ) ≤ (b : ℝ) + 1),
      ← MeasureTheory.integral_const_mul]
  change ∫ z, scaledW H (x - z) * smoothedAtom H b z ∂ν = _
  rw [hrew, ← MeasureTheory.integral_integral_swap hprod2,
    intervalIntegral.integral_of_le (by linarith : (b : ℝ) ≤ (b : ℝ) + 1),
    ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  dsimp only
  rw [← intervalIntegral.integral_of_le hHN]
  exact scaledW_inner_autocorr hH hx0 hxN
    (le_trans (Nat.cast_nonneg b) (le_of_lt hy.1)) (le_trans hy.2 hbN)

/-- Pairwise smoothed-atom inner product equals `discreteKernel H (a - b)`. -/
private lemma smoothedAtom_inner_eq_discreteKernel {H : ℝ} (hH : 0 < H) {N a b : ℕ}
    (ha : a < N) (hb : b < N) :
    ∫ z in (-H)..(N : ℝ), smoothedAtom H a z * smoothedAtom H b z =
      discreteKernel H ((a : ℤ) - (b : ℤ)) := by
  have hHN : -H ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have haN : (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
  set μa := volume.restrict (Set.Ioc (a : ℝ) ((a : ℝ) + 1))
  set ν := volume.restrict (Set.Ioc (-H) (N : ℝ))
  have : IsFiniteMeasure μa := ⟨by simp [μa]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  -- Step 1: Swap `z` with `x`
  have hprod1 : Integrable (fun p : ℝ × ℝ => scaledW H (p.1 - p.2) * smoothedAtom H b p.2)
      (μa.prod ν) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => scaledW H (p.1 - p.2)) :=
      (scaledW_measurable H).comp (measurable_fst.sub measurable_snd)
    have hm2 : Measurable (fun p : ℝ × ℝ => smoothedAtom H b p.2) :=
      (smoothedAtom_continuous hH b).measurable.comp measurable_snd
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 / H) * 1) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledW_nonneg hH _)]
    exact mul_le_mul (scaledW_le hH _) (smoothedAtom_abs_le_one hH b p.2) (abs_nonneg _) (by positivity)
  have hstep1 : ∫ z in (-H)..(N : ℝ), smoothedAtom H a z * smoothedAtom H b z =
      ∫ x, (∫ z, scaledW H (x - z) * smoothedAtom H b z ∂ν) ∂μa := by
    rw [intervalIntegral.integral_of_le hHN]
    have hlhs : ∫ z, smoothedAtom H a z * smoothedAtom H b z ∂ν =
        ∫ z, (∫ x, scaledW H (x - z) * smoothedAtom H b z ∂μa) ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z _
      dsimp only
      unfold smoothedAtom
      rw [intervalIntegral.integral_of_le (by linarith : (a : ℝ) ≤ (a : ℝ) + 1),
        ← MeasureTheory.integral_mul_const]
    rw [hlhs, ← MeasureTheory.integral_integral_swap hprod1]
  rw [hstep1]
  -- Step 2: Apply `scaledW_inner_smoothedAtom` for each `x ∈ (a, a+1]`
  have hstep2 : ∀ x ∈ Set.Ioc (a : ℝ) ((a : ℝ) + 1),
      ∫ z, scaledW H (x - z) * smoothedAtom H b z ∂ν =
        (1 / H) * ∫ y in (b : ℝ)..((b : ℝ) + 1), Erdos30.linAutocorr ((x - y) / H) :=
    fun x hx => scaledW_inner_smoothedAtom hH hb
      (le_trans (Nat.cast_nonneg a) (le_of_lt hx.1)) (le_trans hx.2 haN)
  rw [setIntegral_congr_fun measurableSet_Ioc hstep2, MeasureTheory.integral_const_mul]
  -- Step 3: Shift `x = a + u`, `y = b + v`
  unfold discreteKernel
  have hstep3 : ∫ x, (∫ y in (b : ℝ)..((b : ℝ) + 1), Erdos30.linAutocorr ((x - y) / H)) ∂μa =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        Erdos30.linAutocorr (((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) + u - v) / H) := by
    rw [← intervalIntegral.integral_of_le (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)]
    have hshift_x := intervalIntegral.integral_comp_add_left
      (f := fun x : ℝ => ∫ y in (b : ℝ)..((b : ℝ) + 1), Erdos30.linAutocorr ((x - y) / H))
      (a : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [add_zero] at hshift_x
    rw [← hshift_x]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    have hshift_y := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => Erdos30.linAutocorr (((a : ℝ) + u - y) / H))
      (b : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [add_zero] at hshift_y
    rw [← hshift_y]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    have harg : ((a : ℝ) + u - ((b : ℝ) + v)) / H = ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) + u - v) / H := by
      push_cast; ring
    rw [harg]
  rw [hstep3]

/-- Any subinterval integral of `linAutocorr` is at most `1`. -/
private lemma linAutocorr_intervalIntegral_le_one {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, Erdos30.linAutocorr s ≤ 1 := by
  rw [intervalIntegral.integral_of_le hab]
  have hsub : ∫ s in Set.Ioc a b, Erdos30.linAutocorr s =
      ∫ s in Set.Ioc a b ∩ Set.Icc (-1 : ℝ) 1, Erdos30.linAutocorr s := by
    rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hgt : ¬ |s| ≤ 1 := fun h => hs (abs_le.mp h)
      simp [Erdos30.linAutocorr, hgt]
  rw [hsub]
  have hmono : ∫ s in Set.Ioc a b ∩ Set.Icc (-1 : ℝ) 1, Erdos30.linAutocorr s ≤
      ∫ s in Set.Icc (-1 : ℝ) 1, Erdos30.linAutocorr s := by
    apply MeasureTheory.setIntegral_mono_set
    · exact linAutocorr_continuous.integrableOn_Icc
    · exact Filter.Eventually.of_forall Erdos30.linAutocorr_nonneg
    · exact Filter.Eventually.of_forall (fun _ hx => hx.2)
  have heq1 : ∫ s in Set.Icc (-1 : ℝ) 1, Erdos30.linAutocorr s = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    exact Erdos30.linAutocorr_integral_eq_one
  linarith

/-- Sum of `discreteKernel H d` over any symmetric integer range `[-M, M]` is at most `1`. -/
private lemma sum_discreteKernel_le_one {H : ℝ} (hH : 0 < H) (M : ℕ) :
    ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), discreteKernel H d ≤ 1 := by
  unfold discreteKernel
  rw [← Finset.mul_sum]
  -- Swap `u` and `v` in each term via Fubini on `[0, 1] × [0, 1]`
  have hswap : ∀ d : ℤ,
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        Erdos30.linAutocorr (((d : ℝ) + u - v) / H)) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Erdos30.linAutocorr (((d : ℝ) + u - v) / H) := by
    intro d
    set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Erdos30.linAutocorr (((d : ℝ) + p.1 - p.2) / H)) :=
      linAutocorr_continuous.comp (by fun_prop)
    have hint : Integrable (fun p : ℝ × ℝ =>
        Erdos30.linAutocorr (((d : ℝ) + p.1 - p.2) / H)) (μ.prod μ) :=
      Integrable.of_bound hcont.aestronglyMeasurable (4 / 3) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Erdos30.linAutocorr_nonneg _)]
        exact Erdos30.linAutocorr_le_four_thirds _)
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.integral_integral_swap hint
  simp_rw [hswap]
  have hcont_v : ∀ d : ℤ, IntervalIntegrable
      (fun v : ℝ => ∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H))
      volume 0 1 := by
    intro d
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v u => Erdos30.linAutocorr (((d : ℝ) + u - v) / H))
      (linAutocorr_continuous.comp (by fun_prop)) 0 1).intervalIntegrable 0 1
  rw [← my_intervalIntegral_finset_sum (fun d _ => hcont_v d)]
  -- For each `v ∈ [0, 1]`, the sum over `d ∈ [-M, M]` telescopes into a single integral `≤ H`!
  have hinner : ∀ v : ℝ,
      (∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H)) ≤ H := by
    intro v
    -- Reindex `d = (j : ℤ) - M` for `j ∈ Finset.range (2 * M + 1)`
    have hreindex :
        ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H)) =
        ∑ j ∈ Finset.range (2 * M + 1),
          ∫ t in ((-(M : ℝ) + (j : ℝ) - v))..((-(M : ℝ) + ((j + 1 : ℕ) : ℝ) - v)),
            Erdos30.linAutocorr (t / H) := by
      refine Finset.sum_bij (fun d _ => (d + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        simp only [Finset.mem_range]
        omega
      · intro d1 hd1 d2 hd2 h
        simp only [Finset.mem_Icc] at hd1 hd2
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - (M : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd_eq : (d : ℝ) = -(M : ℝ) + (((d + (M : ℤ)).toNat : ℕ) : ℝ) := by
          have : (d + (M : ℤ)).toNat = (d + (M : ℤ)) := Int.toNat_of_nonneg (by omega)
          have h1 : (((d + (M : ℤ)).toNat : ℕ) : ℝ) = (d : ℝ) + (M : ℝ) := by exact_mod_cast this
          linarith
        have hsh := intervalIntegral.integral_comp_add_left
          (f := fun t : ℝ => Erdos30.linAutocorr (t / H))
          ((d : ℝ) - v) (a := (0 : ℝ)) (b := 1)
        have harg : (fun u : ℝ => Erdos30.linAutocorr (((d : ℝ) - v + u) / H)) =
            fun u => Erdos30.linAutocorr (((d : ℝ) + u - v) / H) := by
          ext u; congr 1; ring
        rw [harg] at hsh
        rw [hsh]
        congr 1
        · linarith
        · push_cast; linarith
    rw [hreindex]
    have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ => -(M : ℝ) + (j : ℝ) - v)
      (f := fun t : ℝ => Erdos30.linAutocorr (t / H))
      (n := 2 * M + 1)
      (fun k _ => (linAutocorr_continuous.comp (by fun_prop)).intervalIntegrable _ _)
    rw [htele]
    -- Change variable `s = t / H`
    have hHne : H ≠ 0 := ne_of_gt hH
    have hcomp := intervalIntegral.integral_comp_div
      (f := Erdos30.linAutocorr)
      (a := -(M : ℝ) + (0 : ℕ) - v) (b := -(M : ℝ) + ((2 * M + 1 : ℕ) : ℝ) - v) hHne
    rw [hcomp]
    have hle : (-(M : ℝ) + (0 : ℕ) - v) / H ≤ (-(M : ℝ) + ((2 * M + 1 : ℕ) : ℝ) - v) / H := by
      apply div_le_div_of_nonneg_right _ hH.le
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
    have h1 := linAutocorr_intervalIntegral_le_one hle
    simp only [smul_eq_mul]
    nlinarith
  have hint_sum : IntervalIntegrable (fun v : ℝ => ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H)) volume 0 1 :=
    my_intervalIntegrable_finset_sum _ (fun d _ => hcont_v d)
  have hbd : ∫ v in (0 : ℝ)..1, (∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H)) ≤
      ∫ _v in (0 : ℝ)..1, H :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_sum intervalIntegrable_const
      (fun v _ => hinner v)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 1 / H)
  have hHne : H ≠ 0 := ne_of_gt hH
  calc (1 / H) * ∫ v in (0 : ℝ)..1, ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∫ u in (0 : ℝ)..1, Erdos30.linAutocorr (((d : ℝ) + u - v) / H)
      ≤ (1 / H) * H := hmul
    _ = 1 := by field_simp [hHne]

/-- Elementary interval Cauchy-Schwarz inequality `(∫ f * g)^2 ≤ (∫ f^2) * (∫ g^2)`. -/
private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x => (f x) ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x => (g x) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x in a..b, (f x) ^ 2) - 2 * t * (∫ x in a..b, f x * g x) +
      t ^ 2 * (∫ x in a..b, (g x) ^ 2) := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (f x - t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => ((f x) ^ 2 - (2 * t) * (f x * g x)) + (t ^ 2) * (g x) ^ 2 := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_add (hf2.sub (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hf2 (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  set A := ∫ x in a..b, (f x) ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, (g x) ^ 2
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  rcases eq_or_lt_of_le hC0 with hCzero | hCpos
  · by_cases hB : B = 0
    · rw [hB, ← hCzero]; simp
    · have h1 := hquad ((A + 1) / (2 * B))
      rw [← hCzero] at h1
      have : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB]
      linarith
  · have h1 := hquad (B / C)
    have hmul := mul_nonneg hCpos.le h1
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hid : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hCne]; ring
    linarith

/-- **Master Continuous Renewal Inequality (Paper 78, Proposition 3.1)** proved directly
    from `IsGammaGolomb γ A` on `Finset ℕ` with zero black-box assumptions. -/
theorem master_continuous_renewal_ineq {γ N : ℕ} (_hγ : 1 ≤ γ) (hN : 1 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N) (hG : IsGammaGolomb γ A)
    (hk : γ ≤ A.card) {H : ℝ} (hH : 0 < H) :
    ((A.card : ℝ) ^ 2) ≤
      ((γ : ℝ) + 4 * ((A.card : ℝ) - γ) / (3 * H)) *
      ((N : ℝ) + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + (N : ℝ) / H)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHN : -H ≤ (N : ℝ) := by linarith
  -- Define `G(z) = ∑ a ∈ A, smoothedAtom H a z` and `T(z) = renewalOmega ((z + H) / H)`
  let G : ℝ → ℝ := fun z => ∑ a ∈ A, smoothedAtom H a z
  let T : ℝ → ℝ := fun z => Erdos30.renewalOmega ((z + H) / H)
  have hG_cont : Continuous G :=
    my_continuous_finset_sum A (fun a _ => smoothedAtom_continuous hH a)
  have hG2_int : IntervalIntegrable (fun z => (G z) ^ 2) volume (-H) (N : ℝ) :=
    (hG_cont.pow 2).intervalIntegrable _ _
  have hT2_int : IntervalIntegrable (fun z => (T z) ^ 2) volume (-H) (N : ℝ) :=
    renewalOmega_scaled_sq_intervalIntegrable hH hNpos.le
  have hGT_int : IntervalIntegrable (fun z => G z * T z) volume (-H) (N : ℝ) :=
    (renewalOmega_scaled_intervalIntegrable hH hNpos.le).continuousOn_mul hG_cont.continuousOn
  -- 1. Inner product `∫ G * T = A.card`
  have hGT_eq : ∫ z in (-H)..(N : ℝ), G z * T z = (A.card : ℝ) := by
    have hexp : (fun z => G z * T z) = fun z => ∑ a ∈ A, smoothedAtom H a z * T z := by
      ext z; simp only [G, Finset.sum_mul]
    rw [hexp, my_intervalIntegral_finset_sum]
    · have hterm : ∀ a ∈ A, ∫ z in (-H)..(N : ℝ), smoothedAtom H a z * T z = 1 :=
        fun a ha => smoothedAtom_inner_table_eq_one hH (Finset.mem_range.mp (hA ha))
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro a _
      exact (renewalOmega_scaled_intervalIntegrable hH hNpos.le).continuousOn_mul
        (smoothedAtom_continuous hH a).continuousOn
  -- 2. Table energy `∫ T^2 = N + (2/3) H + H * E(1 + N/H)`
  have hT2_eq : ∫ z in (-H)..(N : ℝ), (T z) ^ 2 =
      (N : ℝ) + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + (N : ℝ) / H) :=
    Erdos30.table_energy_exact hH hNpos
  -- 3. Smoothed energy bound `∫ G^2 ≤ γ + 4 * (A.card - γ) / (3 * H)`
  have hG2_le : ∫ z in (-H)..(N : ℝ), (G z) ^ 2 ≤
      (γ : ℝ) + 4 * ((A.card : ℝ) - γ) / (3 * H) := by
    have hexp : (fun z => (G z) ^ 2) =
        fun z => ∑ p ∈ A ×ˢ A, smoothedAtom H p.1 z * smoothedAtom H p.2 z := by
      ext z
      simp only [G, sq, Finset.sum_mul_sum, Finset.sum_product]
    rw [hexp, my_intervalIntegral_finset_sum]
    · have hpair : ∑ p ∈ A ×ˢ A, ∫ z in (-H)..(N : ℝ), smoothedAtom H p.1 z * smoothedAtom H p.2 z =
          ∑ p ∈ A ×ˢ A, discreteKernel H ((p.1 : ℤ) - (p.2 : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_product] at hp
        exact smoothedAtom_inner_eq_discreteKernel hH
          (Finset.mem_range.mp (hA hp.1)) (Finset.mem_range.mp (hA hp.2))
      rw [hpair]
      -- Group `A ×ˢ A` by difference `d ∈ Icc (-N) N`
      have hmaps : ∀ p ∈ A ×ˢ A, (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro p hp
        rw [Finset.mem_product] at hp
        have h1 : p.1 < N := Finset.mem_range.mp (hA hp.1)
        have h2 : p.2 < N := Finset.mem_range.mp (hA hp.2)
        simp only [Finset.mem_Icc]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      -- Simplify each fiber sum to `card * discreteKernel H d`
      have hfib : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d),
            discreteKernel H ((p.1 : ℤ) - (p.2 : ℤ)) =
          (((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)).card : ℝ) *
            discreteKernel H d := by
        intro d _
        have hcongr : ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d),
            discreteKernel H ((p.1 : ℤ) - (p.2 : ℤ)) =
            ∑ _p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d),
              discreteKernel H d := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [hp.2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hfib]
      -- Split `d = 0` vs `d ≠ 0`
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hdiag_card : ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = 0)).card = A.card := by
        have hdiag_eq : (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = 0) =
            A.image (fun a => (a, a)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, hy⟩, hxy⟩
            exact ⟨x, hx, rfl, by omega⟩
          · rintro ⟨a, ha, rfl, rfl⟩
            exact ⟨⟨ha, ha⟩, by omega⟩
        rw [hdiag_eq, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      rw [hdiag_card]
      have hrest : ∑ d ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
            (((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)).card : ℝ) *
              discreteKernel H d ≤
          ∑ d ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, (γ : ℝ) * discreteKernel H d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG d hd0) (discreteKernel_nonneg hH d)
      have hsum_all : (γ : ℝ) * discreteKernel H 0 +
          ∑ d ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, (γ : ℝ) * discreteKernel H d =
          (γ : ℝ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), discreteKernel H d := by
        rw [Finset.mul_sum]
        exact Finset.add_sum_erase _ (fun d => (γ : ℝ) * discreteKernel H d) h0mem
      have hkγ : (0 : ℝ) ≤ (A.card : ℝ) - γ := by
        have : (γ : ℝ) ≤ A.card := by exact_mod_cast hk
        linarith
      have hK0 := discreteKernel_zero_le hH
      have hKsum := sum_discreteKernel_le_one hH N
      have hγnn : (0 : ℝ) ≤ (γ : ℝ) := Nat.cast_nonneg γ
      have hstep : (A.card : ℝ) * discreteKernel H 0 +
          ∑ d ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, (γ : ℝ) * discreteKernel H d =
          ((A.card : ℝ) - γ) * discreteKernel H 0 +
          (γ : ℝ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), discreteKernel H d := by
        linarith
      have hprod1 : ((A.card : ℝ) - γ) * discreteKernel H 0 ≤ ((A.card : ℝ) - γ) * (4 / (3 * H)) :=
        mul_le_mul_of_nonneg_left hK0 hkγ
      have hprod2 : (γ : ℝ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), discreteKernel H d ≤ (γ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hKsum hγnn
      have hmul_eq : ((A.card : ℝ) - γ) * (4 / (3 * H)) = 4 * ((A.card : ℝ) - γ) / (3 * H) := by ring
      linarith
    · intro p _
      exact ((smoothedAtom_continuous hH p.1).mul (smoothedAtom_continuous hH p.2)).intervalIntegrable _ _
  -- 4. Combine via Cauchy-Schwarz
  have hcs := intervalIntegral_cauchy_schwarz hHN hG2_int hT2_int hGT_int
  rw [hGT_eq, hT2_eq] at hcs
  have hT2_nn : 0 ≤ (N : ℝ) + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + (N : ℝ) / H) := by
    rw [← hT2_eq]
    exact intervalIntegral.integral_nonneg hHN (fun _ _ => sq_nonneg _)
  exact le_trans hcs (mul_le_mul_of_nonneg_right hG2_le hT2_nn)

/-- Monotonicity of table energy `N + (2/3) H + H * E(1 + N/H)` in `N > 0`. -/
private lemma table_energy_mono {H N₁ N₂ : ℝ} (hH : 0 < H) (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂) :
    N₁ + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + N₁ / H) ≤
    N₂ + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + N₂ / H) := by
  rw [← Erdos30.table_energy_exact hH hN₁,
      ← Erdos30.table_energy_exact hH (lt_of_lt_of_le hN₁ hN)]
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (renewalOmega_scaled_sq_intervalIntegrable hH hN₁.le)
    ((renewalOmega_scaled_sq_intervalIntegrable hH (le_trans hN₁.le hN)).mono_set
      (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; exact ⟨by linarith, hN⟩)
        (by rw [Set.mem_uIcc]; left; exact ⟨by linarith, le_rfl⟩)))
  have hnn : 0 ≤ ∫ z in N₁..N₂, (Erdos30.renewalOmega ((z + H) / H)) ^ 2 :=
    intervalIntegral.integral_nonneg hN (fun _ _ => sq_nonneg _)
  linarith

/-! ### Section 1.2: Paper 78 Theorem B - Universal All-N, All-gamma Cardinality Bound -/

/-- Exact rational margin positivity for Theorem B across all `x = M - 1 ≥ 1`:
    `(20/27) * x + 56/81 > renewalE (1 + x) * (4 x^3 + (8/3) x^2 + (16/9) x - 20/27)`. -/
private lemma theoremB_margin_pos {x : ℝ} (hx : 1 ≤ x) :
    Erdos30.renewalE (1 + x) *
      (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) <
    (20 / 27 : ℝ) * x + 56 / 81 := by
  have hP_pos : 0 < 4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27 := by
    nlinarith [sq_nonneg x]
  by_cases hx2 : x ≤ 2
  · have hE := Erdos30.renewalE_bound_Icc_two_three (M := 1 + x) (by linarith) (by linarith)
    set t : ℝ := x - 1
    have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ 1 - t := by linarith
    have hx_eq : x = 1 + t := by ring
    have hbern : ((20 / 27 : ℝ) * x + 56 / 81) -
        (1681 / 37500 : ℝ) * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) =
        (91696 / 84375 : ℝ) * (1 - t) ^ 3 +
        (17687 / 16875 : ℝ) * (3 * t * (1 - t) ^ 2) +
        (66683 / 84375 : ℝ) * (3 * t ^ 2 * (1 - t)) +
        (11311 / 84375 : ℝ) * t ^ 3 := by
      rw [hx_eq]; ring
    have hpos : (11311 / 84375 : ℝ) * ((1 - t) + t) ^ 3 ≤
        ((20 / 27 : ℝ) * x + 56 / 81) -
        (1681 / 37500 : ℝ) * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) := by
      rw [hbern]
      have h1 : (11311 / 84375 : ℝ) * ((1 - t) + t) ^ 3 =
          (11311 / 84375 : ℝ) * (1 - t) ^ 3 +
          (11311 / 84375 : ℝ) * (3 * t * (1 - t) ^ 2) +
          (11311 / 84375 : ℝ) * (3 * t ^ 2 * (1 - t)) +
          (11311 / 84375 : ℝ) * t ^ 3 := by ring
      rw [h1]
      have hterm0 : (11311 / 84375 : ℝ) * (1 - t) ^ 3 ≤ (91696 / 84375 : ℝ) * (1 - t) ^ 3 :=
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht1 3)
      have hterm1 : (11311 / 84375 : ℝ) * (3 * t * (1 - t) ^ 2) ≤
          (17687 / 16875 : ℝ) * (3 * t * (1 - t) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hterm2 : (11311 / 84375 : ℝ) * (3 * t ^ 2 * (1 - t)) ≤
          (66683 / 84375 : ℝ) * (3 * t ^ 2 * (1 - t)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hsum1 : ((1 - t) + t) ^ 3 = 1 := by ring
    rw [hsum1, mul_one] at hpos
    have hmul := mul_le_mul_of_nonneg_right hE hP_pos.le
    linarith
  · push Not at hx2
    by_cases hx3 : x ≤ 3
    · have hE := Erdos30.renewalE_bound_Icc_three_four (M := 1 + x) (by linarith) (by linarith)
      set t : ℝ := x - 2
      have ht0 : 0 ≤ t := by linarith
      have ht1 : 0 ≤ 1 - t := by linarith
      have hx_eq : x = 2 + t := by ring
      have hbern : ((20 / 27 : ℝ) * x + 56 / 81) -
          (1 / 60 : ℝ) * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) =
          (191 / 135 : ℝ) * (1 - t) ^ 3 +
          (179 / 135 : ℝ) * (3 * t * (1 - t) ^ 2) +
          (49 / 45 : ℝ) * (3 * t ^ 2 * (1 - t)) +
          (86 / 135 : ℝ) * t ^ 3 := by
        rw [hx_eq]; ring
      have hpos : (86 / 135 : ℝ) * ((1 - t) + t) ^ 3 ≤
          ((20 / 27 : ℝ) * x + 56 / 81) -
          (1 / 60 : ℝ) * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) := by
        rw [hbern]
        have h1 : (86 / 135 : ℝ) * ((1 - t) + t) ^ 3 =
            (86 / 135 : ℝ) * (1 - t) ^ 3 +
            (86 / 135 : ℝ) * (3 * t * (1 - t) ^ 2) +
            (86 / 135 : ℝ) * (3 * t ^ 2 * (1 - t)) +
            (86 / 135 : ℝ) * t ^ 3 := by ring
        rw [h1]
        have hterm0 : (86 / 135 : ℝ) * (1 - t) ^ 3 ≤ (191 / 135 : ℝ) * (1 - t) ^ 3 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht1 3)
        have hterm1 : (86 / 135 : ℝ) * (3 * t * (1 - t) ^ 2) ≤
            (179 / 135 : ℝ) * (3 * t * (1 - t) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hterm2 : (86 / 135 : ℝ) * (3 * t ^ 2 * (1 - t)) ≤
            (49 / 45 : ℝ) * (3 * t ^ 2 * (1 - t)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith
      have hsum1 : ((1 - t) + t) ^ 3 = 1 := by ring
      rw [hsum1, mul_one] at hpos
      have hmul := mul_le_mul_of_nonneg_right hE hP_pos.le
      linarith
    · push Not at hx3
      -- `x > 3`, so `M = 1 + x > 4`
      have hE := Erdos30.renewalE_bound_from_four (M := 1 + x) (by linarith)
      set n : ℕ := Nat.floor (1 + x - 4)
      have hn_le : (n : ℝ) ≤ x - 3 := by
        have := Nat.floor_le (show (0 : ℝ) ≤ 1 + x - 4 by linarith)
        linarith
      have hx_lt : x < (n : ℝ) + 4 := by
        have := Nat.lt_floor_add_one (1 + x - 4)
        linarith
      -- `P(x) ≤ 4(n+4)^3 + (8/3)(n+4)^2 + (16/9)(n+4)`
      have hPx : 4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27 ≤
          4 * ((n : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((n : ℝ) + 4) ^ 2 + (16 / 9 : ℝ) * ((n : ℝ) + 4) := by
        have hx0 : 0 ≤ x := by linarith
        have h1 : x ^ 2 ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
        have h2 : x ^ 3 ≤ ((n : ℝ) + 4) ^ 3 := by nlinarith
        linarith
      -- Show `(1/2)^n * (4(n+4)^3 + (8/3)(n+4)^2 + (16/9)(n+4)) ≤ 2752 / 9` by induction on `n`
      have hind : ∀ k : ℕ, (1 / 2 : ℝ) ^ k *
          (4 * ((k : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((k : ℝ) + 4) ^ 2 + (16 / 9 : ℝ) * ((k : ℝ) + 4)) ≤
          2752 / 9 := by
        intro k
        induction k with
        | zero => norm_num
        | succ m ih =>
          have hstep : 4 * (((m + 1 : ℕ) : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4) ^ 2 +
              (16 / 9 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4) ≤
              2 * (4 * ((m : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((m : ℝ) + 4) ^ 2 + (16 / 9 : ℝ) * ((m : ℝ) + 4)) := by
            push_cast
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hdiff : 2 * (4 * ((m : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((m : ℝ) + 4) ^ 2 +
                (16 / 9 : ℝ) * ((m : ℝ) + 4)) -
                (4 * ((m : ℝ) + 1 + 4) ^ 3 + (8 / 3 : ℝ) * ((m : ℝ) + 1 + 4) ^ 2 +
                (16 / 9 : ℝ) * ((m : ℝ) + 1 + 4)) =
                4 * (m : ℝ) ^ 3 + (116 / 3 : ℝ) * (m : ℝ) ^ 2 + (916 / 9 : ℝ) * (m : ℝ) + 36 := by ring
            have hnn : 0 ≤ 4 * (m : ℝ) ^ 3 + (116 / 3 : ℝ) * (m : ℝ) ^ 2 +
                (916 / 9 : ℝ) * (m : ℝ) + 36 := by positivity
            linarith
          have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          calc (1 / 2 : ℝ) ^ (m + 1) *
                (4 * (((m + 1 : ℕ) : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4) ^ 2 +
                (16 / 9 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4))
              = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m *
                (4 * (((m + 1 : ℕ) : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4) ^ 2 +
                (16 / 9 : ℝ) * (((m + 1 : ℕ) : ℝ) + 4))) := by rw [pow_succ']; ring
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m *
                (2 * (4 * ((m : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((m : ℝ) + 4) ^ 2 +
                (16 / 9 : ℝ) * ((m : ℝ) + 4)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hpow_pos) (by norm_num)
            _ = (1 / 2 : ℝ) ^ m * (4 * ((m : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((m : ℝ) + 4) ^ 2 +
                (16 / 9 : ℝ) * ((m : ℝ) + 4)) := by ring
            _ ≤ 2752 / 9 := ih
      have hmul1 : Erdos30.renewalE (1 + x) *
          (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) ≤
          ((1 / 120 : ℝ) * (1 / 2 : ℝ) ^ n) *
          (4 * ((n : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((n : ℝ) + 4) ^ 2 + (16 / 9 : ℝ) * ((n : ℝ) + 4)) := by
        calc Erdos30.renewalE (1 + x) *
              (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27)
            ≤ ((1 / 120 : ℝ) * (1 / 2 : ℝ) ^ n) *
              (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) :=
              mul_le_mul_of_nonneg_right hE hP_pos.le
          _ ≤ ((1 / 120 : ℝ) * (1 / 2 : ℝ) ^ n) *
              (4 * ((n : ℝ) + 4) ^ 3 + (8 / 3 : ℝ) * ((n : ℝ) + 4) ^ 2 +
              (16 / 9 : ℝ) * ((n : ℝ) + 4)) :=
              mul_le_mul_of_nonneg_left hPx (by positivity)
      have hbound := hind n
      -- `(1/120) * (2752/9) = 344/135 < 236/81 < (20/27) * x + 56/81` (for `x > 3`)
      linarith

/-- Standalone algebraic expansion of `Q(k₀)` for Theorem B (zero-timeout fast identity). -/
private lemma theoremB_Q_expansion {x E : ℝ} (hx : 0 < x) :
    let s : ℝ := Real.sqrt 2
    let u : ℝ := s * x
    let c : ℝ := 2 * s / 3
    let k₀ : ℝ := u ^ 2 + c * u + 4 / 9
    k₀ ^ 2 - (1 + c * (k₀ - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + s * E * u ^ 3) =
      ((20 / 27 : ℝ) * x + 56 / 81) -
      E * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) := by
  intro s u c k₀
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hu_ne : u ≠ 0 := mul_ne_zero hs_ne hx_ne
  -- Note `u^2 = 2*x^2`, `c*u = (4/3)*x`, `u^4 = 4*x^4`, `c*u^3 = (8/3)*x^3`, `s*u^3 = 4*x^3`!
  have hk0 : k₀ = 2 * x ^ 2 + (4 / 3 : ℝ) * x + 4 / 9 := by
    simp only [k₀, u, c]; linear_combination (x ^ 2 + (2 / 3 : ℝ) * x) * hs2
  have hterm : (1 + c * (k₀ - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + s * E * u ^ 3) =
      (u ^ 3 + c * (k₀ - 1)) * (u + c + s * E) := by
    field_simp [hu_ne]
  rw [hterm]
  have hprod : (u ^ 3 + c * (k₀ - 1)) * (u + c + s * E) =
      (2 * x ^ 3 + (4 / 3 : ℝ) * (k₀ - 1) / 2) * (2 * x + 4 / 3 + 2 * E) := by
    simp only [u, c]
    have h1 : (s * x) ^ 3 + 2 * s / 3 * (k₀ - 1) = s * (2 * x ^ 3 + 2 / 3 * (k₀ - 1)) := by
      linear_combination s * x ^ 3 * hs2
    have h2 : s * x + 2 * s / 3 + s * E = s * (x + 2 / 3 + E) := by ring
    rw [h1, h2]
    linear_combination (2 * x ^ 3 + 2 / 3 * (k₀ - 1)) * (x + 2 / 3 + E) * hs2
  rw [hprod, hk0]
  ring

/-- **Paper 78 Theorem B (Universal Explicit Cardinality Bound for All `γ`-Golomb Rulers)**:
    For every `γ ≥ 1`, every `N ≥ 1`, and every `γ`-Golomb ruler `A ⊆ {1, ..., N}`,
    `|A| < √(γ N) + (2√2 / 3) (γ N)^(1/4) + 4/9`. -/
theorem paper78_gamma_golomb_cardinality_end_to_end_proof
    {γ N : ℕ} (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hG : IsGammaGolomb γ A) :
    (A.card : ℝ) <
      Real.sqrt ((γ * N : ℕ) : ℝ) +
      (2 * Real.sqrt 2 / 3) * ((γ * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hγN_pos : (0 : ℝ) < ((γ * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hγ hN
  set c : ℝ := 2 * Real.sqrt 2 / 3
  set u : ℝ := ((γ * N : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hγN_pos _
  have hu2 : u ^ 2 = Real.sqrt ((γ * N : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc u ^ 2 = (((γ * N : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by norm_cast
      _ = ((γ * N : ℕ) : ℝ) ^ ((1 / 4 : ℝ) * 2) := (Real.rpow_mul hγN_pos.le _ _).symm
      _ = ((γ * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hu4 : u ^ 4 = ((γ * N : ℕ) : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((γ * N : ℕ) : ℝ)) ^ 2 := by rw [hu2]
      _ = ((γ * N : ℕ) : ℝ) := Real.sq_sqrt hγN_pos.le
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := by positivity
  have hc2 : c ^ 2 = 8 / 9 := by simp only [c]; nlinarith [hsqrt2_sq]
  have hcard_le_N : A.card ≤ N := by
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  -- Case 1: `γ * N ≤ 3`
  by_cases hsmall : γ * N ≤ 3
  · have hA_le : A.card ≤ γ * N := le_trans hcard_le_N (Nat.le_mul_of_pos_left N hγ)
    have hγN1 : 1 ≤ γ * N := Nat.mul_pos hγ hN
    have hcases : γ * N = 1 ∨ γ * N = 2 ∨ γ * N = 3 := by omega
    have hA_r : (A.card : ℝ) ≤ ((γ * N : ℕ) : ℝ) := by exact_mod_cast hA_le
    have hs2 := Erdos30.sqrt_two_gt
    have hu_ge1 : (1 : ℝ) ≤ u :=
      Real.one_le_rpow (by exact_mod_cast hγN1) (by norm_num)
    have hc_lb : (94 / 100 : ℝ) < c := by simp only [c]; linarith
    rcases hcases with h1 | h2 | h3
    · rw [h1] at hA_r ⊢; simp only [Nat.cast_one, Real.sqrt_one] at hA_r ⊢; nlinarith
    · rw [h2] at hA_r ⊢; simp only [Nat.cast_ofNat] at hA_r ⊢; nlinarith
    · rw [h3] at hA_r ⊢
      have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      simp only [Nat.cast_ofNat] at hA_r ⊢; nlinarith
  · push Not at hsmall
    -- Case 2: `A.card ≤ γ`
    by_cases hkle : A.card ≤ γ
    · have hsq : (A.card : ℝ) ^ 2 ≤ ((γ * N : ℕ) : ℝ) := by
        have h1 : A.card * A.card ≤ γ * N := Nat.mul_le_mul hkle hcard_le_N
        have h2 : ((A.card * A.card : ℕ) : ℝ) ≤ ((γ * N : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h2; nlinarith
      have hle_sqrt : (A.card : ℝ) ≤ Real.sqrt ((γ * N : ℕ) : ℝ) :=
        (Real.le_sqrt (Nat.cast_nonneg _) hγN_pos.le).mpr hsq
      linarith [mul_pos hc_pos hu_pos]
    · push Not at hkle
      -- Case 3: `γ * N ≥ 4` and `A.card > γ`
      have hge1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.mp (hA ha)).1
      obtain ⟨hA'_card, hA'_G⟩ := shift_down_card_and_golomb hG hge1
      have hA'_range : A.image (· - 1) ⊆ Finset.range N := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        have hmem := Finset.mem_Icc.mp (hA ha)
        rw [Finset.mem_range]; omega
      -- Assume for contradiction `k ≥ u^2 + c * u + 4/9`
      by_contra hcontra
      push Not at hcontra
      set k : ℝ := (A.card : ℝ)
      set k₀ : ℝ := u ^ 2 + c * u + 4 / 9
      have hk_ge : k₀ ≤ k := by rw [← hu2] at hcontra; exact hcontra
      have hu_ge_s2 : Real.sqrt 2 ≤ u := by
        have h4 : (4 : ℝ) ≤ ((γ * N : ℕ) : ℝ) := by exact_mod_cast hsmall
        have h1 : (Real.sqrt 2) ^ 4 ≤ u ^ 4 := by
          rw [hu4]
          have : (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          rw [this, hsqrt2_sq]; linarith
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 4 ≠ 0)
        linarith
      -- Choose `H = (Real.sqrt 2 / γ) * u^3`
      set H : ℝ := (Real.sqrt 2 / (γ : ℝ)) * u ^ 3
      have hH_pos : 0 < H := by positivity
      have hmaster := master_continuous_renewal_ineq hγ hN hA'_range hA'_G
        (by rw [hA'_card]; omega) hH_pos
      rw [hA'_card] at hmaster
      set x : ℝ := u / Real.sqrt 2
      have hx_ge1 : 1 ≤ x := (one_le_div (Real.sqrt_pos.mpr (by norm_num))).mpr hu_ge_s2
      have hx_pos : 0 < x := by linarith
      have hNH_eq : (N : ℝ) / H = x := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hγN_eq : (γ : ℝ) * (N : ℝ) = u ^ 4 := by
          have := hu4; push_cast at this; linarith
        simp only [H, x]
        field_simp [hγne, hu_ne, hs2ne]
        nlinarith
      rw [hNH_eq] at hmaster
      -- Rewrite the master inequality in terms of `u` and `E(1 + x)`
      set E := Erdos30.renewalE (1 + x)
      have hfac1 : (γ : ℝ) + 4 * (k - (γ : ℝ)) / (3 * H) =
          (γ : ℝ) * (1 + c * (k - (γ : ℝ)) / u ^ 3) := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        simp only [H, c]
        field_simp [hγne, hu_ne, hs2ne]
        linear_combination -2 * (k - (γ : ℝ)) * hsqrt2_sq
      have hfac2 : (N : ℝ) + (2 / 3 : ℝ) * H + H * E =
          (1 / (γ : ℝ)) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hγN_eq : (γ : ℝ) * (N : ℝ) = u ^ 4 := by
          have := hu4; push_cast at this; linarith
        simp only [H, c]
        field_simp [hγne]
        nlinarith only [hγN_eq]
      have hT_nn : 0 ≤ u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3 := by
        have h1 : 0 ≤ (N : ℝ) + (2 / 3 : ℝ) * H + H * E := by
          dsimp only [E]
          rw [← hNH_eq, ← Erdos30.table_energy_exact hH_pos hNpos]
          exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
        rw [hfac2] at h1
        have hγinv : (0 : ℝ) < 1 / (γ : ℝ) := by positivity
        nlinarith only [h1, hγinv]
      have hγ1_r : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
      have hstep1 : k ^ 2 ≤ (1 + c * (k - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) := by
        have hmul_eq : ((γ : ℝ) + 4 * (k - (γ : ℝ)) / (3 * H)) * ((N : ℝ) + (2 / 3 : ℝ) * H + H * E) =
            (1 + c * (k - (γ : ℝ)) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) := by
          rw [hfac1, hfac2]
          have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
          field_simp [hγne]
        have hmono_γ : 1 + c * (k - (γ : ℝ)) / u ^ 3 ≤ 1 + c * (k - 1) / u ^ 3 := by
          have h1 : c * (k - (γ : ℝ)) ≤ c * (k - 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hγ1_r]) hc_pos.le
          have h2 := div_le_div_of_nonneg_right h1 (pow_nonneg hu_pos.le 3)
          linarith only [h2]
        have hle2 := mul_le_mul_of_nonneg_right hmono_γ hT_nn
        have hmaster' : k ^ 2 ≤ (1 + c * (k - (γ : ℝ)) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) := by
          rw [← hmul_eq]; exact hmaster
        exact le_trans hmaster' hle2
      -- Quadratic `Q(t)` is increasing for `t ≥ k₀`
      have hE_le : E ≤ 1 / 20 := by
        dsimp only [E]
        by_cases hx2 : x ≤ 2
        · linarith only [Erdos30.renewalE_bound_Icc_two_three (M := 1 + x) (by linarith only [hx_ge1]) (by linarith only [hx2])]
        · by_cases hx3 : x ≤ 3
          · linarith only [Erdos30.renewalE_bound_Icc_three_four (M := 1 + x) (by linarith only [not_le.mp hx2]) (by linarith only [hx3])]
          · have h1 := Erdos30.renewalE_bound_from_four (M := 1 + x) (by linarith only [not_le.mp hx3])
            have hpow : (1 / 2 : ℝ) ^ (Nat.floor (1 + x - 4)) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            linarith only [h1, hpow]
      have hQ_mono : k₀ ^ 2 - (1 + c * (k₀ - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) ≤
          k ^ 2 - (1 + c * (k - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) := by
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have hdiff : (k ^ 2 - (1 + c * (k - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3)) -
            (k₀ ^ 2 - (1 + c * (k₀ - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3)) =
            (k - k₀) * (k + k₀ - (c * u + c ^ 2 + c * Real.sqrt 2 * E)) := by
          field_simp [hu_ne]; ring
        have hcs2 : c * Real.sqrt 2 = 4 / 3 := by
          simp only [c]; linear_combination (2 / 3 : ℝ) * hsqrt2_sq
        have hpos_slope : 0 ≤ k + k₀ - (c * u + c ^ 2 + c * Real.sqrt 2 * E) := by
          have hk0_eq : 2 * k₀ = 2 * u ^ 2 + 2 * c * u + 8 / 9 := by simp only [k₀]; ring
          have hu2_ge2 : 2 ≤ u ^ 2 := by nlinarith only [hu_ge_s2, hsqrt2_sq, Real.sqrt_nonneg 2]
          have hcu_pos : 0 < c * u := mul_pos hc_pos hu_pos
          rw [hc2, hcs2]
          linarith only [hk_ge, hk0_eq, hu2_ge2, hcu_pos, hE_le]
        have hnn : 0 ≤ (k - k₀) * (k + k₀ - (c * u + c ^ 2 + c * Real.sqrt 2 * E)) :=
          mul_nonneg (by linarith only [hk_ge]) hpos_slope
        linarith only [hdiff, hnn]
      -- Apply the standalone fast algebraic expansion of `Q(k₀)`
      have hQk0_eq : k₀ ^ 2 - (1 + c * (k₀ - 1) / u ^ 3) * (u ^ 4 + c * u ^ 3 + Real.sqrt 2 * E * u ^ 3) =
          ((20 / 27 : ℝ) * x + 56 / 81) -
          E * (4 * x ^ 3 + (8 / 3 : ℝ) * x ^ 2 + (16 / 9 : ℝ) * x - 20 / 27) := by
        have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hu_x : u = Real.sqrt 2 * x := by simp only [x]; field_simp [hs2ne]
        simpa only [k₀, c, hu_x] using theoremB_Q_expansion (E := E) hx_pos
      have hpos := theoremB_margin_pos hx_ge1
      linarith only [hstep1, hQ_mono, hQk0_eq, hpos]

/-- **Paper 78 Theorem B (Complete End-to-End Textbook Theorem for Sidon Sets, Erdos #30)**:
    For every `N ≥ 1` and every Sidon set `A ⊆ Finset.Icc 1 N`:
    `(A.card : ℝ) < Real.sqrt N + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) + 4 / 9`. -/
theorem paper78_erdos30_sidon_end_to_end_proof
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidonSet A) :
    (A.card : ℝ) <
      Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) + 4 / 9 := by
  have h := paper78_gamma_golomb_cardinality_end_to_end_proof (γ := 1) le_rfl hN hA
    (isGammaGolomb_one_of_isSidonSet hS)
  simpa using h

/-! ### Section 1.3: Paper 78 Theorem A - Universal Elementary Diameter Bound -/

/-- Positive-difference counting bound: for any nonempty `γ`-Golomb ruler `A`,
    `k * (k - 1) ≤ 2 * γ * diam(A)`. -/
private lemma gamma_golomb_pair_count_le_diam {γ : ℕ} {A : Finset ℕ}
    (hne : A.Nonempty) (hG : IsGammaGolomb γ A) :
    A.card * (A.card - 1) ≤ 2 * γ * (A.max' hne - A.min' hne) := by
  set D := A.max' hne - A.min' hne
  let P := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.2 < p.1)
  have hP_card : 2 * P.card = A.card * (A.card - 1) := by
    let Q := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2)
    let Diag := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 = p.2)
    have hPQ : Q.card = P.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [Q, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p _ q _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by simp only [Q, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    have hDiag : Diag.card = A.card := by
      have heq : Diag = A.image (fun a => (a, a)) := by
        ext ⟨x, y⟩; simp only [Diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    have hdisj1 : Disjoint P Q := by
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [P, Q, Finset.mem_filter] at hp hq; omega
    have hdisj2 : Disjoint (P ∪ Q) Diag := by
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [P, Q, Diag, Finset.mem_union, Finset.mem_filter] at hp hq
      rcases hp with h | h <;> omega
    have hunion : (P ∪ Q) ∪ Diag = A ×ˢ A := by
      ext p; simp only [P, Q, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq⟩
        · exact Or.inl (Or.inl ⟨h, hgt⟩)
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hPQ, hDiag, Finset.card_product] at htot
    have hmul : A.card * (A.card - 1) + A.card = A.card * A.card := by
      rcases Nat.eq_zero_or_pos A.card with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    omega
  have hmaps : ∀ p ∈ P, ((p.1 : ℤ) - (p.2 : ℤ)) ∈ (Finset.Icc 1 D).image (fun d : ℕ => (d : ℤ)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have h1 : p.1 ≤ A.max' hne := Finset.le_max' A p.1 hp.1.1
    have h2 : A.min' hne ≤ p.2 := Finset.min'_le A p.2 hp.1.2
    refine Finset.mem_image.mpr ⟨p.1 - p.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hP_le : P.card ≤ γ * D := by
    calc P.card = ∑ d ∈ (Finset.Icc 1 D).image (fun d : ℕ => (d : ℤ)),
            (P.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise hmaps]
      _ ≤ ∑ _d ∈ (Finset.Icc 1 D).image (fun d : ℕ => (d : ℤ)), γ := by
          apply Finset.sum_le_sum
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨d0, hd0, rfl⟩
          have hd0_pos : 1 ≤ d0 := (Finset.mem_Icc.mp hd0).1
          have hsub : P.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (d0 : ℤ)) ⊆
              (A ×ˢ A).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (d0 : ℤ)) := by
            intro p hp; simp only [P, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩
          exact le_trans (Finset.card_le_card hsub) (hG (d0 : ℤ) (by omega))
      _ = ((Finset.Icc 1 D).image (fun d : ℕ => (d : ℤ))).card * γ := by simp
      _ = D * γ := by
          rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)]; simp
      _ = γ * D := mul_comm D γ
  rw [mul_assoc]
  omega

set_option maxHeartbeats 600000 in
/-- **Paper 78 Theorem A (Universal Elementary Diameter Bound for All `γ`-Golomb Rulers)**:
    For every `γ ≥ 1` and every nonempty `γ`-Golomb ruler `A`,
    `diam(A) > (|A|^2 - (4√2 / 3) |A|^(3/2)) / γ`. -/
theorem paper78_gamma_golomb_diameter_end_to_end_proof
    {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℕ} (hne : A.Nonempty) (hG : IsGammaGolomb γ A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      ((A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  set k : ℕ := A.card
  have hkpos : 1 ≤ k := Finset.Nonempty.card_pos hne
  set kr : ℝ := (k : ℝ)
  have hkr_pos : 0 < kr := by dsimp only [kr]; exact_mod_cast (show 0 < k by omega)
  set D : ℕ := A.max' hne - A.min' hne
  set c : ℝ := 2 * Real.sqrt 2 / 3
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2 : c ^ 2 = 8 / 9 := by simp only [c]; nlinarith [hsqrt2_sq]
  have hkr32 : kr ^ (3 / 2 : ℝ) = kr * Real.sqrt kr := by
    rw [Real.sqrt_eq_rpow]
    calc kr ^ (3 / 2 : ℝ) = kr ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = kr ^ (1 : ℝ) * kr ^ (1 / 2 : ℝ) := Real.rpow_add hkr_pos 1 (1 / 2)
      _ = kr * kr ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  rw [gt_iff_lt, div_lt_iff₀ hγpos, hkr32]
  -- Case 1: `1 ≤ k ≤ 12`
  by_cases hk12 : k ≤ 12
  · have hpair := gamma_golomb_pair_count_le_diam hne hG
    have hpair_r : kr * (kr - 1) ≤ 2 * (γ : ℝ) * (D : ℝ) := by
      have h1 : ((k * (k - 1) : ℕ) : ℝ) ≤ ((2 * γ * D : ℕ) : ℝ) := by exact_mod_cast hpair
      push_cast [hkpos] at h1
      linarith
    have hpoly : 9 * (k + 1) ^ 2 < 128 * k := by
      interval_cases k <;> norm_num
    have hpoly_r : (9 : ℝ) * (kr + 1) ^ 2 < 128 * kr := by
      have : ((9 * (k + 1) ^ 2 : ℕ) : ℝ) < ((128 * k : ℕ) : ℝ) := by exact_mod_cast hpoly
      push_cast at this; exact this
    have hsq_lt : (kr + 1) ^ 2 < ((8 * Real.sqrt 2 / 3) * Real.sqrt kr) ^ 2 := by
      have hsq : ((8 * Real.sqrt 2 / 3) * Real.sqrt kr) ^ 2 = (128 / 9 : ℝ) * kr := by
        rw [mul_pow, Real.sq_sqrt hkr_pos.le]
        nlinarith [hsqrt2_sq]
      rw [hsq]; linarith
    have hlin : kr + 1 < (8 * Real.sqrt 2 / 3) * Real.sqrt kr := by
      have hnn : 0 ≤ (8 * Real.sqrt 2 / 3) * Real.sqrt kr := by positivity
      nlinarith
    nlinarith
  · push Not at hk12
    -- Case 2: `k ≥ 13` and `γ ≥ k`
    by_cases hγk : k ≤ γ
    · have hA_sub : A.image (· - A.min' hne) ⊆ Finset.range (D + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        have h1 := Finset.min'_le A a ha
        have h2 := Finset.le_max' A a ha
        rw [Finset.mem_range]; omega
      have hshift := shift_down_card_and_golomb (c := A.min' hne) hG (fun a ha => Finset.min'_le A a ha)
      have hk_le_D1 : k ≤ D + 1 := by
        calc k = (A.image (· - A.min' hne)).card := hshift.1.symm
          _ ≤ (Finset.range (D + 1)).card := Finset.card_le_card hA_sub
          _ = D + 1 := Finset.card_range _
      have hD_ge : kr - 1 ≤ (D : ℝ) := by
        have : (k : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hk_le_D1
        linarith
      have hγ_ge_k : kr ≤ (γ : ℝ) := by dsimp only [kr]; exact_mod_cast hγk
      have h1 : kr * (kr - 1) ≤ (D : ℝ) * (γ : ℝ) := by nlinarith
      have hs_k : (1 : ℝ) < (4 * Real.sqrt 2 / 3) * Real.sqrt kr := by
        have h13 : (1 : ℝ) ≤ Real.sqrt kr := by
          rw [Real.le_sqrt (by norm_num) hkr_pos.le]; norm_num
          dsimp only [kr]; exact_mod_cast hkpos
        have hs2 := Erdos30.sqrt_two_gt
        nlinarith
      nlinarith
    · push Not at hγk
      -- Case 3: `k ≥ 13` and `1 ≤ γ ≤ k - 1`
      by_contra hcontra
      push Not at hcontra
      have hkr13 : (13 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast (show 13 ≤ k by omega)
      have hγ_le_km1 : (γ : ℝ) ≤ kr - 1 := by
        have hle : γ + 1 ≤ k := hγk
        have hle_r : ((γ + 1 : ℕ) : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hle
        push_cast at hle_r
        linarith
      have hsqrt_k_gt : (36 / 10 : ℝ) < Real.sqrt kr := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hc_lt : c < 95 / 100 := by simp only [c]; linarith [Erdos30.sqrt_two_lt]
      have hshift := shift_down_card_and_golomb (c := A.min' hne) hG (fun a ha => Finset.min'_le A a ha)
      set N : ℕ := D + 1
      have hN1 : 1 ≤ N := by omega
      have hA'_range : A.image (· - A.min' hne) ⊆ Finset.range N := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        have h1 := Finset.min'_le A a ha
        have h2 := Finset.le_max' A a ha
        rw [Finset.mem_range]; omega
      set X : ℝ := kr ^ 2 - 2 * c * kr * Real.sqrt kr + (γ : ℝ)
      have hX_pos : 0 < X := by
        have : 2 * c * Real.sqrt kr < kr := by
          have : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
          nlinarith
        nlinarith
      set N₀ : ℝ := X / (γ : ℝ)
      have hN0_pos : 0 < N₀ := div_pos hX_pos hγpos
      have hN_le_N0 : (N : ℝ) ≤ N₀ := by
        rw [le_div_iff₀ hγpos]
        have hN_eq : (N : ℝ) = (D : ℝ) + 1 := by exact_mod_cast rfl
        have h2c : 4 * Real.sqrt 2 / 3 = 2 * c := by simp only [c]; ring
        rw [hN_eq]; simp only [X]; rw [h2c] at hcontra; linarith
      set H : ℝ := Real.sqrt (2 * (kr - (γ : ℝ)) * X) / (γ : ℝ)
      have hkmγ_pos : 0 < kr - (γ : ℝ) := by linarith
      have hH_pos : 0 < H := div_pos (Real.sqrt_pos.mpr (by positivity)) hγpos
      have hmaster := master_continuous_renewal_ineq hγ hN1 hA'_range hshift.2
        (by rw [hshift.1]; omega) hH_pos
      rw [hshift.1] at hmaster
      have hmonoN := table_energy_mono hH_pos (by exact_mod_cast hN1) hN_le_N0
      have hfac1_pos : 0 ≤ (γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H) := by positivity
      have hsplit : kr ^ 2 ≤
          ((γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H)) * (N₀ + (2 / 3 : ℝ) * H) +
          ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) *
            Erdos30.renewalE (1 + N₀ / H) := by
        have h1 := le_trans hmaster (mul_le_mul_of_nonneg_left hmonoN hfac1_pos)
        have hHne : H ≠ 0 := ne_of_gt hH_pos
        have hexp : ((γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H)) *
            (N₀ + (2 / 3 : ℝ) * H + H * Erdos30.renewalE (1 + N₀ / H)) =
            ((γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H)) * (N₀ + (2 / 3 : ℝ) * H) +
            ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) *
              Erdos30.renewalE (1 + N₀ / H) := by
          field_simp [hHne]
        linarith
      -- 1. Main term equals `(√X + c * √(k - γ))^2`
      set φγ : ℝ := Real.sqrt X + c * Real.sqrt (kr - (γ : ℝ))
      have hMain_eq : ((γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H)) * (N₀ + (2 / 3 : ℝ) * H) = φγ ^ 2 := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hHne : H ≠ 0 := ne_of_gt hH_pos
        have hγH : (γ : ℝ) * H = Real.sqrt (2 * (kr - (γ : ℝ)) * X) := by
          simp only [H]; field_simp [hγne]
        have hsq_γH : ((γ : ℝ) * H) ^ 2 = 2 * (kr - (γ : ℝ)) * X := by
          rw [hγH, Real.sq_sqrt (by positivity)]
        have hsqrt_prod : Real.sqrt (2 * (kr - (γ : ℝ)) * X) =
            Real.sqrt 2 * Real.sqrt (kr - (γ : ℝ)) * Real.sqrt X := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (kr - (γ : ℝ))),
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hXsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
        have hksq : Real.sqrt (kr - (γ : ℝ)) ^ 2 = kr - (γ : ℝ) := Real.sq_sqrt hkmγ_pos.le
        have hLHS : ((γ : ℝ) + 4 * (kr - (γ : ℝ)) / (3 * H)) * (N₀ + (2 / 3 : ℝ) * H) =
            X + (2 / 3 : ℝ) * ((γ : ℝ) * H) + (4 / 3 : ℝ) * ((kr - (γ : ℝ)) * X) / ((γ : ℝ) * H) +
            (8 / 9 : ℝ) * (kr - (γ : ℝ)) := by
          simp only [N₀]; field_simp [hγne, hHne]; ring
        rw [hLHS]
        have hterm3 : (4 / 3 : ℝ) * ((kr - (γ : ℝ)) * X) / ((γ : ℝ) * H) =
            (2 / 3 : ℝ) * ((γ : ℝ) * H) := by
          have hγHne : (γ : ℝ) * H ≠ 0 := mul_ne_zero hγne hHne
          field_simp [hγHne]
          linarith only [hsq_γH]
        rw [hterm3, hγH, hsqrt_prod]
        simp only [φγ, c]
        linear_combination -hXsq - (4 / 9 : ℝ) * (Real.sqrt (kr - (γ : ℝ)) ^ 2) * hsqrt2_sq -
          (8 / 9 : ℝ) * hksq
      -- 2. Reduce `φγ ≤ φ(1) < k - 4/9` purely algebraically!
      set X₁ : ℝ := kr ^ 2 - 2 * c * kr * Real.sqrt kr + 1
      have hX1_pos : 0 < X₁ := by
        have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
        have h2c : 2 * c * Real.sqrt kr < kr := by nlinarith only [hkr13, hsqrt_k_gt, hc_lt, hksq]
        dsimp only [X₁]
        nlinarith only [h2c, hkr_pos]
      have hφ_le_φ1 : φγ ≤ Real.sqrt X₁ + c * Real.sqrt (kr - 1) := by
        have hγ1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
        have hδ : 0 ≤ (γ : ℝ) - 1 := by linarith only [hγ1]
        have hX_ge : X₁ ≤ X := by dsimp only [X, X₁]; linarith only [hγ1]
        have hsqX : Real.sqrt X - Real.sqrt X₁ ≤ ((γ : ℝ) - 1) / (2 * Real.sqrt X₁) := by
          have hsqX_eq := Real.sq_sqrt hX_pos.le
          have hsqX1_eq := Real.sq_sqrt hX1_pos.le
          have hdiff_X : X - X₁ = (γ : ℝ) - 1 := by dsimp only [X, X₁]; ring
          have hdiff_sq : (Real.sqrt X - Real.sqrt X₁) * (Real.sqrt X + Real.sqrt X₁) = (γ : ℝ) - 1 := by
            linear_combination hsqX_eq - hsqX1_eq + hdiff_X
          have hle_s := Real.sqrt_le_sqrt hX_ge
          rw [le_div_iff₀ (by positivity)]
          nlinarith only [hdiff_sq, hle_s, Real.sqrt_nonneg X₁]
        have hsqK : ((γ : ℝ) - 1) / (2 * Real.sqrt (kr - 1)) ≤
            Real.sqrt (kr - 1) - Real.sqrt (kr - (γ : ℝ)) := by
          have hkm1_pos : (0 : ℝ) < kr - 1 := by linarith only [hkr13]
          have hsq1 := Real.sq_sqrt hkm1_pos.le
          have hsq2 := Real.sq_sqrt hkmγ_pos.le
          have hdiff_sq : (Real.sqrt (kr - 1) - Real.sqrt (kr - (γ : ℝ))) *
              (Real.sqrt (kr - 1) + Real.sqrt (kr - (γ : ℝ))) = (γ : ℝ) - 1 := by
            linear_combination hsq1 - hsq2
          have hle_s := Real.sqrt_le_sqrt (show kr - (γ : ℝ) ≤ kr - 1 by linarith only [hγ1])
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hdiff_sq, hle_s, Real.sqrt_nonneg (kr - (γ : ℝ))]
        have hratio : 1 / (2 * Real.sqrt X₁) ≤ c / (2 * Real.sqrt (kr - 1)) := by
          have hkm1_pos : (0 : ℝ) < kr - 1 := by linarith only [hkr13]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (Real.sqrt (kr - 1)) ^ 2 ≤ (c * Real.sqrt X₁) ^ 2 := by
            rw [Real.sq_sqrt (by linarith only [hkr13]), mul_pow, hc2, Real.sq_sqrt hX1_pos.le]
            dsimp only [X₁]
            have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
            have h1 : 2 * c * Real.sqrt kr ≤ (19 / 10 : ℝ) * Real.sqrt kr := by
              nlinarith only [hc_lt, Real.sqrt_nonneg kr]
            have h2 : (19 / 10 : ℝ) * Real.sqrt kr ≤ (6 / 10 : ℝ) * kr := by
              nlinarith only [hsqrt_k_gt, hksq]
            nlinarith only [h1, h2, hkr13]
          have h1 : Real.sqrt (kr - 1) ≤ c * Real.sqrt X₁ := by
            have hnn : 0 ≤ c * Real.sqrt X₁ := by positivity
            nlinarith only [hsq, hnn, Real.sqrt_nonneg (kr - 1)]
          linarith only [h1]
        have hmul_δ := mul_le_mul_of_nonneg_left hratio hδ
        have h1 : ((γ : ℝ) - 1) / (2 * Real.sqrt X₁) ≤ c * (((γ : ℝ) - 1) / (2 * Real.sqrt (kr - 1))) := by
          calc ((γ : ℝ) - 1) / (2 * Real.sqrt X₁)
              = ((γ : ℝ) - 1) * (1 / (2 * Real.sqrt X₁)) := by ring
            _ ≤ ((γ : ℝ) - 1) * (c / (2 * Real.sqrt (kr - 1))) := hmul_δ
            _ = c * (((γ : ℝ) - 1) / (2 * Real.sqrt (kr - 1))) := by ring
        have h2 : c * (((γ : ℝ) - 1) / (2 * Real.sqrt (kr - 1))) ≤
            c * (Real.sqrt (kr - 1) - Real.sqrt (kr - (γ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqK (by positivity)
        dsimp only [φγ]; linarith only [hsqX, h1, h2]
      have hφ1_lt : Real.sqrt X₁ + c * Real.sqrt (kr - 1) < kr - 4 / 9 := by
        have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
        have hsub_pos : 0 < kr - c * Real.sqrt kr - 4 / 9 := by
          nlinarith only [hkr13, hsqrt_k_gt, hc_lt, hksq]
        have hX1_lt : X₁ < (kr - c * Real.sqrt kr - 4 / 9) ^ 2 := by
          have hid : (kr - c * Real.sqrt kr - 4 / 9) ^ 2 - X₁ =
              (8 / 9 : ℝ) * c * Real.sqrt kr - 65 / 81 := by
            dsimp only [X₁]
            linear_combination kr * hc2 + c ^ 2 * hksq
          have hs2 := Erdos30.sqrt_two_gt
          have hterm : (65 / 81 : ℝ) < (8 / 9 : ℝ) * c * Real.sqrt kr := by
            dsimp only [c]; nlinarith only [hs2, hsqrt_k_gt]
          linarith only [hid, hterm]
        have hsq1 : Real.sqrt X₁ < kr - c * Real.sqrt kr - 4 / 9 := by
          rw [Real.sqrt_lt' hsub_pos]; exact hX1_lt
        have hsq2 : Real.sqrt (kr - 1) ≤ Real.sqrt kr := Real.sqrt_le_sqrt (by linarith only)
        have hcpos : 0 < c := by positivity
        nlinarith only [hsq1, hsq2, hcpos]
      have hMain_gap : (920 / 1053 : ℝ) * kr < kr ^ 2 - φγ ^ 2 := by
        have hφ_nn : 0 ≤ φγ := by positivity
        have hφ_lt : φγ < kr - 4 / 9 := lt_of_le_of_lt hφ_le_φ1 hφ1_lt
        have hsq : φγ ^ 2 < (kr - 4 / 9) ^ 2 := by nlinarith only [hφ_nn, hφ_lt]
        have h1 : (920 / 1053 : ℝ) * kr ≤ kr ^ 2 - (kr - 4 / 9) ^ 2 := by nlinarith only [hkr13]
        linarith only [hsq, h1]
      -- 3. Tail bound using `renewalE_bound_from_two`
      set Mstar : ℝ := 1 + Real.sqrt ((kr - 2 * c * Real.sqrt kr) / 2)
      have hMstar_ge2 : 2 ≤ Mstar := by
        have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
        have harg : (1 : ℝ) ≤ (kr - 2 * c * Real.sqrt kr) / 2 := by
          nlinarith only [hkr13, hsqrt_k_gt, hc_lt, hksq]
        have : (1 : ℝ) ≤ Real.sqrt ((kr - 2 * c * Real.sqrt kr) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith only [harg])]; linarith only [harg]
        dsimp only [Mstar]; linarith only [this]
      have hM_ge_Mstar : Mstar ≤ 1 + N₀ / H := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hN0H : N₀ / H = Real.sqrt (X / (2 * (kr - (γ : ℝ)))) := by
          simp only [N₀, H]
          rw [div_div_div_cancel_right₀ hγne, Real.sqrt_div hX_pos.le,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (kr - (γ : ℝ)))]
          have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
          have hneX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
          have hneD : Real.sqrt (2 * (kr - (γ : ℝ))) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp [hneX, hneD]
          linarith only [hsqX]
        rw [hN0H]
        dsimp only [Mstar]
        have hquot : (kr - 2 * c * Real.sqrt kr) / 2 ≤ X / (2 * (kr - (γ : ℝ))) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          dsimp only [X]
          have hγ1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
          have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
          have hpos_f : 0 ≤ kr - 2 * c * Real.sqrt kr := by
            nlinarith only [hkr13, hsqrt_k_gt, hc_lt, hksq]
          nlinarith only [hpos_f, hγ1]
        linarith only [Real.sqrt_le_sqrt hquot]
      set n : ℕ := Nat.floor (Mstar - 2)
      have hn_le : (n : ℝ) ≤ Mstar - 2 := Nat.floor_le (by linarith only [hMstar_ge2])
      have hMstar_lt : Mstar < (n : ℝ) + 3 := by
        have := Nat.lt_floor_add_one (Mstar - 2)
        linarith only [this]
      have hE_bound : Erdos30.renewalE (1 + N₀ / H) ≤
          ((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ n := by
        have h1 := Erdos30.renewalE_bound_from_two (M := 1 + N₀ / H)
          (by linarith only [hMstar_ge2, hM_ge_Mstar])
        have hfl_le : n ≤ Nat.floor (1 + N₀ / H - 2) :=
          Nat.floor_mono (by linarith only [hM_ge_Mstar])
        have hpow_le : (1 / 2 : ℝ) ^ (Nat.floor (1 + N₀ / H - 2)) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl_le
        have he_nn : 0 ≤ (3 - Real.exp 1) / 3 := by linarith only [Erdos30.exp_one_lt]
        exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_le he_nn)
      -- Bound `√k < √2 * (n + 2) + 2`
      have hsqrtk_lt : Real.sqrt kr < Real.sqrt 2 * ((n : ℝ) + 2) + 2 := by
        have h1 : Real.sqrt ((kr - 2 * c * Real.sqrt kr) / 2) < (n : ℝ) + 2 := by
          dsimp only [Mstar] at hMstar_lt; linarith only [hMstar_lt]
        have hksq : Real.sqrt kr ^ 2 = kr := Real.sq_sqrt hkr_pos.le
        have hsq1 : (kr - 2 * c * Real.sqrt kr) / 2 < ((n : ℝ) + 2) ^ 2 :=
          (Real.sqrt_lt' (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mp h1
        have hsq2 : (Real.sqrt kr - c) ^ 2 < (Real.sqrt 2 * ((n : ℝ) + 2) + 1) ^ 2 := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          nlinarith only [hsq1, hc2, hksq, hsqrt2_sq, hn0, hs2p]
        have hlin : Real.sqrt kr - c < Real.sqrt 2 * ((n : ℝ) + 2) + 1 := by
          have hrhs_pos : 0 < Real.sqrt 2 * ((n : ℝ) + 2) + 1 := by positivity
          nlinarith only [hsq2, hrhs_pos]
        linarith only [hlin, hc_lt]
      -- Bound prefactor `γ * H + (4/3) * (k - γ) ≤ k * (√2 * √k + 4/3)`
      have hpref_le : (γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ)) ≤
          kr * (Real.sqrt 2 * Real.sqrt kr + 4 / 3) := by
        have hγne : (γ : ℝ) ≠ 0 := ne_of_gt hγpos
        have hγH : (γ : ℝ) * H = Real.sqrt (2 * (kr - (γ : ℝ)) * X) := by
          simp only [H]; field_simp [hγne]
        have hprod_le : 2 * (kr - (γ : ℝ)) * X ≤ 2 * kr ^ 3 := by
          dsimp only [X]
          have hγ1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
          have hnn1 : 0 ≤ 2 * c * (kr - (γ : ℝ)) * kr * Real.sqrt kr := by positivity
          have h1 : (kr - (γ : ℝ)) * (kr ^ 2 - 2 * c * kr * Real.sqrt kr + (γ : ℝ)) ≤ kr ^ 3 := by
            nlinarith only [hnn1, hγ1, hkr13, hkmγ_pos]
          linarith only [h1]
        have hsq_le : (γ : ℝ) * H ≤ Real.sqrt 2 * kr * Real.sqrt kr := by
          rw [hγH]
          have h2k3 : Real.sqrt (2 * kr ^ 3) = Real.sqrt 2 * kr * Real.sqrt kr := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              show kr ^ 3 = kr ^ 2 * kr by ring,
              Real.sqrt_mul (sq_nonneg kr), Real.sqrt_sq hkr_pos.le]
            ring
          rw [← h2k3]
          exact Real.sqrt_le_sqrt hprod_le
        linarith
      -- Show `(1/2)^n * (2n + 16/3 + 2√2) ≤ 16/3 + 2√2` by induction on `n`
      have hind_T : ∀ m : ℕ, (1 / 2 : ℝ) ^ m * (2 * (m : ℝ) + 16 / 3 + 2 * Real.sqrt 2) ≤
          16 / 3 + 2 * Real.sqrt 2 := by
        intro m
        induction m with
        | zero => simp
        | succ j ih =>
          have hstep : 2 * ((j + 1 : ℕ) : ℝ) + 16 / 3 + 2 * Real.sqrt 2 ≤
              2 * (2 * (j : ℝ) + 16 / 3 + 2 * Real.sqrt 2) := by
            push_cast
            have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
            linarith
          calc (1 / 2 : ℝ) ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) + 16 / 3 + 2 * Real.sqrt 2)
              = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (2 * ((j + 1 : ℕ) : ℝ) + 16 / 3 + 2 * Real.sqrt 2)) := by
                rw [pow_succ']; ring
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (2 * (2 * (j : ℝ) + 16 / 3 + 2 * Real.sqrt 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) (by norm_num)
            _ = (1 / 2 : ℝ) ^ j * (2 * (j : ℝ) + 16 / 3 + 2 * Real.sqrt 2) := by ring
            _ ≤ 16 / 3 + 2 * Real.sqrt 2 := ih
      have hpref_bd : (γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ)) ≤
          kr * (2 * (n : ℝ) + 16 / 3 + 2 * Real.sqrt 2) := by
        have h1 : Real.sqrt 2 * Real.sqrt kr + 4 / 3 ≤
            2 * (n : ℝ) + 16 / 3 + 2 * Real.sqrt 2 := by
          have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have h2 : Real.sqrt 2 * Real.sqrt kr < Real.sqrt 2 * (Real.sqrt 2 * ((n : ℝ) + 2) + 2) :=
            mul_lt_mul_of_pos_left hsqrtk_lt hs2p
          have h3 : Real.sqrt 2 * (Real.sqrt 2 * ((n : ℝ) + 2) + 2) =
              2 * (n : ℝ) + 4 + 2 * Real.sqrt 2 := by nlinarith [hsqrt2_sq]
          linarith
        exact le_trans hpref_le (mul_le_mul_of_nonneg_left h1 hkr_pos.le)
      have hTail_le : ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) *
          Erdos30.renewalE (1 + N₀ / H) ≤
          kr * (((3 - Real.exp 1) / 3) * (16 / 3 + 2 * Real.sqrt 2)) := by
        have hpref_nn : 0 ≤ (γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ)) := by positivity
        have hE_nn : 0 ≤ ((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ n := by
          have : 0 ≤ 3 - Real.exp 1 := by linarith [Erdos30.exp_one_lt]
          positivity
        calc ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) * Erdos30.renewalE (1 + N₀ / H)
            ≤ ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) * (((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hE_bound hpref_nn
          _ ≤ (kr * (2 * (n : ℝ) + 16 / 3 + 2 * Real.sqrt 2)) * (((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right hpref_bd hE_nn
          _ = kr * (((3 - Real.exp 1) / 3) * ((1 / 2 : ℝ) ^ n * (2 * (n : ℝ) + 16 / 3 + 2 * Real.sqrt 2))) := by ring
          _ ≤ kr * (((3 - Real.exp 1) / 3) * (16 / 3 + 2 * Real.sqrt 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hind_T n) (by linarith [Erdos30.exp_one_lt]))
                hkr_pos.le
      have hT0_lt : ((3 - Real.exp 1) / 3) * (16 / 3 + 2 * Real.sqrt 2) < 920 / 1053 := by
        have he := Erdos30.exp_one_gt
        have hs2 := Erdos30.sqrt_two_lt
        nlinarith
      have hTail_lt : ((γ : ℝ) * H + (4 / 3 : ℝ) * (kr - (γ : ℝ))) *
          Erdos30.renewalE (1 + N₀ / H) < (920 / 1053 : ℝ) * kr := by
        have hlt := mul_lt_mul_of_pos_left hT0_lt hkr_pos
        linarith only [hTail_le, hlt]
      rw [hMain_eq] at hsplit
      linarith

/-- **Paper 78 Theorem A (Sidon Set Diameter Bound, Erdos #30)**:
    For every nonempty Sidon set `A : Finset ℕ`:
    `diam(A) > |A|^2 - (4√2 / 3) |A|^(3/2)`. -/
theorem paper78_erdos30_sidon_diameter_end_to_end_proof
    {A : Finset ℕ} (hne : A.Nonempty) (hS : IsSidonSet A) :
    ((A.max' hne - A.min' hne : ℕ) : ℝ) >
      (A.card : ℝ) ^ 2 - (4 * Real.sqrt 2 / 3) * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  have h := paper78_gamma_golomb_diameter_end_to_end_proof (γ := 1) le_rfl hne
    (isGammaGolomb_one_of_isSidonSet hS)
  simpa using h



end Erdos30
