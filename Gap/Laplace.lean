import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Spectral representation toolkit I: the Laplace support lemma

Brick 1 (bridge layer I), first component: the measure-theoretic core of
Zeng's Proposition 10.19, namely his Lemma 10.1 ("Exponential decay versus
spectral support"), proved in full against Mathlib measure theory.

For a finite positive measure `μ` on `ℝ` (the spectral measure of one
vector, living on `[0, ∞)`), Zeng's reduced Laplace transform is
`G̃(τ) = ∫_{(0,∞)} e^{-τx} dμ(x)`. Lemma 10.1 says that for `m > 0`,

`μ((0, m)) = 0  ↔  ∃ K < ∞, ∀ τ ≥ 0, G̃(τ) ≤ K e^{-mτ}`.

The forward bound and its `[0, ∞)` variant (needed for the transfer
operator's spectral form, brick 1's G-2 lift in `Gap/Bridge.lean`) are
proved as standalone lemmas; the reverse direction goes through the
per-`δ` statement and continuity of measure from below.

Paper prototype: Zeng, "Conditional mass gap for the OpenAI Yang–Mills
construction" (2026-11-17), Lemma 10.1 and §10.1 ("A spectral
representation toolkit"). -/

noncomputable section

namespace YangMills

open MeasureTheory Set ENNReal
open scoped Topology

/-- The reduced Laplace transform of a measure `μ` on `ℝ`:
`G̃(τ) = ∫_{(0,∞)} e^{-τx} dμ(x)`, as an `ℝ≥0∞`-valued Lebesgue
integral. Zeng, Lemma 10.1. -/
def laplaceTail (μ : Measure ℝ) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-τ * x)) ∂μ

/-! ## Forward bounds: spectral support implies Laplace decay -/

/-- Forward bound on `(0, ∞)` (Zeng, Lemma 10.1, (i)⇒(ii) with
`K = μ(univ)`): if `μ` has no mass in `(0, m)`, its reduced Laplace
transform decays like `e^{-mτ}`. -/
theorem laplaceTail_le_exp_mul {μ : Measure ℝ} (hμ : IsFiniteMeasure μ) {m : ℝ}
    (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) (h : μ (Set.Ioo 0 m) = 0) :
    laplaceTail μ τ ≤ μ Set.univ * ENNReal.ofReal (Real.exp (-m * τ)) := by
  unfold laplaceTail
  calc ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-τ * x)) ∂μ
      ≤ ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-m * τ)) ∂μ := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' measurableSet_Ioi, MeasureTheory.ae_iff]
        apply le_antisymm _ bot_le
        refine le_trans (measure_mono ?_) (le_of_eq h)
        intro x hx
        simp only [Set.mem_setOf_eq] at hx
        push_neg at hx
        obtain ⟨hx0, hx1⟩ := hx
        refine ⟨Set.mem_Ioi.mp hx0, ?_⟩
        have hlt : -m * τ < -τ * x := Real.exp_lt_exp.mp
          ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hx1)
        have h3 : τ * x < m * τ := by
          have e1 : -τ * x = -(τ * x) := neg_mul τ x
          have e2 : -m * τ = -(m * τ) := neg_mul m τ
          rw [e1, e2] at hlt; linarith
        rcases eq_or_lt_of_le hτ with hτ0 | hτpos
        · rw [← hτ0] at h3; simp at h3
        · have h4 : τ * x < τ * m := by rwa [mul_comm m τ] at h3
          exact lt_of_mul_lt_mul_left h4 hτ
    _ = ENNReal.ofReal (Real.exp (-m * τ)) * μ (Set.Ioi 0) :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp (-m * τ)) * μ Set.univ :=
        (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr
          (Real.exp_pos _)) ENNReal.ofReal_ne_top).mpr
          (measure_mono (Set.subset_univ _))
    _ = μ Set.univ * ENNReal.ofReal (Real.exp (-m * τ)) := mul_comm _ _

/-- Forward bound on `[0, ∞)`: same decay for the integral over
`[0, ∞)`, under the additional hypothesis that the atom at `0`
vanishes. This is the form consumed by the transfer operator's
spectral representation (the atom at `0` is the vacuum component,
which vanishes on `Ω^⊥`). -/
theorem lintegral_Ici_exp_le_exp_mul {μ : Measure ℝ} (hμ : IsFiniteMeasure μ)
    {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) (h : μ (Set.Ioo 0 m) = 0)
    (h0 : μ {0} = 0) :
    ∫⁻ x in Set.Ici 0, ENNReal.ofReal (Real.exp (-τ * x)) ∂μ
      ≤ μ Set.univ * ENNReal.ofReal (Real.exp (-m * τ)) := by
  calc ∫⁻ x in Set.Ici 0, ENNReal.ofReal (Real.exp (-τ * x)) ∂μ
      ≤ ∫⁻ x in Set.Ici 0, ENNReal.ofReal (Real.exp (-m * τ)) ∂μ := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' measurableSet_Ici, MeasureTheory.ae_iff]
        apply le_antisymm _ bot_le
        refine le_trans (measure_mono ?_) (le_of_eq (measure_union_null h h0))
        intro x hx
        simp only [Set.mem_setOf_eq] at hx
        push_neg at hx
        obtain ⟨hx0, hx1⟩ := hx
        have hx0' : 0 ≤ x := Set.mem_Ici.mp hx0
        rcases eq_or_lt_of_le hx0' with hxeq | hxpos
        · exact Or.inr (by rw [← hxeq]; exact Set.mem_singleton 0)
        · refine Or.inl ⟨hxpos, ?_⟩
          have hlt : -m * τ < -τ * x := Real.exp_lt_exp.mp
            ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hx1)
          have h3 : τ * x < m * τ := by
            have e1 : -τ * x = -(τ * x) := neg_mul τ x
            have e2 : -m * τ = -(m * τ) := neg_mul m τ
            rw [e1, e2] at hlt; linarith
          rcases eq_or_lt_of_le hτ with hτ0 | hτpos
          · rw [← hτ0] at h3; simp at h3
          · have h4 : τ * x < τ * m := by rwa [mul_comm m τ] at h3
            exact lt_of_mul_lt_mul_left h4 hτ
    _ = ENNReal.ofReal (Real.exp (-m * τ)) * μ (Set.Ici 0) :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp (-m * τ)) * μ Set.univ :=
        (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr
          (Real.exp_pos _)) ENNReal.ofReal_ne_top).mpr
          (measure_mono (Set.subset_univ _))
    _ = μ Set.univ * ENNReal.ofReal (Real.exp (-m * τ)) := mul_comm _ _

/-! ## Reverse direction: Laplace decay implies spectral support -/

/-- Per-`δ` reverse step: if the reduced Laplace transform of `μ`
decays at rate `m` (with finite constant `K`), then `μ` has no mass in
any strictly smaller interval `(0, δ)`, `δ < m`. The proof is Zeng's:
a mass `a > 0` on `(0, δ)` forces `a e^{δτ} ≤ K` for all `τ`, which is
impossible. -/
theorem eq_zero_of_laplaceTail_le_of_lt {μ : Measure ℝ} (hμ : IsFiniteMeasure μ)
    {m : ℝ} (hm : 0 < m) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ τ : ℝ, 0 ≤ τ → laplaceTail μ τ ≤ K * ENNReal.ofReal (Real.exp (-m * τ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδm : δ < m) :
    μ (Set.Ioo 0 δ) = 0 := by
  have key : ∀ τ : ℝ, 0 ≤ τ →
      μ (Set.Ioo 0 δ) * ENNReal.ofReal (Real.exp (-δ * τ))
        ≤ K * ENNReal.ofReal (Real.exp (-m * τ)) := by
    intro τ hτ
    calc μ (Set.Ioo 0 δ) * ENNReal.ofReal (Real.exp (-δ * τ))
        = ∫⁻ _ in Set.Ioo 0 δ, ENNReal.ofReal (Real.exp (-δ * τ)) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Set.Ioo 0 δ, ENNReal.ofReal (Real.exp (-τ * x)) ∂μ := by
          apply lintegral_mono_ae
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine MeasureTheory.ae_of_all μ (fun x hx => ?_)
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hxδ : x ≤ δ := le_of_lt (Set.mem_Ioo.mp hx).2
          have hmul : τ * x ≤ τ * δ := mul_le_mul_of_nonneg_left hxδ hτ
          have e1 : -τ * x = -(τ * x) := neg_mul τ x
          have e2 : -δ * τ = -(τ * δ) := by
            rw [neg_mul, mul_comm δ τ]
          rw [e1, e2]; linarith
      _ ≤ laplaceTail μ τ := lintegral_mono_set Set.Ioo_subset_Ioi_self
      _ ≤ K * ENNReal.ofReal (Real.exp (-m * τ)) := h τ hτ
  have key2 : ∀ τ : ℝ, 0 ≤ τ →
      μ (Set.Ioo 0 δ) ≤ K * ENNReal.ofReal (Real.exp (-(m - δ) * τ)) := by
    intro τ hτ
    have hc0 : ENNReal.ofReal (Real.exp (-δ * τ)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hcT : ENNReal.ofReal (Real.exp (-δ * τ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 := key τ hτ
    have hexp : ENNReal.ofReal (Real.exp (-m * τ))
        = ENNReal.ofReal (Real.exp (-(m - δ) * τ))
          * ENNReal.ofReal (Real.exp (-δ * τ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    rw [hexp, ← mul_assoc] at h1
    exact (ENNReal.mul_le_mul_iff_left hc0 hcT).mp h1
  by_contra ha
  have haT : μ (Set.Ioo 0 δ) ≠ ⊤ := measure_ne_top μ _
  have hapos : 0 < (μ (Set.Ioo 0 δ)).toReal := ENNReal.toReal_pos ha haT
  have ha0 : (μ (Set.Ioo 0 δ)).toReal ≠ 0 := ne_of_gt hapos
  have hmδ : (m - δ) ≠ 0 := ne_of_gt (sub_pos.mpr hδm)
  set τ₀ := (K.toReal + 1) / ((μ (Set.Ioo 0 δ)).toReal * (m - δ)) with hτ₀def
  have hτ₀ : 0 ≤ τ₀ :=
    div_nonneg (by linarith [(show (0:ℝ) ≤ K.toReal from ENNReal.toReal_nonneg)])
      (mul_nonneg hapos.le (sub_nonneg.mpr hδm.le))
  have hτ₀pos : 0 < τ₀ :=
    div_pos (by linarith [(show (0:ℝ) ≤ K.toReal from ENNReal.toReal_nonneg)])
      (mul_pos hapos (sub_pos.mpr hδm))
  have hleR : (μ (Set.Ioo 0 δ)).toReal
      ≤ K.toReal * Real.exp (-(m - δ) * τ₀) := by
    have hmono := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (key2 τ₀ hτ₀)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hmono
  have hprod : (m - δ) * τ₀ = (K.toReal + 1) / (μ (Set.Ioo 0 δ)).toReal := by
    rw [hτ₀def]; field_simp
  have hexpbound : Real.exp (-(m - δ) * τ₀)
      ≤ (μ (Set.Ioo 0 δ)).toReal / (K.toReal + 1) := by
    have hx : (0:ℝ) ≤ (m - δ) * τ₀ := mul_nonneg (sub_nonneg.mpr hδm.le) hτ₀
    calc Real.exp (-(m - δ) * τ₀) = 1 / Real.exp ((m - δ) * τ₀) := by
          rw [neg_mul, Real.exp_neg, one_div]
      _ ≤ 1 / (1 + (m - δ) * τ₀) :=
          one_div_le_one_div_of_le (by linarith)
            (by linarith [Real.add_one_le_exp ((m - δ) * τ₀)])
      _ ≤ 1 / ((m - δ) * τ₀) :=
          one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hδm) hτ₀pos) (by linarith)
      _ = (μ (Set.Ioo 0 δ)).toReal / (K.toReal + 1) := by
          rw [hprod, one_div_div]
  have hfin : K.toReal * Real.exp (-(m - δ) * τ₀) < (μ (Set.Ioo 0 δ)).toReal := by
    calc K.toReal * Real.exp (-(m - δ) * τ₀)
        ≤ K.toReal * ((μ (Set.Ioo 0 δ)).toReal / (K.toReal + 1)) :=
          mul_le_mul_of_nonneg_left hexpbound (show (0:ℝ) ≤ K.toReal from ENNReal.toReal_nonneg)
      _ = K.toReal * (μ (Set.Ioo 0 δ)).toReal / (K.toReal + 1) := by
          rw [mul_div_assoc']
      _ < (μ (Set.Ioo 0 δ)).toReal := by
          rw [div_lt_iff₀ (by linarith [(show (0:ℝ) ≤ K.toReal from ENNReal.toReal_nonneg)] : (0:ℝ) < K.toReal + 1)]
          nlinarith [hapos]
  exact lt_irrefl _ (hleR.trans_lt hfin)

/-- Reverse direction (Zeng, Lemma 10.1, (ii)⇒(i)): Laplace decay at
rate `m` with any finite constant forces `μ((0, m)) = 0`. Assembled
from the per-`δ` step by continuity of measure from below along
`δₙ = m - m/(n+1) ↑ m`. -/
theorem eq_zero_of_laplaceTail_le {μ : Measure ℝ} (hμ : IsFiniteMeasure μ)
    {m : ℝ} (hm : 0 < m) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ τ : ℝ, 0 ≤ τ → laplaceTail μ τ ≤ K * ENNReal.ofReal (Real.exp (-m * τ))) :
    μ (Set.Ioo 0 m) = 0 := by
  have hδ : ∀ n : ℕ, μ (Set.Ioo 0 (m - m / ((n : ℝ) + 1))) = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · apply eq_zero_of_laplaceTail_le_of_lt hμ hm hK h
      · have hn1 : (1:ℝ) < (n : ℝ) + 1 := by
          have h1n : (1:ℝ) ≤ (n : ℝ) :=
            Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
          linarith
        have hlt := div_lt_self hm hn1
        linarith
      · have hpos : (0:ℝ) < m / ((n : ℝ) + 1) :=
          div_pos hm (by positivity)
        linarith
  have hmono : Monotone (fun n : ℕ => Set.Ioo 0 (m - m / ((n : ℝ) + 1))) := by
    intro i j hij
    apply Set.Ioo_subset_Ioo_right
    have hcast : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    have hdiv : m / ((j : ℝ) + 1) ≤ m / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left hm.le (by positivity) hcast
    linarith
  have hunion : ⋃ n : ℕ, Set.Ioo 0 (m - m / ((n : ℝ) + 1)) = Set.Ioo 0 m := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h0, hlt⟩
      refine ⟨h0, hlt.trans_le ?_⟩
      have hnn : (0:ℝ) ≤ m / ((n : ℝ) + 1) := div_nonneg hm.le (by positivity)
      linarith
    · rintro ⟨h0, hlt⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (m / (m - x))
      refine ⟨n, h0, ?_⟩
      have hml : (0:ℝ) < m - x := sub_pos.mpr hlt
      have hn' : m < (n : ℝ) * (m - x) := by
        have hcast : m / (m - x) < (n : ℝ) := hn
        exact (div_lt_iff₀ hml).mp hcast
      have h2 : m / ((n : ℝ) + 1) < m - x := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
        have e : (m - x) * ((n : ℝ) + 1) = (n : ℝ) * (m - x) + (m - x) := by ring
        rw [e]
        linarith
      linarith
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at htend
  have hconst : Filter.Tendsto (μ ∘ fun n : ℕ => Set.Ioo 0 (m - m / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 0) := by
    have hfun : (μ ∘ fun n : ℕ => Set.Ioo 0 (m - m / ((n : ℝ) + 1)))
        = fun _ => (0 : ℝ≥0∞) := by
      funext n
      exact hδ n
    rw [hfun]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hconst

/-! ## Lemma 10.1 -/

/-- **Zeng's Lemma 10.1** (exponential decay versus spectral support):
for a finite positive measure `μ` on `ℝ` and `m > 0`,
`μ((0, m)) = 0` if and only if the reduced Laplace transform
`G̃(τ) = ∫_{(0,∞)} e^{-τx} dμ(x)` satisfies `G̃(τ) ≤ K e^{-mτ}` for
all `τ ≥ 0`, for some finite constant `K`. -/
theorem laplace_support_iff {μ : Measure ℝ} (hμ : IsFiniteMeasure μ) {m : ℝ}
    (hm : 0 < m) :
    μ (Set.Ioo 0 m) = 0 ↔
      ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ →
        laplaceTail μ τ ≤ K * ENNReal.ofReal (Real.exp (-m * τ)) := by
  constructor
  · intro hsupp
    exact ⟨μ Set.univ, measure_ne_top μ _,
      fun τ hτ => laplaceTail_le_exp_mul hμ hm hτ hsupp⟩
  · rintro ⟨K, hK, h⟩
    exact eq_zero_of_laplaceTail_le hμ hm hK h

end YangMills

end
