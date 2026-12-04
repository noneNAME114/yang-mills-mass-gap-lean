import Gap.Bridge

/-! # Brick 3 — counterexample layer: Propositions 10.5 and 10.7

Zeng's boundary results: the registered input package does **not**
imply a mass gap. Proposition 10.5 exhibits a generalized free field
whose Källén–Lehmann measure is `ρ = δ₀ + ∑_{k≥1} 2^{-k} δ_{2^{-k}}`:
it satisfies every clause of (AN1) and (PH1)–(PH3), has vacuum
uniqueness and rateless E4 clustering, yet its reconstructed
Hamiltonian has spectrum `{0} ∪ {2^{-k} : k ≥ 1}` accumulating at `0`
— no mass gap, and by Lemma 10.1 / Proposition 10.19 no exponential
clustering rate either (the rate is exactly power law, `G̃(τ) ≍ τ⁻¹`).
Proposition 10.7 adds that adjoining *arbitrary* ultraviolet data
(the `ρUV` tail fixing the short-distance constant `AG`, the OPE
coefficients, etc.) cannot repair this: ultraviolet data do not
constrain the infrared spectrum.

**Level of this kernelization (read before citing).** The
counterexample is built at the level of the registered spectral
input package: the `LimitSpectralData` interface of brick 1, whose
fields are exactly the properties of vacuum-subtracted spectral
measures that the registered inputs deliver (finite positive
measures on `[0, ∞)`, no atom at `0`) and that every bridge result
of bricks 1–2 consumes. A model of that interface with no gap is a
kernel certificate that *no argument using only those inputs* can
derive a gap — Zeng's Proposition 10.5(d) transported into this
framework. Two things are deliberately **not** claimed here, and are
registered in `PROGRESS.md`:

* the Gaussian/Wick realization of the hierarchy as a
  `WightmanTheory` instance on the public layer (the (AN1)/(PH)
  clauses in their literal OS form) is not constructed (gap G-11);
* Proposition 10.7's literal short-distance asymptotics (the
  constant `AG` of Theorem 9.9, the OPE coefficients of
  Theorem 9.20) are not kernelized; 10.7 enters in its infrared
  content — universal quantification over all ultraviolet
  completions `ν` (gap G-10). -/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set ENNReal Filter
open Classical
open scoped Topology InnerProductSpace

/-! ## §1 — The Källén–Lehmann atom measure of Proposition 10.5 -/

/-- Atom location at index `k`: `2^{-(k+1)}`. Zeng's (10.1) sums over
`k ≥ 1` with atoms at `2^{-k}` of weight `2^{-k}`; indexing from
`k = 0` with `2^{-(k+1)}` is the same family. -/
def gffAtom (k : ℕ) : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹

/-- Atom weight at index `k`: `2^{-(k+1)}` as an extended
nonnegative real. -/
def gffWeight (k : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (k + 1))⁻¹

/-- The vacuum-subtracted Källén–Lehmann measure of Zeng's
Proposition 10.5 model, `ρ̃ = ∑_{k≥1} 2^{-k} δ_{2^{-k}}`: a finite
positive measure on `[0, ∞)` of total mass `1` whose support
`{2^{-k} : k ≥ 1}` accumulates at `0`. (The full measure of (10.1)
is `ρ = δ₀ + ρ̃`; the `δ₀` summand is the vacuum atom, removed by
the vacuum subtraction built into `LimitSpectralData`.) -/
def gffMeasure : Measure ℝ :=
  Measure.sum fun k => gffWeight k • Measure.dirac (gffAtom k)

theorem gffAtom_pos (k : ℕ) : 0 < gffAtom k := by
  unfold gffAtom
  positivity

theorem gffAtom_eq (k : ℕ) : gffAtom k = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [gffAtom, one_div, ← inv_pow]

theorem gffWeight_eq (k : ℕ) :
    gffWeight k = ENNReal.ofReal (gffAtom k) := by
  rw [gffWeight, gffAtom, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem gffWeight_pos (k : ℕ) : 0 < gffWeight k := by
  rw [gffWeight_eq]
  exact ENNReal.ofReal_pos.mpr (gffAtom_pos k)

theorem gffMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gffMeasure s
      = ∑' k, gffWeight k * s.indicator 1 (gffAtom k) := by
  rw [gffMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

theorem gffMeasure_univ : gffMeasure Set.univ = 1 := by
  have h : ∀ k : ℕ, gffWeight k * Set.univ.indicator 1 (gffAtom k)
      = gffWeight k := by
    intro k
    rw [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  rw [gffMeasure_apply MeasurableSet.univ, tsum_congr h]
  unfold gffWeight
  simp_rw [ENNReal.inv_pow]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2))
    (Ne.symm top_ne_ofNat)

instance : IsFiniteMeasure gffMeasure :=
  ⟨by rw [gffMeasure_univ]; exact ENNReal.one_lt_top⟩

theorem gffMeasure_Iio_zero : gffMeasure (Set.Iio 0) = 0 := by
  rw [gffMeasure_apply measurableSet_Iio]
  have h : ∀ k : ℕ,
      gffWeight k * (Set.Iio 0).indicator 1 (gffAtom k) = 0 := by
    intro k
    have hnot : gffAtom k ∉ Set.Iio 0 := by
      simp only [Set.mem_Iio, not_lt]
      exact (gffAtom_pos k).le
    rw [Set.indicator_of_notMem hnot, mul_zero]
  exact (tsum_congr h).trans tsum_zero

theorem gffMeasure_singleton_zero : gffMeasure {0} = 0 := by
  rw [gffMeasure_apply (MeasurableSet.singleton (0 : ℝ))]
  have h : ∀ k : ℕ,
      gffWeight k * ({0} : Set ℝ).indicator 1 (gffAtom k) = 0 := by
    intro k
    have hnot : gffAtom k ∉ ({0} : Set ℝ) := by
      simp only [Set.mem_singleton_iff]
      exact (gffAtom_pos k).ne'
    rw [Set.indicator_of_notMem hnot, mul_zero]
  exact (tsum_congr h).trans tsum_zero

theorem gffMeasure_Ioo_pos {ε : ℝ} (hε : 0 < ε) :
    0 < gffMeasure (Set.Ioo 0 ε) := by
  have htend : Tendsto (fun k : ℕ => gffAtom k) atTop (𝓝 0) := by
    simp only [gffAtom_eq]
    exact (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, gffAtom k < ε := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, ?_⟩
    have h2 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (gffAtom_pos N)] at h2
  rw [gffMeasure_apply measurableSet_Ioo]
  have hle : gffWeight k * (Set.Ioo 0 ε).indicator 1 (gffAtom k)
      ≤ ∑' j, gffWeight j * (Set.Ioo 0 ε).indicator 1 (gffAtom j) :=
    ENNReal.le_tsum k
  rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨gffAtom_pos k, hk⟩), Pi.one_apply, mul_one]
    at hle
  exact (gffWeight_pos k).trans_le hle

/-! ## §2 — The model as limit spectral data -/

/-- The test space of the model: constant functions on the spectrum,
i.e. `ℂ` with its standard Hilbert-space structure. For a constant
test vector `ψ`, the vacuum-subtracted spectral measure of Zeng's
generalized free field is `‖ψ‖² • ρ̃` — the diagonal spectral
measure `|f|² dρ̃` of the constant function `f = ψ` in `L²(ρ̃)`
(note `ρ̃` has total mass `1`, so the two norms agree). -/
def gffSpace : HilbertSpace where
  carrier := ℂ

/-- **Zeng's Proposition 10.5 model as limit spectral data**: the
vacuum-subtracted spectral measures are `‖ψ‖² • ρ̃` with `ρ̃` the
Källén–Lehmann atom measure of §1. Every field of
`LimitSpectralData` — finiteness, support in `[0, ∞)`, no atom at
`0` — is verified below; these fields are exactly the spectral
shadow of the registered inputs ((AN1), (PH1)–(PH3)) that the
bridge layer of bricks 1–2 consumes. -/
def gffData : LimitSpectralData gffSpace where
  vacuum := (1 : ℂ)
  vacuumNorm := by
    show ‖(1 : ℂ)‖ = 1
    exact norm_one
  specMeasure := fun ψ => ENNReal.ofReal (‖ψ‖ ^ 2) • gffMeasure
  specFinite := fun ψ => Measure.smul_finite _ ENNReal.ofReal_ne_top
  specSupport := fun ψ => by
    rw [Measure.smul_apply, gffMeasure_Iio_zero, smul_eq_mul, mul_zero]
  specAtom := fun ψ => by
    rw [Measure.smul_apply, gffMeasure_singleton_zero, smul_eq_mul,
      mul_zero]

/-! ## §3 — No gap, no uniform rate: Propositions 10.5(c) and 10.5(d) -/

/-- The spectral measure of the vacuum itself is `ρ̃`: the vacuum
has norm `1`, so its scalar factor in `gffData.specMeasure` is `1`. -/
theorem gffData_specMeasure_vacuum :
    gffData.specMeasure (1 : ℂ) = gffMeasure := by
  show ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2) • gffMeasure = gffMeasure
  rw [norm_one, one_pow, ENNReal.ofReal_one, one_smul]

/-- **Proposition 10.5(c)**: the model has no spectral support gap
at any width — the atoms `2^{-(k+1)}` accumulate at `0`, so every
slab `(0, ε₀)` carries positive mass. -/
theorem not_spectralSupportGap_gffData {ε₀ : ℝ} (hε : 0 < ε₀) :
    ¬ SpectralSupportGap gffData ε₀ := by
  intro h
  have h1 := h (1 : ℂ)
  rw [gffData_specMeasure_vacuum] at h1
  exact (gffMeasure_Ioo_pos hε).ne' h1

/-- **Proposition 10.5(d), interface form**: the registered
spectral input package does not imply a mass gap. There exists
limit spectral data satisfying every clause of the package (it is
a `LimitSpectralData`, i.e. all package fields hold by
construction) whose spectral measures vanish on no slab
`(0, ε₀)`. Hence no argument from those inputs alone can derive a
gap for any theory — in particular not for the OpenAI
construction. -/
theorem exists_limitSpectralData_no_gap :
    ∃ D : LimitSpectralData gffSpace,
      ¬ ∃ ε₀ : ℝ, 0 < ε₀ ∧ SpectralSupportGap D ε₀ :=
  ⟨gffData, fun ⟨ε₀, hε, h⟩ => not_spectralSupportGap_gffData hε h⟩

/-- By brick 1 (Proposition 10.19, diagonal form), the model also
admits **no uniform exponential clustering rate** at any
`ε₀ > 0`: within the registered inputs, not only is the gap
underivable, so is every uniform rate. (Rateless clustering does
hold — §4.) -/
theorem not_uniformRateClustering_gffData {ε₀ : ℝ} (hε : 0 < ε₀) :
    ¬ UniformRateClustering gffData ε₀ :=
  fun h => not_spectralSupportGap_gffData hε
    ((spectralSupportGap_iff_uniformRateClustering gffData hε).mpr h)

/-! ## §4 — Rateless E4 clustering: Proposition 10.5(a), (b) -/

/-- The reduced two-point function of the model (Zeng's (10.2)):
`G̃(t) = ∑_k 2^{-(k+1)} e^{-t 2^{-(k+1)}}`. -/
def gffCorr (t : ℝ) : ℝ :=
  ∑' k, gffAtom k * Real.exp (-t * gffAtom k)

theorem gffAtom_summable : Summable gffAtom := by
  have h : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr h
  exact h2.congr fun k => (gffAtom_eq k).symm

theorem gffAtom_le_half (k : ℕ) : gffAtom k ≤ 1 / 2 := by
  rw [gffAtom_eq]
  calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _

theorem gffCorr_summable (t : ℝ) :
    Summable fun k => gffAtom k * Real.exp (-t * gffAtom k) := by
  have hC : ∀ k : ℕ, gffAtom k * Real.exp (-t * gffAtom k)
      ≤ Real.exp |t| * gffAtom k := by
    intro k
    have hexp : Real.exp (-t * gffAtom k) ≤ Real.exp |t| := by
      apply Real.exp_le_exp.mpr
      calc -t * gffAtom k ≤ |t| * gffAtom k :=
            mul_le_mul_of_nonneg_right (neg_le_abs t) (gffAtom_pos k).le
        _ ≤ |t| * (1 / 2) :=
            mul_le_mul_of_nonneg_left (gffAtom_le_half k) (abs_nonneg t)
        _ ≤ |t| := by
            have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 by
              norm_num) (abs_nonneg t)
            simpa using h
    calc gffAtom k * Real.exp (-t * gffAtom k)
        ≤ gffAtom k * Real.exp |t| :=
          mul_le_mul_of_nonneg_left hexp (gffAtom_pos k).le
      _ = Real.exp |t| * gffAtom k := mul_comm _ _
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (gffAtom_pos k).le (Real.exp_nonneg _)) hC
    (gffAtom_summable.mul_left _)

theorem laplaceTail_smul (c : ℝ≥0∞) (μ : Measure ℝ) (t : ℝ) :
    laplaceTail (c • μ) t = c * laplaceTail μ t := by
  unfold laplaceTail
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

theorem laplaceTail_gffMeasure (t : ℝ) :
    laplaceTail gffMeasure t = ENNReal.ofReal (gffCorr t) := by
  have hf : Measurable fun x : ℝ =>
      ENNReal.ofReal (Real.exp (-t * x)) := by
    fun_prop
  have hterm : ∀ k : ℕ,
      (∫⁻ x, (Set.Ioi 0).indicator
          (fun x => ENNReal.ofReal (Real.exp (-t * x))) x
        ∂(gffWeight k • Measure.dirac (gffAtom k)))
        = ENNReal.ofReal (gffAtom k * Real.exp (-t * gffAtom k)) := by
    intro k
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ (hf.indicator measurableSet_Ioi),
      Set.indicator_of_mem (Set.mem_Ioi.mpr (gffAtom_pos k)),
      gffWeight_eq, ← ENNReal.ofReal_mul (gffAtom_pos k).le]
  unfold laplaceTail gffCorr
  rw [← lintegral_indicator measurableSet_Ioi, gffMeasure,
    lintegral_sum_measure,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (gffAtom_pos k).le (Real.exp_nonneg _))
      (gffCorr_summable t)]
  exact tsum_congr hterm

/-- The model's diagonal correlators are `‖ψ‖²` times the reduced
two-point function: `G̃_ψ(t) = ‖ψ‖² G̃(t)`. -/
theorem gffData_corr (ψ : gffSpace.carrier) (t : ℝ) :
    gffData.corr ψ t = ‖ψ‖ ^ 2 * gffCorr t := by
  have hg : 0 ≤ gffCorr t :=
    tsum_nonneg fun k => mul_nonneg (gffAtom_pos k).le
      (Real.exp_nonneg _)
  show (laplaceTail (ENNReal.ofReal (‖ψ‖ ^ 2) • gffMeasure) t).toReal
    = ‖ψ‖ ^ 2 * gffCorr t
  rw [laplaceTail_smul, laplaceTail_gffMeasure, ← ENNReal.ofReal_mul
    (by positivity : (0 : ℝ) ≤ ‖ψ‖ ^ 2),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hg)]

/-- **Proposition 10.5(a)**: E4 clustering holds for the model —
the reduced correlator tends to `0` at large time separation.
There is no rate: §3 shows no exponential rate exists, and
`gffCorr_lower_bound` below shows the decay is exactly power
law. -/
theorem gffCorr_tendsto_zero : Tendsto gffCorr atTop (𝓝 0) := by
  have hlim : ∀ k : ℕ, Tendsto (fun t : ℝ => gffAtom k
      * Real.exp (-t * gffAtom k)) atTop (𝓝 0) := by
    intro k
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t * gffAtom k))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => t * gffAtom k) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (gffAtom_pos k) tendsto_id
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
      simpa only [Function.comp_def, neg_mul] using h3
    simpa using tendsto_const_nhds.mul h1
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ k : ℕ,
      ‖gffAtom k * Real.exp (-t * gffAtom k)‖ ≤ gffAtom k := by
    rw [Filter.eventually_atTop]
    refine ⟨0, fun t ht k => ?_⟩
    have hexp : Real.exp (-t * gffAtom k) ≤ 1 := by
      have hnonpos : -t * gffAtom k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
          (gffAtom_pos k).le
      calc Real.exp (-t * gffAtom k) ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr hnonpos
        _ = 1 := Real.exp_zero
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (gffAtom_pos k).le (Real.exp_nonneg _))]
    calc gffAtom k * Real.exp (-t * gffAtom k)
        ≤ gffAtom k * 1 :=
          mul_le_mul_of_nonneg_left hexp (gffAtom_pos k).le
      _ = gffAtom k := mul_one _
  have h := tendsto_tsum_of_dominated_convergence gffAtom_summable
    hlim hbound
  unfold gffCorr
  simpa using h

/-- E4 clustering for every diagonal correlator of the model. -/
theorem gffData_corr_tendsto_zero (ψ : gffSpace.carrier) :
    Tendsto (fun t => gffData.corr ψ t) atTop (𝓝 0) := by
  simp only [gffData_corr]
  simpa using tendsto_const_nhds.mul gffCorr_tendsto_zero

/-! ## §4 (continued) — the power-law lower bound: Proposition
10.5(b) -/

/-- The sandwich atom: for every `t ≥ 2` some atom `2^{-(k+1)}`
lies in `(1 / (2t), 1 / t]`. (Take `2^{-n₀}` with `n₀` least such
that `2^{-n₀} ≤ 1 / t`; minimality gives the lower bound.) -/
theorem exists_atom_sandwich {t : ℝ} (ht : 2 ≤ t) :
    ∃ k : ℕ, t * gffAtom k ≤ 1 ∧ 1 / (2 * t) < gffAtom k := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h1t : (0 : ℝ) < 1 / t := one_div_pos.mpr htpos
  have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds h1t)).exists
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 / t :=
    ⟨n, (Set.mem_Iio.mp hn).le⟩
  obtain ⟨n₀, hspec, hmin⟩ : ∃ n₀ : ℕ, (1 / 2 : ℝ) ^ n₀ ≤ 1 / t
      ∧ ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ 1 / t → n₀ ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex,
      fun m hm => Nat.find_min' hex hm⟩
  have hn0 : n₀ ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hspec
    have hle : (1 : ℝ) / t ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) ht
    linarith
  have hprev : (1 : ℝ) / t < (1 / 2) ^ (n₀ - 1) := by
    by_contra hcon
    push_neg at hcon
    have hle := hmin (n₀ - 1) hcon
    omega
  have h12 : (1 : ℝ) / (2 * t) = (1 / t) * (1 / 2) := by
    rw [div_mul_div_comm, mul_one, mul_comm t 2]
  refine ⟨n₀ - 1, ?_, ?_⟩
  · have hkk : gffAtom (n₀ - 1) = (1 / 2 : ℝ) ^ n₀ := by
      rw [gffAtom_eq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    rw [hkk]
    calc t * (1 / 2 : ℝ) ^ n₀ ≤ t * (1 / t) :=
          mul_le_mul_of_nonneg_left hspec htpos.le
      _ = 1 := mul_one_div_cancel htpos.ne'
  · have hkk : gffAtom (n₀ - 1)
        = (1 / 2 : ℝ) ^ (n₀ - 1) * (1 / 2) := by
      rw [gffAtom_eq, pow_succ]
    rw [hkk, h12]
    exact mul_lt_mul_of_pos_right hprev (by norm_num)

/-- **Proposition 10.5(b), lower half**: the reduced correlator
decays no faster than a constant multiple of `1 / t`:
`e⁻¹ / (2t) ≤ G̃(t)` for `t ≥ 2`. Together with §3 this says the
model's clustering is rateless in the strongest quantitative
sense available at this level: no exponential rate (§3), and not
even a power better than `t⁻¹` (here). Zeng's matching upper bound
`G̃(t) ≤ C / t` (his (10.4), with `C = 2 / log 2`) is *not*
kernelized: it needs a dyadic-block decomposition of the whole
tail, and the no-gap certificate does not depend on it. -/
theorem gffCorr_lower_bound {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (-1) / (2 * t) ≤ gffCorr t := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨k, hup, hlo⟩ := exists_atom_sandwich ht
  have hexp : Real.exp (-1) ≤ Real.exp (-t * gffAtom k) := by
    apply Real.exp_le_exp.mpr
    have h2 : -t * gffAtom k = -(t * gffAtom k) :=
      neg_mul t (gffAtom k)
    rw [h2]
    linarith
  have h12 : (1 : ℝ) / (2 * t) = (1 / t) * (1 / 2) := by
    rw [div_mul_div_comm, mul_one, mul_comm t 2]
  have hfactor : (1 / t) * (1 / 2) ≤ gffAtom k := by
    rw [← h12]
    exact hlo.le
  unfold gffCorr
  calc Real.exp (-1) / (2 * t)
      = Real.exp (-1) * ((1 / t) * (1 / 2)) := by
        rw [div_eq_mul_one_div, h12]
    _ ≤ Real.exp (-t * gffAtom k) * gffAtom k :=
        mul_le_mul hexp hfactor (by positivity)
          (Real.exp_pos _).le
    _ = gffAtom k * Real.exp (-t * gffAtom k) := mul_comm _ _
    _ ≤ ∑' k, gffAtom k * Real.exp (-t * gffAtom k) := by
        have h := (gffCorr_summable t).sum_le_tsum {k}
          (fun j _ => mul_nonneg (gffAtom_pos j).le
            (Real.exp_nonneg _))
        rwa [Finset.sum_singleton] at h

/-! ## §5 — Ultraviolet completions cannot repair the gap: Proposition 10.7 -/

/-- The Proposition 10.5 model with an arbitrary ultraviolet
completion adjoined: the spectral measures are
`‖ψ‖² • (ρ̃ + ν)`, where `ν` is *any* finite positive measure with
no mass below `0` and no atom at `0`. Zeng's Proposition 10.7 tail
`ρUV (dE) = c E⁵ log⁻²(E + e) 1_{E≥1} dE` is of this form (it is
supported in `[1, ∞)`; see
`gffDataUV_hypotheses_of_support`), but the counterexample below
needs nothing about `ν` beyond the two displayed hypotheses: the
infrared atom family alone already destroys the gap, whatever the
ultraviolet data are. -/
def gffDataUV (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hνsupp : ν (Set.Iio 0) = 0) (hνatom : ν {0} = 0) :
    LimitSpectralData gffSpace where
  vacuum := (1 : ℂ)
  vacuumNorm := by
    show ‖(1 : ℂ)‖ = 1
    exact norm_one
  specMeasure := fun ψ => ENNReal.ofReal (‖ψ‖ ^ 2) • (gffMeasure + ν)
  specFinite := fun ψ => Measure.smul_finite _ ENNReal.ofReal_ne_top
  specSupport := fun ψ => by
    rw [Measure.smul_apply, Measure.add_apply, gffMeasure_Iio_zero,
      hνsupp, add_zero, smul_eq_mul, mul_zero]
  specAtom := fun ψ => by
    rw [Measure.smul_apply, Measure.add_apply,
      gffMeasure_singleton_zero, hνatom, add_zero, smul_eq_mul,
      mul_zero]

/-- Measures supported in `[1, ∞)` — Zeng's ultraviolet class —
satisfy the two hypotheses of `gffDataUV`. -/
theorem gffDataUV_hypotheses_of_support {ν : Measure ℝ}
    (hν : ν (Set.Iio 1) = 0) : ν (Set.Iio 0) = 0 ∧ ν {0} = 0 :=
  ⟨measure_mono_null (Set.Iio_subset_Iio (by norm_num)) hν,
    measure_mono_null (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Set.mem_Iio.mpr one_pos) hν⟩

/-- **Proposition 10.7, infrared content**: for *every*
ultraviolet completion `ν`, the completed model still has no
spectral support gap at any width. Ultraviolet data — the
short-distance constant `AG`, the OPE coefficients, the Ward
identities, all of which are functionals of the ultraviolet piece
alone in Zeng's analysis — do not constrain the infrared
spectrum. -/
theorem not_spectralSupportGap_gffDataUV (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hνsupp : ν (Set.Iio 0) = 0)
    (hνatom : ν {0} = 0) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ¬ SpectralSupportGap (gffDataUV ν hνsupp hνatom) ε₀ := by
  intro h
  have h1 := h (1 : ℂ)
  have h2 : (gffDataUV ν hνsupp hνatom).specMeasure (1 : ℂ)
      = gffMeasure + ν := by
    show ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2) • (gffMeasure + ν)
      = gffMeasure + ν
    rw [norm_one, one_pow, ENNReal.ofReal_one, one_smul]
  rw [h2, Measure.add_apply] at h1
  have hle : gffMeasure (Set.Ioo 0 ε₀) ≤ 0 := by
    calc gffMeasure (Set.Ioo 0 ε₀)
        ≤ gffMeasure (Set.Ioo 0 ε₀) + ν (Set.Ioo 0 ε₀) := le_self_add
      _ = 0 := h1
  have h3 : gffMeasure (Set.Ioo 0 ε₀) = 0 :=
    le_antisymm hle zero_le
  exact (gffMeasure_Ioo_pos hε).ne' h3

end YangMills

end
