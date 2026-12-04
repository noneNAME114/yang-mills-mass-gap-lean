import Gap.Statement
import Gap.Laplace

/-! # Brick 1 — bridge layer I: spectral representation toolkit

Two pieces, per the stage-0 survey §7.2 (brick 1):

* **Part A** — Zeng's Proposition 10.19 on an abstract OS limit:
  for vacuum-subtracted spectral data on a Hilbert space, a spectral
  support gap at `ε₀` is equivalent to uniform-rate exponential
  clustering of the diagonal correlators. Zeng's proof routes both
  directions through his Lemma 10.1 (kernelized in `Gap.Laplace`)
  and the diagonal `χ = ψ`; the off-diagonal form needs complex
  spectral measures and a polarization/Cauchy–Schwarz step that
  Mathlib does not have (gap G-8 in `PROGRESS.md`). The identification
  of "support gap for all `ψ`" with a statement about `σ(H)` itself
  (Zeng's Proposition 10.3) additionally needs a Hamiltonian operator
  object, which the public layer does not export (gap G-7).

* **Part B** — the spectral-measure form of (MG2′′), registered as
  gap G-2 in brick 0: a `TransferSystem` enriched with per-volume
  spectral measures satisfying the spectral representation of the
  transfer operator. The spectral form implies the operator-norm
  form of brick 0, via the `Ici` form of Lemma 10.1
  (`lintegral_Ici_exp_le_exp_mul`). No instance of the enriched
  interface is constructed: the submission's actual transfer
  operators live in its internal OS files, which are not vendored
  (gap G-1), and turning the public layer's energy–momentum PVM into
  OS spectral measures would need Stone/SNAG machinery that Mathlib
  does not have (gap G-6). -/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped Topology InnerProductSpace

/-! ## Part A — limit spectral data and Proposition 10.19 -/

/-- Abstract spectral data of a reconstructed OS limit theory on the
public layer's Hilbert space `H`: a unit vacuum and, for each vector
`ψ`, the vacuum-subtracted spectral measure `μ_ψ` of the
reconstructed Hamiltonian — a finite positive measure on `[0, ∞)`
with no atom at `0`, whose Laplace transform is the
vacuum-subtracted Euclidean correlator `⟨ψ, e^{-tH} ψ⟩ - |⟨Ω, ψ⟩|²`.
Interface only: the measure is *not* constructed from
`WightmanTheory` here (gap G-6). Source: Zeng, §10 (spectral
representation preceding Lemmas 10.1–10.2). -/
structure LimitSpectralData (H : HilbertSpace) where
  /-- Distinguished vacuum `Ω` of the limit theory. -/
  vacuum : H.carrier
  /-- The vacuum is a unit vector. -/
  vacuumNorm : ‖vacuum‖ = 1
  /-- Vacuum-subtracted spectral measure `μ_ψ`. -/
  specMeasure : H.carrier → Measure ℝ
  /-- Each spectral measure is finite. -/
  specFinite : ∀ ψ, IsFiniteMeasure (specMeasure ψ)
  /-- Spectral support lies in `[0, ∞)`: no mass below `0`
  (the reconstructed Hamiltonian is positive). -/
  specSupport : ∀ ψ, (specMeasure ψ) (Set.Iio 0) = 0
  /-- Vacuum subtraction: no atom at `0` — the vacuum's own
  contribution `|⟨Ω, ψ⟩|² δ₀` is removed. -/
  specAtom : ∀ ψ, (specMeasure ψ) {0} = 0

/-- The vacuum-subtracted Euclidean correlator at time separation
`t`: `G̃_ψ(t) = ∫_{(0,∞)} e^{-tλ} dμ_ψ(λ)`, as a real number. -/
def LimitSpectralData.corr {H : HilbertSpace} (D : LimitSpectralData H)
    (ψ : H.carrier) (t : ℝ) : ℝ :=
  (laplaceTail (D.specMeasure ψ) t).toReal

/-- Spectral support gap at `ε₀` (diagonal form of Zeng's
Proposition 10.19(1)): every vacuum-subtracted spectral measure
vanishes on the open energy slab `(0, ε₀)`. -/
def SpectralSupportGap {H : HilbertSpace} (D : LimitSpectralData H)
    (ε₀ : ℝ) : Prop :=
  ∀ ψ : H.carrier, (D.specMeasure ψ) (Set.Ioo 0 ε₀) = 0

/-- Uniform-rate exponential clustering at rate `ε₀` (diagonal form
of Zeng's Proposition 10.19(2)): every diagonal correlator decays
like `C_ψ e^{-ε₀ t}`, with a constant that may depend on `ψ` but not
on `t`. -/
def UniformRateClustering {H : HilbertSpace} (D : LimitSpectralData H)
    (ε₀ : ℝ) : Prop :=
  ∀ ψ : H.carrier, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    D.corr ψ t ≤ C * Real.exp (-ε₀ * t)

/-- **Zeng's Proposition 10.19, diagonal form**: for vacuum-subtracted
spectral data, a spectral support gap at `ε₀ > 0` is equivalent to
uniform-rate exponential clustering of all diagonal correlators at
rate `ε₀`. Both directions are Lemma 10.1 (`laplace_support_iff`)
applied measure by measure: (1)⇒(2) is the content of Zeng's
Lemma 10.2 on the diagonal; (2)⇒(1) uses only the diagonal, exactly
as in Zeng's proof. The constant in (2) is `C_ψ = μ_ψ(ℝ)`. -/
theorem spectralSupportGap_iff_uniformRateClustering {H : HilbertSpace}
    (D : LimitSpectralData H) {ε₀ : ℝ} (hε : 0 < ε₀) :
    SpectralSupportGap D ε₀ ↔ UniformRateClustering D ε₀ := by
  constructor
  · intro h ψ
    haveI := D.specFinite ψ
    obtain ⟨K, hK, hb⟩ := (laplace_support_iff (D.specFinite ψ) hε).mp (h ψ)
    refine ⟨K.toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
    show (laplaceTail (D.specMeasure ψ) t).toReal
      ≤ K.toReal * Real.exp (-ε₀ * t)
    refine le_trans (ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (hb t ht)) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · intro h ψ
    obtain ⟨C, hC, hbound⟩ := h ψ
    haveI := D.specFinite ψ
    apply (laplace_support_iff (D.specFinite ψ) hε).mpr
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun t ht => ?_⟩
    have hle1 : laplaceTail (D.specMeasure ψ) t
        ≤ (D.specMeasure ψ) Set.univ := by
      have h1 : laplaceTail (D.specMeasure ψ) t
          ≤ (D.specMeasure ψ) (Set.Ioi 0) := by
        unfold laplaceTail
        refine le_trans (lintegral_mono_ae (μ :=
          (D.specMeasure ψ).restrict (Set.Ioi 0))
          (f := fun x => ENNReal.ofReal (Real.exp (-t * x)))
          (g := fun _ => (1 : ENNReal)) ?_) (le_of_eq ?_)
        · exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
            have hx0 : (0 : ℝ) ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
            have hxx : -t * x ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx0
            have hexp : Real.exp (-t * x) ≤ 1 := by
              have h2 := Real.exp_le_exp.mpr hxx
              rwa [Real.exp_zero] at h2
            exact (ENNReal.ofReal_le_ofReal hexp).trans_eq
              ENNReal.ofReal_one
        · rw [setLIntegral_const, one_mul]
      exact h1.trans (measure_mono (Set.subset_univ _))
    have hfin : laplaceTail (D.specMeasure ψ) t ≠ ⊤ :=
      ne_of_lt (hle1.trans_lt (measure_lt_top _ _))
    have h3 : laplaceTail (D.specMeasure ψ) t
        ≤ ENNReal.ofReal (C * Real.exp (-ε₀ * t)) := by
      rw [ENNReal.le_ofReal_iff_toReal_le hfin
        (mul_nonneg hC (Real.exp_nonneg _))]
      exact hbound t ht
    rwa [ENNReal.ofReal_mul hC] at h3

/-- Diagonal Lemma 10.2 with the explicit constant: under a spectral
support gap, `G̃_ψ(t) ≤ μ_ψ(ℝ) e^{-ε₀ t}` — Zeng's Lemma 10.2
constant `‖ρ‖` on the diagonal. -/
theorem LimitSpectralData.corr_le_of_spectralSupportGap
    {H : HilbertSpace} (D : LimitSpectralData H) {ε₀ : ℝ} (hε : 0 < ε₀)
    (h : SpectralSupportGap D ε₀) (ψ : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    D.corr ψ t ≤ ((D.specMeasure ψ) Set.univ).toReal
      * Real.exp (-ε₀ * t) := by
  haveI := D.specFinite ψ
  have hb := laplaceTail_le_exp_mul (μ := D.specMeasure ψ)
    (D.specFinite ψ) hε ht (h ψ)
  refine le_trans (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hb) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-! ## Part B — the spectral form of (MG2′′) -/

/-- A `TransferSystem` enriched with the spectral representation of
each transfer operator: for every volume `(N, p)` and vector `ψ`, a
finite positive measure `μ^ψ_{N,p}` on `[0, ∞)` with
`μ^ψ_{N,p}({0}) = |⟨Ω_{N,p}, ψ⟩|²`, total mass `‖ψ‖²`, and
`‖T_{N,p} ψ‖² = ∫_{[0,∞)} e^{-2 a_N λ} dμ^ψ_{N,p}(λ)` — the
spectral form of one transfer step of size `a_N = C.mesh N`.
This discharges the interface half of gap G-2; no instance is
constructed (gaps G-1, G-6). Source: Zeng, Theorem 10.17,
hypothesis (MG2′′) in its spectral form. -/
structure SpectralTransferSystem {g : GaugeGroup} (C : WilsonFamily g)
    extends TransferSystem C where
  /-- Spectral measure `μ^ψ_{N,p}` of the transfer operator. -/
  specMeasure : ∀ N p, (space N p).carrier → Measure ℝ
  /-- Each spectral measure is finite. -/
  specFinite : ∀ N p ψ, IsFiniteMeasure (specMeasure N p ψ)
  /-- Spectral support lies in `[0, ∞)`: no mass below `0`
  (the transfer operator is a positive contraction semigroup step). -/
  specSupport : ∀ N p ψ, (specMeasure N p ψ) (Set.Iio 0) = 0
  /-- The atom at `0` is the vacuum weight `|⟨Ω_{N,p}, ψ⟩|²`. -/
  specAtom : ∀ N p ψ, (specMeasure N p ψ) {0}
    = ENNReal.ofReal (‖inner ℂ (vacuum N p) ψ‖ ^ 2)
  /-- Total mass is `‖ψ‖²` (the spectral measure represents the
  identity at time `0`). -/
  specTotal : ∀ N p ψ, (specMeasure N p ψ) Set.univ
    = ENNReal.ofReal (‖ψ‖ ^ 2)
  /-- Spectral representation of one transfer step:
  `‖T_{N,p} ψ‖² = ∫_{[0,∞)} e^{-2 a_N λ} dμ^ψ_{N,p}(λ)`. -/
  transferNormSq : ∀ N p (ψ : (space N p).carrier),
    ‖transfer N p ψ‖ ^ 2
      = (∫⁻ x in Set.Ici 0,
          ENNReal.ofReal (Real.exp (-(2 * C.mesh N) * x))
          ∂(specMeasure N p ψ)).toReal

/-- (MG2′′) in spectral form, with the uniform rate `ε₀` explicit:
every per-volume spectral measure vanishes on the open slab
`(0, ε₀)`, uniformly in `N`, `p` and `ψ`. Source: Zeng,
Theorem 10.17, hypothesis (MG2′′). -/
def UniformSpectralGapWith {g : GaugeGroup} {C : WilsonFamily g}
    (S : SpectralTransferSystem C) (ε₀ : ℝ) : Prop :=
  0 < ε₀ ∧ ∀ N p (ψ : (S.space N p).carrier),
    (S.specMeasure N p ψ) (Set.Ioo 0 ε₀) = 0

/-- **The spectral form of (MG2′′) implies the operator-norm form**
(brick 0's `UniformTransferGapWith`): if every per-volume spectral
measure vanishes on `(0, ε₀)`, then for `ψ ⊥ Ω_{N,p}` the atom at
`0` also vanishes, the `Ici` form of Lemma 10.1
(`lintegral_Ici_exp_le_exp_mul`) bounds
`‖T_{N,p} ψ‖² ≤ ‖ψ‖² e^{-2 a_N ε₀}`, and taking square roots gives
`‖T_{N,p} ψ‖ ≤ e^{-a_N ε₀} ‖ψ‖`. This is the finite-volume half of
the implication Zeng's Theorem 10.17 is built on. -/
theorem UniformSpectralGapWith.toUniformTransferGapWith
    {g : GaugeGroup} {C : WilsonFamily g} {S : SpectralTransferSystem C}
    {ε₀ : ℝ} (h : UniformSpectralGapWith S ε₀) :
    UniformTransferGapWith S.toTransferSystem ε₀ := by
  obtain ⟨hε, hsupp⟩ := h
  refine ⟨hε, fun N p ψ horth => ?_⟩
  haveI := S.specFinite N p ψ
  have hmesh : 0 < C.mesh N := by
    have h1 : (0 : ℝ) < ((C.denominator N).val : ℝ) :=
      Nat.cast_pos.mpr (C.denominator N).property
    exact inv_pos.mpr h1
  have hatom : (S.specMeasure N p ψ) {0} = 0 := by
    have e : ‖inner ℂ (S.vacuum N p) ψ‖ ^ 2 = 0 := by
      rw [horth]; simp
    rw [S.specAtom N p ψ, e, ENNReal.ofReal_zero]
  have hbound := lintegral_Ici_exp_le_exp_mul (μ := S.specMeasure N p ψ)
    (S.specFinite N p ψ) hε (τ := 2 * C.mesh N)
    (mul_nonneg (by norm_num) hmesh.le) (hsupp N p ψ) hatom
  have hsq : ‖S.transfer N p ψ‖ ^ 2
      ≤ ‖ψ‖ ^ 2 * Real.exp (-ε₀ * (2 * C.mesh N)) := by
    rw [S.transferNormSq N p ψ]
    refine (ENNReal.toReal_mono ?_ hbound).trans_eq ?_
    · rw [S.specTotal N p ψ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top
    · rw [S.specTotal N p ψ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hexp : Real.exp (-ε₀ * (2 * C.mesh N))
      = (Real.exp (-(C.mesh N * ε₀))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq' : ‖S.transfer N p ψ‖ ^ 2
      ≤ (Real.exp (-(C.mesh N * ε₀)) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, ← hexp,
      mul_comm (Real.exp (-ε₀ * (2 * C.mesh N))) (‖ψ‖ ^ 2)]
    exact hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq'

end YangMills

end
