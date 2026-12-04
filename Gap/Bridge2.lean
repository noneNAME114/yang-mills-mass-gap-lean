import Gap.Bridge

/-! # Brick 2 — bridge layer II: Theorem 10.17 and the Proposition 10.26 architecture

Three pieces, per the stage-0 survey §7.2 (brick 2):

* **Section 1** — Zeng's Theorem 10.17, the bridge from (MG2′′) to
  the continuum gap: if the vacuum-subtracted spectral measures of
  the finite-volume approximants along a subsequence vanish on
  `(0, ε₀)` (the spectral form of (MG2′′)) and their reduced Laplace
  transforms converge pointwise (the input of Zeng's Theorem 6.4),
  then the limit theory's spectral measures vanish on `(0, ε₀)` —
  with the *same* `ε₀`, for every subsequential limit. The proof is
  Zeng's: Lemma 10.1's forward bound at finite volume
  (`laplaceTail_le_exp_mul`, with Zeng's constant `C_ψ = ‖ψ‖²`
  independent of the volume), passage to the limit in the bound,
  and Lemma 10.1's reverse direction (`laplace_support_iff`).
  The identification of finite-volume vectors with limit vectors
  (the field-word dictionary) is packaged into the interface
  `VolumeSpectralApproximation`; it is not constructed from the
  public layer (gaps G-6, G-9 in `PROGRESS.md`). The final upgrade
  from "support gap for all `ψ`" to `σ(H) ⊆ {0} ∪ [ε₀, ∞)`
  (Zeng's Proposition 10.3) is *not* part of the statement: it needs
  a Hamiltonian object and field-word density, both unavailable
  (gap G-7).

* **Section 2** — the junction between the PVM face (brick 0) and
  the spectral face (brick 1): under the slab-compatibility
  hypothesis `PVMSpectralJunction` — the limit spectral measure of
  an energy slab equals the theory's own diagonal measure of the
  spacetime slab — the two faces are equivalent. The hypothesis is
  exactly the point where Stone/SNAG machinery would be needed to
  *derive* the spectral data from the projection-valued measure;
  it is registered as gap G-6, not proved.

* **Section 3** — the conditional architecture of Zeng's
  Proposition 10.26(1), the decomposition of the open implication
  (MG) ⇒ (MG2′′): clause (B-a) is recorded as data
  (`GapTransportData`: per-volume transfer rates, spectrally
  realized); the conversion step of clause (B-b) is Lemma 10.1
  applied volume by volume (proved in Section 1); clause (B-c) —
  the transport of a uniform lower bound on the fixed-volume
  Hamiltonian gaps `Δ_p` to a uniform lower bound on the transfer
  rates `Δ_{N,p}` — is registered as the named open hypothesis
  `BridgeHypothesisBc`, exactly as Zeng registers it (his
  Proposition 10.14 shows no registered input supplies it). The
  architecture theorem then assembles: (MG), fed through (B-b)'s
  conclusion and (B-c), yields (MG2′′) in operator-norm form.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped Topology InnerProductSpace

/-! ## Section 1 — Theorem 10.17: pointwise Laplace convergence -/

/-- Finite-volume spectral approximants of a limit theory, along one
chosen infinite-volume subsequence (Zeng's Theorem 6.4): for each
volume `p` along the subsequence and each limit vector `ψ`, the
vacuum-subtracted spectral measure `μ̃^ψ_p` of the approximant.
The identification of `ψ` with its finite-volume counterparts is
the field-word dictionary of the construction; it is packaged into
this interface, not derived (gaps G-6, G-9). The recorded fields
are exactly what the proof of Theorem 10.17 consumes: finiteness,
the volume-uniform mass bound `μ̃^ψ_p(ℝ) ≤ ‖ψ‖²` (Zeng's
`C_ψ = ‖ψ‖²`, independent of `p`), the same bound for the limit
measure (its own spectral mass identity), and pointwise convergence
of the reduced Laplace transforms at every `t > 0` — Remark 10.18:
no strong convergence, no tightness, no uniformity in `t` is used.
Source: Zeng, Theorem 10.17 and Remark 10.18. -/
structure VolumeSpectralApproximation {H : HilbertSpace}
    (D : LimitSpectralData H) where
  /-- Finite-volume spectral measure `μ̃^ψ_p` along the subsequence. -/
  approxMeasure : ℕ → H.carrier → Measure ℝ
  /-- Each approximant measure is finite. -/
  approxFinite : ∀ p ψ, IsFiniteMeasure (approxMeasure p ψ)
  /-- Volume-uniform mass bound: `μ̃^ψ_p(ℝ) ≤ ‖ψ‖²`, with the
  constant independent of `p` (Zeng's `C_ψ = ‖ψ‖²`). -/
  approxMass : ∀ p (ψ : H.carrier),
    (approxMeasure p ψ) Set.univ ≤ ENNReal.ofReal (‖ψ‖ ^ 2)
  /-- The limit measure's own mass bound:
  `μ̃^ψ_∞(ℝ) ≤ ‖ψ‖²`. -/
  limitMass : ∀ (ψ : H.carrier),
    (D.specMeasure ψ) Set.univ ≤ ENNReal.ofReal (‖ψ‖ ^ 2)
  /-- Pointwise convergence of the reduced Laplace transforms
  (the conclusion of Zeng's Theorem 6.4 for the subsequence). -/
  laplaceTendsto : ∀ (ψ : H.carrier) (t : ℝ), 0 < t →
    Filter.Tendsto (fun p => laplaceTail (approxMeasure p ψ) t)
      Filter.atTop (𝓝 (laplaceTail (D.specMeasure ψ) t))

/-- **Zeng's Theorem 10.17** (the bridge from (MG2′′) to the
continuum gap), at the level of the approximation interface: if
along a subsequence every approximant spectral measure vanishes on
`(0, ε₀)` — the spectral form of (MG2′′), for the vacuum-subtracted
measures, where vacuum subtraction does not touch `(0, ε₀)` — then
the limit theory has a spectral support gap at the same `ε₀`.
Since `ε₀` and the gap hypothesis do not depend on the chosen
subsequence, the conclusion holds for *every* infinite-volume
subsequential limit with the same `ε₀` (Zeng's
subsequence-independence). The proof is Zeng's: the forward bound
of Lemma 10.1 at each volume with constant `‖ψ‖²`, passage to the
limit at each `t > 0`, the mass bound at `t = 0`, and the reverse
direction of Lemma 10.1. -/
theorem VolumeSpectralApproximation.spectralSupportGap
    {H : HilbertSpace} {D : LimitSpectralData H}
    (A : VolumeSpectralApproximation D) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hgap : ∀ p (ψ : H.carrier),
      (A.approxMeasure p ψ) (Set.Ioo 0 ε₀) = 0) :
    SpectralSupportGap D ε₀ := by
  intro ψ
  apply (laplace_support_iff (D.specFinite ψ) hε).mpr
  refine ⟨ENNReal.ofReal (‖ψ‖ ^ 2), ENNReal.ofReal_ne_top,
    fun τ hτ => ?_⟩
  rcases eq_or_lt_of_le hτ with h0 | hpos
  · subst h0
    have h1 : laplaceTail (D.specMeasure ψ) 0
        = (D.specMeasure ψ) (Set.Ioi 0) := by
      unfold laplaceTail
      simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
        MeasureTheory.setLIntegral_one]
    rw [h1]
    calc (D.specMeasure ψ) (Set.Ioi 0)
        ≤ (D.specMeasure ψ) Set.univ :=
          measure_mono (Set.subset_univ _)
      _ ≤ ENNReal.ofReal (‖ψ‖ ^ 2) := A.limitMass ψ
      _ = ENNReal.ofReal (‖ψ‖ ^ 2)
            * ENNReal.ofReal (Real.exp (-ε₀ * 0)) := by
          rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  · have hb : ∀ p, laplaceTail (A.approxMeasure p ψ) τ
        ≤ ENNReal.ofReal (‖ψ‖ ^ 2)
          * ENNReal.ofReal (Real.exp (-ε₀ * τ)) := by
      intro p
      refine le_trans
        (laplaceTail_le_exp_mul (A.approxFinite p ψ) hε hpos.le
          (hgap p ψ)) ?_
      gcongr
      exact A.approxMass p ψ
    exact le_of_tendsto (A.laplaceTendsto ψ τ hpos)
      (Filter.Eventually.of_forall hb)

/-- Theorem 10.17 composed with Proposition 10.19: under the same
hypotheses, the limit theory's diagonal correlators cluster with
the uniform rate `ε₀` — the rate form of the continuum gap. -/
theorem VolumeSpectralApproximation.uniformRateClustering
    {H : HilbertSpace} {D : LimitSpectralData H}
    (A : VolumeSpectralApproximation D) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hgap : ∀ p (ψ : H.carrier),
      (A.approxMeasure p ψ) (Set.Ioo 0 ε₀) = 0) :
    UniformRateClustering D ε₀ :=
  (spectralSupportGap_iff_uniformRateClustering D hε).mp
    (A.spectralSupportGap hε hgap)

/-- **Clause (B-b), conversion step** (Zeng, Proposition 10.26(1)):
a uniform Laplace rate at rate `ε₀` for the approximant spectral
measures — the form in which (MG), transported to the approximants,
controls them "via Lemma 10.1" — gives a spectral support gap
`≥ ε₀` at *every* volume, with the same `ε₀`. This is Lemma 10.1's
reverse direction (`laplace_support_iff`) applied volume by
volume; the constant `K` may depend on the volume and on `ψ`, the
rate may not. What is *not* proved here is the identification of
(MG)'s fixed-volume correlations `S_p` with these approximants'
Laplace transforms — the public layer exports neither object
(gaps G-3, G-9). -/
theorem VolumeSpectralApproximation.approxSupportGap_of_laplaceRate
    {H : HilbertSpace} {D : LimitSpectralData H}
    (A : VolumeSpectralApproximation D) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hrate : ∀ p (ψ : H.carrier), ∃ K : ENNReal, K ≠ ⊤ ∧
      ∀ τ : ℝ, 0 ≤ τ → laplaceTail (A.approxMeasure p ψ) τ
        ≤ K * ENNReal.ofReal (Real.exp (-ε₀ * τ))) :
    ∀ p (ψ : H.carrier),
      (A.approxMeasure p ψ) (Set.Ioo 0 ε₀) = 0 :=
  fun p ψ =>
    (laplace_support_iff (A.approxFinite p ψ) hε).mpr (hrate p ψ)

/-- **Proposition 10.26(2), bridge shape**: a uniform Laplace rate
for the approximants (the transported content of (MG)) implies the
spectral support gap of the limit theory, by composing the (B-b)
conversion step with Theorem 10.17. Zeng's route runs through
pointwise convergence (his Theorem 6.4) and polarization to
Proposition 10.19(2); at the interface level the composition above
is the same bridge, with the identification of (MG)'s correlations
with the approximants registered as gap G-9. -/
theorem VolumeSpectralApproximation.spectralSupportGap_of_laplaceRate
    {H : HilbertSpace} {D : LimitSpectralData H}
    (A : VolumeSpectralApproximation D) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hrate : ∀ p (ψ : H.carrier), ∃ K : ENNReal, K ≠ ⊤ ∧
      ∀ τ : ℝ, 0 ≤ τ → laplaceTail (A.approxMeasure p ψ) τ
        ≤ K * ENNReal.ofReal (Real.exp (-ε₀ * τ))) :
    SpectralSupportGap D ε₀ :=
  A.spectralSupportGap hε (A.approxSupportGap_of_laplaceRate hε hrate)

/-! ## Section 2 — the PVM junction -/

/-- **Slab compatibility** between a `WightmanTheory` and limit
spectral data on the same Hilbert space: for every vector `ψ` and
every width `Δ`, the limit spectral measure of the open energy slab
`(0, Δ)` equals the theory's own diagonal measure
`⟨ψ, E(·)ψ⟩` of the spacetime slab `{0 < p⁰ < Δ}`. This is the
junction point of the PVM face (brick 0) and the spectral face
(brick 1): *deriving* it for the construction means extracting the
scalar spectral measures from the projection-valued measure along
the time axis — Stone/SNAG territory, absent from Mathlib and from
the public layer (gap G-6). It is therefore registered as a
hypothesis, and the equivalence of the two faces is proved
*conditionally* on it in
`PVMSpectralJunction.spectralSupportGap_iff_massGapPVMWith`. -/
structure PVMSpectralJunction {H : HilbertSpace} {Labels : FieldLabels}
    (theory : WightmanTheory H Labels) (D : LimitSpectralData H) :
    Prop where
  /-- The limit spectral measure of a slab is the theory's diagonal
  measure of the spacetime slab. -/
  slab : ∀ (ψ : H.carrier) (Δ : ℝ),
    (D.specMeasure ψ) (Set.Ioo 0 Δ)
      = (theory.energyMomentum.diagonal ψ)
          {p : Spacetime | 0 < time p ∧ time p < Δ}

/-- A projection of the energy–momentum measure vanishes if every
diagonal measure of the region does: `⟨ψ, E(s)ψ⟩ = 0` for all `ψ`
(from `diagonalIdentity`), and self-adjointness plus idempotence
(`intersection` with `left = right = s`) give
`‖E(s)ψ‖² = ⟨ψ, E(s)ψ⟩ = 0`. Pure Mathlib-level operator algebra
on the public layer's `EnergyMomentumMeasure`. -/
theorem EnergyMomentumMeasure.projection_eq_zero_of_diagonal_eq_zero
    {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s)
    (h : ∀ ψ : H.carrier, (E.diagonal ψ) s = 0) :
    E.projection s = 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [ContinuousLinearMap.zero_apply]
  have hinner : inner ℂ ψ (E.projection s ψ) = 0 := by
    have h1 := E.diagonalIdentity hs ψ
    have hreal : (E.diagonal ψ).real s = 0 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl (h ψ))
    rw [hreal] at h1
    simpa using h1.symm
  have hidem : (E.projection s).comp (E.projection s)
      = E.projection s := by
    have h2 := E.intersection hs hs
    rwa [Set.inter_self] at h2
  have h3 : inner ℂ (E.projection s ψ) (E.projection s ψ) = 0 := by
    calc inner ℂ (E.projection s ψ) (E.projection s ψ)
        = inner ℂ ψ ((E.projection s).adjoint (E.projection s ψ)) :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = inner ℂ ψ (E.projection s (E.projection s ψ)) := by
          rw [E.selfAdjoint hs]
      _ = inner ℂ ψ (E.projection s ψ) := by
          rw [← ContinuousLinearMap.comp_apply, hidem]
      _ = 0 := hinner
  have h4 : inner ℂ (E.projection s ψ) (E.projection s ψ)
      = (‖E.projection s ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [h3] at h4
  have h5 : (‖E.projection s ψ‖ : ℂ) = 0 :=
    (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h4.symm
  have h6 : ‖E.projection s ψ‖ = 0 := by exact_mod_cast h5
  exact norm_eq_zero.mp h6

/-- **The two faces agree, conditionally on the junction**: under
slab compatibility (`PVMSpectralJunction`), the spectral support
gap of the limit data at width `Δ` is equivalent to the PVM face of
the mass gap at the same width (brick 0's `MassGapPVMWith`). The
forward direction is the operator-algebra lemma above; the reverse
direction reads `diagonalIdentity` backwards. The substantial
equivalence of the faces for the construction itself stands or
falls with the junction hypothesis — gap G-6. -/
theorem PVMSpectralJunction.spectralSupportGap_iff_massGapPVMWith
    {H : HilbertSpace} {Labels : FieldLabels}
    {theory : WightmanTheory H Labels} {D : LimitSpectralData H}
    (J : PVMSpectralJunction theory D) {Δ : ℝ} (hΔ : 0 < Δ) :
    SpectralSupportGap D Δ ↔ MassGapPVMWith theory Δ := by
  have hs_meas : MeasurableSet
      {p : Spacetime | 0 < time p ∧ time p < Δ} := by
    have hseq : {p : Spacetime | 0 < time p ∧ time p < Δ}
        = time ⁻¹' (Set.Ioo 0 Δ) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
    have htime : Continuous time := PiLp.continuous_apply 2 _ timeAxis
    rw [hseq]
    exact measurableSet_Ioo.preimage htime.measurable
  constructor
  · intro h
    refine ⟨hΔ, ?_⟩
    apply EnergyMomentumMeasure.projection_eq_zero_of_diagonal_eq_zero
      _ hs_meas
    intro ψ
    rw [← J.slab ψ Δ]
    exact h ψ
  · rintro ⟨-, hproj⟩
    intro ψ
    rw [J.slab ψ Δ]
    have h1 := theory.energyMomentum.diagonalIdentity hs_meas ψ
    rw [hproj] at h1
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right] at h1
    have hreal : (theory.energyMomentum.diagonal ψ).real
        {p : Spacetime | 0 < time p ∧ time p < Δ} = 0 := by
      exact_mod_cast h1
    rw [Measure.real_def] at hreal
    have h2 := (ENNReal.toReal_eq_zero_iff _).mp hreal
    rcases h2 with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top _ _)

/-! ## Section 3 — Proposition 10.26(1): the (B-a)/(B-b)/(B-c) architecture -/

/-- **Clause (B-a) as data** (Zeng, Proposition 10.26(1)): a
spectral transfer system (the fixed-volume OS theory carries its
reflection-positive transfer matrices, with the spectral
representation of brick 1, Part B) together with per-volume rates:
`hamiltonianGap p = Δ_p`, the gap of the fixed-volume Hamiltonian
`H_p`, and `transferGap N p = Δ_{N,p} = -a_N⁻¹ log ‖T_{N,p}|_{Ω⊥}‖`.
The field `realized` is the spectral content of (B-a): every
per-volume spectral measure vanishes on `(0, Δ_{N,p})` — the
transfer rate is realized by the spectrum, volume by volume, with
no uniformity across volumes yet. Uniformity is precisely what
(B-b) and (B-c) are about. -/
structure GapTransportData {g : GaugeGroup} {C : WilsonFamily g}
    (S : SpectralTransferSystem C) where
  /-- Fixed-volume Hamiltonian gaps `Δ_p`. -/
  hamiltonianGap : ℕ → ℝ
  /-- Transfer rates `Δ_{N,p}`. -/
  transferGap : ℕ → ℕ → ℝ
  /-- (B-a): the transfer rate is spectrally realized — every
  per-volume spectral measure vanishes on `(0, Δ_{N,p})`. -/
  realized : ∀ N p (ψ : (S.space N p).carrier),
    (S.specMeasure N p ψ) (Set.Ioo 0 (transferGap N p)) = 0

/-- **Clause (B-c) — OPEN HYPOTHESIS** (Zeng, Proposition 10.26(1)):
a uniform lower bound on the fixed-volume Hamiltonian gaps `Δ_p`
is transported to a uniform lower bound on the transfer rates
`Δ_{N,p}` across the ultraviolet sequence. Registered here as a
named hypothesis, **not proved**: Zeng's Proposition 10.14 shows
this is a volume-uniform ultraviolet statement of exactly the kind
no registered input supplies. Any use of the architecture theorem
below is conditional on this hypothesis. -/
structure BridgeHypothesisBc {g : GaugeGroup} {C : WilsonFamily g}
    {S : SpectralTransferSystem C} (G : GapTransportData S) : Prop where
  /-- The transport implication: one rate `ε₀` below every `Δ_p`
  is below every `Δ_{N,p}`. -/
  transport : ∀ ε₀ : ℝ, (∀ p, ε₀ ≤ G.hamiltonianGap p) →
    ∀ N p, ε₀ ≤ G.transferGap N p

/-- The transport step of the architecture: if one rate `ε₀ > 0`
lower-bounds every transfer rate `Δ_{N,p}`, then the spectrally
realized per-volume gaps (B-a) assemble into the *uniform* spectral
form of (MG2′′) at rate `ε₀` — monotonicity of the slab in its
right endpoint. -/
theorem GapTransportData.uniformSpectralGapWith_of_transport
    {g : GaugeGroup} {C : WilsonFamily g} {S : SpectralTransferSystem C}
    (G : GapTransportData S) {ε₀ : ℝ} (hε : 0 < ε₀)
    (h : ∀ N p, ε₀ ≤ G.transferGap N p) :
    UniformSpectralGapWith S ε₀ :=
  ⟨hε, fun N p ψ => measure_mono_null
    (Set.Ioo_subset_Ioo le_rfl (h N p)) (G.realized N p ψ)⟩

/-- **Proposition 10.26(1), conditional architecture**: (MG) implies
(MG2′′), conditional on clauses (B-b) and (B-c). The hypothesis
`hBb` is the *conclusion* of clause (B-b) — (MG) gives
`Δ_p ≥ ε₀` for every fixed volume, with the common rate `ε₀` of
(MG) itself; its conversion content (Lemma 10.1, volume by volume)
is proved in Section 1
(`VolumeSpectralApproximation.approxSupportGap_of_laplaceRate`),
while the identification of (MG)'s correlations with the
fixed-volume spectral data is registered as gap G-9. The
hypothesis `hBc` is clause (B-c), the open transport step. Given
both, (B-a)'s realized rates transport to the uniform spectral
form of (MG2′′), and brick 1's theorem converts it to the
operator-norm form of brick 0. This is an architecture theorem:
it proves that the decomposition is complete, not that any of its
open inputs hold. -/
theorem GapTransportData.uniformTransferGapWith_of_MG
    {Labels : FieldLabels} {Svol : VolumeCorrelations Labels}
    {g : GaugeGroup} {C : WilsonFamily g} {S : SpectralTransferSystem C}
    (G : GapTransportData S) {ε₀ : ℝ}
    (hMG : UniformRateMGWith Svol ε₀)
    (hBb : UniformRateMGWith Svol ε₀ →
      ∀ p, ε₀ ≤ G.hamiltonianGap p)
    (hBc : BridgeHypothesisBc G) :
    UniformTransferGapWith S.toTransferSystem ε₀ :=
  UniformSpectralGapWith.toUniformTransferGapWith
    (G.uniformSpectralGapWith_of_transport hMG.1
      (fun N p => hBc.transport ε₀ (hBb hMG) N p))

end YangMills

end
