import Gap.Bridge2

/-!
# Brick 4 — the Part II conditional layer

Zeng's Part II (his §§11–14 and Appendix B) is a *conditional*
route to the gap: a semiclassical tunneling package for the
finite-volume transfer matrices whose conclusion is Theorem 14.1,
`(COH) + (TUN) + (SPEC) ⟹ (MG2′′)`. This file kernelizes that
route at the level of the registered interfaces, with the same
discipline as bricks 1–3: what Zeng proves is proved here, what he
assumes is registered as a named hypothesis, and what is out of
reach of the current interfaces is registered as a gap in
`PROGRESS.md`. Nothing in this file proves `(MG)` unconditionally.

Contents. §1: the schedule of §11.1 (`κ*`, `β_N`, `κ_N`, `A`) and
the matching identity (11.2) `e^{-cK κ_N B*} = A · a_N`, proved in
full. §2: hypothesis `(TUN)`, registered as a named hypothesis —
Zeng's Remark 11.2 identifies it as the spectral side of the gap
itself, so it is *not* proved and *not* claimed — in the
quantitative form (uniform Morse bounds, `c♯ ∈ [1/8, 8]`) that the
estimates consume, together with the uniform prefactor bounds
(13.6), proved. §3: the tunneling-rate package (Proposition 13.4 in
lower-bound form; its derivation from Lemma 13.1, the coarea
formula (13.1) and Lemma 12.1 is analytic input, gap G-12),
hypothesis `(SPEC)`, and **Theorem 14.1** itself: the rate package
plus `(SPEC)` imply brick 0's operator-norm face `(MG2′′)` with
the explicit uniform rate `ε₀ = min (Λ⁻ A / 2) (coarse rate)`.
Zeng's second conclusion (14.2) is deliberately not asserted: it
needs the operator-norm ⟹ spectral-measure direction registered
in gap G-2. §4: hypothesis `(COH)` and the reduction step of
Proposition B.10 (the Appendix-B clauses, in the assembled form of
Lemma B.7, imply `(COH)`). §5: Lemma B.2's algebraic core — the
quaternionic reduction `det Ȳ_b = |q̄_b|²` and
`Ȳ_bᴴ Ȳ_b = |q̄_b|² • I` — proved in full; its probabilistic clause
is gap G-13. §6: Lemma B.3's moment identities
`E[u] = 0`, `E[vec u vec uᵀ] = (1/4) I₄`, proved from the Haar
symmetries alone (the Haar construction itself is gap G-17; the
scale-invariant form (B.3) is gap G-18). §7: the double-counting
core of identity (B.4), proved, with the harmonic-potential
bookkeeping of Lemma B.5 (the decomposition's existence and
Lemma B.6's chain are gap G-14). §8: Lemma B.8's layer-cake core —
a small-ball bound `μ {|F| < r} ≤ C r³` implies the explicit finite
negative moment `∫⁻ |F|⁻² dμ ≤ 1 + 8C` — proved by dyadic shells;
Zeng's sharp endpoint values are gap G-19. §9: Corollary B.11's
feasibility window, proved as symbolic algebra.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open Classical
open scoped Topology InnerProductSpace ENNReal Matrix

/-! ## §1 — The schedule of §11.1 and the matching identity (11.2) -/

/-- The schedule data of Zeng §11.1: the one-loop coefficient `b₀`,
the chord-price constant `cK`, the coherent-block barrier bound
`B*` (the constant whose uniform bound is hypothesis (COH)), and the
reference coupling `β̄`. All four are positive constants of the
construction; the schedule functions `κ*`, `β_N`, `κ_N` and the
matching constant `A` are derived from them below. -/
structure TunnelingSchedule where
  /-- One-loop coefficient `b₀`. -/
  b0 : ℝ
  /-- Chord-price constant `cK` of the two-well configuration. -/
  cK : ℝ
  /-- Uniform upper bound `B*` on the coherent-block barrier. -/
  Bstar : ℝ
  /-- Reference coupling `β̄`. -/
  βbar : ℝ
  b0_pos : 0 < b0
  cK_pos : 0 < cK
  Bstar_pos : 0 < Bstar
  βbar_pos : 0 < βbar

namespace TunnelingSchedule

/-- `κ* := 1/(2 b₀ cK B*)` (Zeng, (11.1)). -/
def κstar (S : TunnelingSchedule) : ℝ := (2 * S.b0 * S.cK * S.Bstar)⁻¹

/-- `A := e^{-β̄/(2b₀)} > 0`, the constant of the matching identity
(11.2). Zeng's Remark 11.1: `A` is a convention-level quantity and
only `A > 0` enters the deductive steps of Part II. -/
def A (S : TunnelingSchedule) : ℝ := Real.exp (-(S.βbar / (2 * S.b0)))

/-- `β(a) := β̄ - 2 b₀ log a`: Zeng's `β_N = β̄ + 2 b₀ log a_N⁻¹`
(11.1), written as a function of the mesh `a = a_N`. -/
def β (S : TunnelingSchedule) (a : ℝ) : ℝ := S.βbar - 2 * S.b0 * Real.log a

/-- `κ(a) := β(a) κ*`: Zeng's `κ_N = β_N κ*` (11.1). -/
def κ (S : TunnelingSchedule) (a : ℝ) : ℝ := S.β a * S.κstar

theorem A_pos (S : TunnelingSchedule) : 0 < S.A := Real.exp_pos _

theorem κstar_pos (S : TunnelingSchedule) : 0 < S.κstar :=
  inv_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) S.b0_pos) S.cK_pos)
    S.Bstar_pos)

/-- The algebraic heart of the matching identity:
`cK · κ(a) · B* = β(a)/(2 b₀)`, since `cK · B* · κ* = (2 b₀)⁻¹`. -/
theorem cK_mul_κ_mul_Bstar (S : TunnelingSchedule) (a : ℝ) :
    S.cK * S.κ a * S.Bstar = S.β a / (2 * S.b0) := by
  have h1 : S.cK * S.Bstar * S.κstar = (2 * S.b0)⁻¹ := by
    have hne : (S.cK * S.Bstar) ≠ 0 :=
      mul_ne_zero S.cK_pos.ne' S.Bstar_pos.ne'
    have h2 : (2 * S.b0 * S.cK * S.Bstar)
        = (2 * S.b0) * (S.cK * S.Bstar) := by ring
    calc S.cK * S.Bstar * S.κstar
        = (S.cK * S.Bstar) * ((2 * S.b0) * (S.cK * S.Bstar))⁻¹ := by
          rw [κstar, h2]
      _ = (S.cK * S.Bstar)
          * ((S.cK * S.Bstar)⁻¹ * (2 * S.b0)⁻¹) := by rw [mul_inv_rev]
      _ = (2 * S.b0)⁻¹ := mul_inv_cancel_left₀ hne _
  calc S.cK * S.κ a * S.Bstar
      = S.β a * (S.cK * S.Bstar * S.κstar) := by rw [κ]; ring
    _ = S.β a * (2 * S.b0)⁻¹ := by rw [h1]
    _ = S.β a / (2 * S.b0) := (div_eq_mul_inv _ _).symm

/-- **The matching identity (11.2)**: `e^{-cK κ_N B*} = A · a_N`,
exactly. The two divergent logarithms of the schedule cancel; this
is pure algebra in the schedule data and is proved in full. -/
theorem matching_identity (S : TunnelingSchedule) {a : ℝ} (ha : 0 < a) :
    Real.exp (-(S.cK * S.κ a * S.Bstar)) = S.A * a := by
  have hb0 : (2 * S.b0) ≠ 0 := ne_of_gt (mul_pos (by norm_num) S.b0_pos)
  have hβ : S.β a / (2 * S.b0) = S.βbar / (2 * S.b0) - Real.log a := by
    rw [β, sub_div, mul_div_cancel_left₀ _ hb0]
  rw [cK_mul_κ_mul_Bstar, hβ,
    show -(S.βbar / (2 * S.b0) - Real.log a)
      = Real.log a + -(S.βbar / (2 * S.b0)) by ring,
    Real.exp_add, Real.exp_log ha, mul_comm]
  rfl

/-- The mesh of the Wilson family is positive. -/
theorem mesh_pos {g : GaugeGroup} (C : WilsonFamily g) (N : ℕ) :
    0 < C.mesh N :=
  inv_pos.mpr (Nat.cast_pos.mpr (C.denominator N).property)

/-- The mesh of the Wilson family is at most `1`. -/
theorem mesh_le_one {g : GaugeGroup} (C : WilsonFamily g) (N : ℕ) :
    C.mesh N ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((C.denominator N).val : ℝ) := by
    exact_mod_cast (C.denominator N).property
  exact inv_le_one_of_one_le₀ h1

/-- Along the Wilson family the large parameter is always positive:
`κ_N = β_N κ* > 0`, since `log a_N ≤ 0` forces `β_N ≥ β̄ > 0`. -/
theorem κ_mesh_pos {g : GaugeGroup} (S : TunnelingSchedule)
    (C : WilsonFamily g) (N : ℕ) : 0 < S.κ (C.mesh N) := by
  have hlog : Real.log (C.mesh N) ≤ 0 :=
    Real.log_nonpos (mesh_pos C N).le (mesh_le_one C N)
  have hβ : 0 < S.β (C.mesh N) := by
    have hle : 2 * S.b0 * Real.log (C.mesh N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) S.b0_pos.le) hlog
    show 0 < S.βbar - 2 * S.b0 * Real.log (C.mesh N)
    linarith [S.βbar_pos]
  exact mul_pos hβ S.κstar_pos

end TunnelingSchedule

/-! ## §2 — Hypothesis (TUN) and the prefactor bounds (13.6) -/

/-- **Hypothesis (TUN) — NAMED HYPOTHESIS, NOT PROVED.** Zeng's
tunneling certificate (§11.2): for each fine volume there exist two
wells, a transport path, and a foliation in which the action
separates as `S = κ_N Φ_p(s) + Ψ_p(s, y)` (11.4), with `Φ_p` having
exactly two nondegenerate minima and barrier
`Δ_p = cK B*`, and with curvatures at the wells and the saddle
uniformly bounded above and below.

Zeng's Remark 11.2 is explicit about the status of this hypothesis:
(TUN) is *the spectral side of the mass gap itself* — any proof of
(MG) along the semiclassical route of Part II must construct its
data, and no registered input certifies it. It is registered here
as a named hypothesis, in the quantitative form that the estimates
of §13 actually consume: the barrier identity `Δ_p = cK B*` (which
is why the exponent in the tunneling rate (13.4) is written
`cK κ_N B*`), the uniform two-sided Morse bounds on the curvatures
`μ_p` (at the wells) and `ω_p` (at the relevant saddle), and the
two-sided bound `c♯ ∈ [1/8, 8]` on the universal Muckenhoupt
comparison constant of Proposition 13.4. The geometric clauses
(wells, path, foliation, `C⁴` bounds, bi-Lipschitz Jacobian) are
the microscopic content of the hypothesis; their construction is
Zeng's remaining open problem (O3), and nothing in this file proves
or claims them. -/
structure HypothesisTUN (S : TunnelingSchedule) where
  /-- Well curvatures `μ_p = Φ''_p(well)`. -/
  morseMu : ℕ → ℕ → ℝ
  /-- Saddle curvatures `ω_p = -Φ''_p(s*_p)`. -/
  morseOmega : ℕ → ℕ → ℝ
  /-- Uniform lower Morse bound for `μ_p`. -/
  muLo : ℝ
  /-- Uniform upper Morse bound for `μ_p`. -/
  muHi : ℝ
  /-- Uniform lower Morse bound for `ω_p`. -/
  omegaLo : ℝ
  /-- Uniform upper Morse bound for `ω_p`. -/
  omegaHi : ℝ
  muLo_pos : 0 < muLo
  omegaLo_pos : 0 < omegaLo
  morseMu_bounds : ∀ N p, muLo ≤ morseMu N p ∧ morseMu N p ≤ muHi
  morseOmega_bounds : ∀ N p, omegaLo ≤ morseOmega N p ∧ morseOmega N p ≤ omegaHi
  /-- The universal two-sided constant `c♯` of the sharp Muckenhoupt
  comparison (Proposition 13.4). -/
  csharp : ℝ
  csharp_lo : 1 / 8 ≤ csharp
  csharp_hi : csharp ≤ 8

namespace HypothesisTUN

variable {S : TunnelingSchedule} (tun : HypothesisTUN S)

/-- The prefactor of Proposition 13.4, (13.5):
`Λ(p) = √(μ_p ω_p) / (2π) · c♯`. -/
def prefactor (N p : ℕ) : ℝ :=
  Real.sqrt (tun.morseMu N p * tun.morseOmega N p) / (2 * Real.pi)
    * tun.csharp

/-- The uniform lower prefactor bound `Λ⁻` of (13.6), assembled from
the uniform Morse bounds and `c♯ ≥ 1/8`. -/
def prefactorLo : ℝ :=
  Real.sqrt (tun.muLo * tun.omegaLo) / (2 * Real.pi) * (1 / 8)

/-- The uniform upper prefactor bound `Λ⁺` of (13.6). -/
def prefactorHi : ℝ :=
  Real.sqrt (tun.muHi * tun.omegaHi) / (2 * Real.pi) * 8

theorem prefactorLo_pos : 0 < tun.prefactorLo :=
  mul_pos (div_pos (Real.sqrt_pos.mpr (mul_pos tun.muLo_pos
    tun.omegaLo_pos)) (mul_pos (by norm_num) Real.pi_pos)) (by norm_num)

/-- **The uniform prefactor bounds (13.6)**: `0 < Λ⁻ ≤ Λ(p) ≤ Λ⁺`
for every volume, immediate from the uniform Morse bounds of (TUN)
and `c♯ ∈ [1/8, 8]`. Proved in full. -/
theorem prefactor_bounds (N p : ℕ) :
    tun.prefactorLo ≤ tun.prefactor N p ∧
      tun.prefactor N p ≤ tun.prefactorHi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hμ := tun.morseMu_bounds N p
  have hω := tun.morseOmega_bounds N p
  have hprod_lo : tun.muLo * tun.omegaLo
      ≤ tun.morseMu N p * tun.morseOmega N p :=
    mul_le_mul hμ.1 hω.1 tun.omegaLo_pos.le
      (tun.muLo_pos.le.trans hμ.1)
  have hprod_hi : tun.morseMu N p * tun.morseOmega N p
      ≤ tun.muHi * tun.omegaHi :=
    mul_le_mul hμ.2 hω.2
      (tun.omegaLo_pos.le.trans hω.1)
      (tun.muLo_pos.le.trans (hμ.1.trans hμ.2))
  have hsqrt_lo : Real.sqrt (tun.muLo * tun.omegaLo)
      ≤ Real.sqrt (tun.morseMu N p * tun.morseOmega N p) :=
    Real.sqrt_le_sqrt hprod_lo
  have hsqrt_hi : Real.sqrt (tun.morseMu N p * tun.morseOmega N p)
      ≤ Real.sqrt (tun.muHi * tun.omegaHi) :=
    Real.sqrt_le_sqrt hprod_hi
  have hdiv_lo : Real.sqrt (tun.muLo * tun.omegaLo) / (2 * Real.pi)
      ≤ Real.sqrt (tun.morseMu N p * tun.morseOmega N p)
        / (2 * Real.pi) :=
    (div_le_div_iff_of_pos_right h2pi).mpr hsqrt_lo
  have hdiv_hi : Real.sqrt (tun.morseMu N p * tun.morseOmega N p)
        / (2 * Real.pi)
      ≤ Real.sqrt (tun.muHi * tun.omegaHi) / (2 * Real.pi) :=
    (div_le_div_iff_of_pos_right h2pi).mpr hsqrt_hi
  have hnn_mid : (0 : ℝ)
      ≤ Real.sqrt (tun.morseMu N p * tun.morseOmega N p)
        / (2 * Real.pi) :=
    div_nonneg (Real.sqrt_nonneg _) h2pi.le
  have hnn_hi : (0 : ℝ) ≤ Real.sqrt (tun.muHi * tun.omegaHi)
      / (2 * Real.pi) :=
    div_nonneg (Real.sqrt_nonneg _) h2pi.le
  have hc_lo : (0 : ℝ) ≤ tun.csharp := by linarith [tun.csharp_lo]
  constructor
  · exact mul_le_mul hdiv_lo tun.csharp_lo (by norm_num) hnn_mid
  · exact mul_le_mul hdiv_hi tun.csharp_hi hc_lo hnn_hi

end HypothesisTUN

/-! ## §3 — The tunneling rate, (SPEC), and Theorem 14.1 -/

/-- **The tunneling-rate package of Proposition 13.4, in the form
Theorem 14.1 consumes.** Under (COH) and (TUN), Zeng's
Proposition 13.4 gives
`ρ_latt(p) = Λ(p) e^{-cK κ_N B*} (1 + O(κ_N^{-1/2}))` with
`Λ⁻ ≤ Λ(p) ≤ Λ⁺` (13.6). Recorded here: the rate function
`ρ_latt` of (11.3), the relative-error constant of the
`O(κ_N^{-1/2})`, the lower-bound form of (13.4) with `Λ(p)`
replaced by its uniform lower bound `Λ⁻` (justified by (13.6),
proved in §2), and the coarse-layer bound of Theorem 14.1's proof.

Two inputs are *not* proved in this file and are registered in
`PROGRESS.md`: the derivation of (13.4) itself — Lemma 13.1's
two-well Laplace asymptotics, the coarea decomposition (13.1), and
Lemma 12.1's transverse fiber gap, assembled under the coherent
block control of (COH) — is analytic input (gap G-12); and the
coarse-layer bound packages Lemma 10.11's pointwise positivity
`ρ_latt(p) > 0` together with the finiteness of the coarse layers
along the construction's volume sequence. -/
structure TunnelingRateData {g : GaugeGroup} {C : WilsonFamily g}
    (T : TransferSystem C) (S : TunnelingSchedule)
    (tun : HypothesisTUN S) where
  /-- The lattice Poincaré rate `ρ_latt(N, p)` of (11.3). -/
  rate : ℕ → ℕ → ℝ
  /-- The relative-error constant in the `O(κ_N^{-1/2})` of (13.4). -/
  errConst : ℝ
  errConst_nonneg : 0 ≤ errConst
  /-- **Proposition 13.4, lower-bound form** (with `Λ⁻` for `Λ(p)`):
  for every volume, the rate is at least the tunneling exponential
  times the relative-error factor. -/
  rate_lower : ∀ N p,
    tun.prefactorLo * Real.exp (-(S.cK * S.κ (C.mesh N) * S.Bstar)) *
        (1 - errConst / Real.sqrt (S.κ (C.mesh N))) ≤ rate N p
  /-- The uniform rate on the coarse layers. -/
  coarseRate : ℝ
  coarseRate_pos : 0 < coarseRate
  /-- **Coarse layers**: on layers with `κ_N < (2 C₁)²` the rate
  still dominates `coarseRate · a_N` (Lemma 10.11's pointwise
  positivity, in the uniform form of Theorem 14.1's proof). -/
  coarse_lower : ∀ N p, S.κ (C.mesh N) < (2 * errConst) ^ 2 →
    C.mesh N * coarseRate ≤ rate N p

namespace TunnelingRateData

variable {g : GaugeGroup} {C : WilsonFamily g} {T : TransferSystem C}
  {S : TunnelingSchedule} {tun : HypothesisTUN S}

/-- On fine layers the relative error of (13.4) is at most `1/2`:
`C₁ / √κ_N ≤ 1/2` once `κ_N ≥ (2 C₁)²`. -/
theorem err_factor_ge (D : TunnelingRateData T S tun) {N : ℕ}
    (hκ : (2 * D.errConst) ^ 2 ≤ S.κ (C.mesh N)) :
    (1 : ℝ) / 2 ≤ 1 - D.errConst / Real.sqrt (S.κ (C.mesh N)) := by
  have hκpos : 0 < S.κ (C.mesh N) := S.κ_mesh_pos C N
  have hsqrt : (2 * D.errConst) ≤ Real.sqrt (S.κ (C.mesh N)) := by
    have h := Real.sqrt_le_sqrt hκ
    rwa [Real.sqrt_sq (mul_nonneg (by norm_num) D.errConst_nonneg)]
      at h
  have hdiv : D.errConst / Real.sqrt (S.κ (C.mesh N)) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le D.errConst_nonneg with h0 | hpos
    · rw [← h0, zero_div]; norm_num
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr hκpos)]
      linarith
  linarith

/-- **The fine-layer bound of Theorem 14.1's proof**: on layers with
`κ_N ≥ (2 C₁)²`, the matching identity (11.2) turns (13.4) into
`ρ_latt(N, p) ≥ (Λ⁻ A / 2) · a_N`. -/
theorem rate_fine (D : TunnelingRateData T S tun) {N p : ℕ}
    (hκ : (2 * D.errConst) ^ 2 ≤ S.κ (C.mesh N)) :
    C.mesh N * (tun.prefactorLo * S.A / 2) ≤ D.rate N p := by
  have hmesh : 0 < C.mesh N := TunnelingSchedule.mesh_pos C N
  have hfac := D.err_factor_ge hκ
  have h := D.rate_lower N p
  rw [S.matching_identity hmesh] at h
  have hX : (0 : ℝ) ≤ tun.prefactorLo * (S.A * C.mesh N) :=
    mul_nonneg tun.prefactorLo_pos.le
      (mul_nonneg S.A_pos.le hmesh.le)
  calc C.mesh N * (tun.prefactorLo * S.A / 2)
      = (1 / 2) * (tun.prefactorLo * (S.A * C.mesh N)) := by ring
    _ ≤ (1 - D.errConst / Real.sqrt (S.κ (C.mesh N)))
          * (tun.prefactorLo * (S.A * C.mesh N)) :=
        mul_le_mul_of_nonneg_right hfac hX
    _ = tun.prefactorLo * (S.A * C.mesh N)
          * (1 - D.errConst / Real.sqrt (S.κ (C.mesh N))) := by ring
    _ ≤ D.rate N p := h

/-- **Theorem 14.1's uniform lattice bound**: for *every* volume,
`ρ_latt(N, p) ≥ ε₀' · a_N` with
`ε₀' = min (Λ⁻ A / 2) (coarse rate) > 0`. Fine layers use (13.4);
coarse layers use the packaged pointwise positivity. -/
theorem rate_uniform (D : TunnelingRateData T S tun) (N p : ℕ) :
    C.mesh N * min (tun.prefactorLo * S.A / 2) D.coarseRate
      ≤ D.rate N p := by
  by_cases hκ : (2 * D.errConst) ^ 2 ≤ S.κ (C.mesh N)
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (TunnelingSchedule.mesh_pos C N).le).trans (D.rate_fine hκ)
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (TunnelingSchedule.mesh_pos C N).le).trans (D.coarse_lower N p (not_le.mp hκ))

end TunnelingRateData

/-- **Hypothesis (SPEC) — the spectral identification.** Zeng
(§11.2): `ρ_latt(p) = -log (λ₂(T_p) / λ₁(T_p))`, where `T_p` is the
reflection-positive transfer matrix of the finite-volume theory and
`λ₁ > λ₂` its two largest eigenvalues. The content Theorem 14.1
consumes is the operator bound recorded here: one transfer step
contracts the vacuum-orthogonal complement by `e^{-ρ_latt}`.
Zeng's Lemma B.1 shows the identification is a standard fact when
`ρ_latt` is read off the temporal Dirichlet form; the remaining
identification of that form with the spatial-bond form to which
§13 applies is part of the spectral side of the gap
(Remark 11.2), so (SPEC) enters the conditional theorem as a named
hypothesis, not as a proved clause. -/
structure HypothesisSPEC {g : GaugeGroup} {C : WilsonFamily g}
    (T : TransferSystem C) (rate : ℕ → ℕ → ℝ) : Prop where
  /-- One transfer step contracts `Ω^⊥` by `e^{-ρ_latt(N, p)}`. -/
  transfer_le : ∀ N p (ψ : (T.space N p).carrier),
    inner ℂ (T.vacuum N p) ψ = 0 →
      ‖T.transfer N p ψ‖ ≤ Real.exp (-(rate N p)) * ‖ψ‖

/-- **Theorem 14.1 (Conditional mass gap)** — Zeng's Part II main
theorem at the level of the registered interfaces: assuming the
tunneling-rate package (Proposition 13.4, whose hypotheses are
(COH) and (TUN)) and the spectral identification (SPEC), the
transfer system satisfies (MG2′′) with the explicit uniform rate
`ε₀ = min (Λ⁻ A / 2) (coarse rate) > 0` — Zeng's
`ε₀ = (1/2) Λ⁻ A` of (14.1), with the coarse-layer minimum of his
proof folded in. The proof is his: the uniform lattice bound
`ρ_latt ≥ ε₀ a_N` (§3, `rate_uniform`) transported through (SPEC).

The conclusion is brick 0's operator-norm face of the gap. Zeng's
second conclusion (14.2) — `σ(H) ⊆ {0} ∪ [ε₀, ∞)` for every
infinite-volume subsequential limit, via his Theorem 10.17 — is
*not* asserted here: passing from the operator-norm form of
(MG2′′) to the spectral-measure form consumed by brick 2's
Theorem 10.17 is the reverse direction registered in gap G-2. -/
theorem theorem_14_1 {g : GaugeGroup} {C : WilsonFamily g}
    {T : TransferSystem C} {S : TunnelingSchedule}
    {tun : HypothesisTUN S} (D : TunnelingRateData T S tun)
    (hSPEC : HypothesisSPEC T D.rate) :
    UniformTransferGapWith T
      (min (tun.prefactorLo * S.A / 2) D.coarseRate) := by
  refine ⟨lt_min (div_pos (mul_pos tun.prefactorLo_pos S.A_pos)
    (by norm_num)) D.coarseRate_pos, fun N p ψ horth => ?_⟩
  refine (hSPEC.transfer_le N p ψ horth).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine Real.exp_le_exp.mpr ?_
  exact neg_le_neg (D.rate_uniform N p)

/-! ## §4 — Hypothesis (COH) and the Appendix B reduction (Proposition B.10) -/

/-- **Hypothesis (COH) — coherent-block moments.** Zeng (§11.2):
the coherent-block barrier `B_N` satisfies `E[B_N] ≤ B*` uniformly
in `(N, L)`, with the block-determinant control (single `ℝ⁴` walk,
second-moment weight `γ = 4`, non-negative block correlations)
supplied by the SU(2) defining-representation algebra of §12 and
Appendix B. At the level of this file, the consumable content of
(COH) is the uniform bound recorded here: it is what fixes `B*` in
the schedule of §11.1, and hence the barrier `Δ_p = cK B*` in
(TUN). The Appendix-B clauses that *supply* the bound are the
subject of §§5–8 and of the reduction theorem below. -/
structure HypothesisCOH {g : GaugeGroup} {C : WilsonFamily g}
    (S : TunnelingSchedule) where
  /-- The coherent-block moment `E[B_N]` at `(N, p)`. -/
  blockMoment : ℕ → ℕ → ℝ
  /-- Uniformity: `E[B_N] ≤ B*` for every volume. -/
  moment_le : ∀ N p, blockMoment N p ≤ S.Bstar

/-- The data of Lemma B.7's assembly (the (COH)-H clause): the
harmonic platform value `μ_harm` — the design-bound input of
Remarks B.12–B.13, `inf_n μ_harm(n, p) ≥ μ₀(p₀) > 0` under a fixed
design bound `p ≥ p₀ > p_c`, whose platform values are numerical,
model-level input — the response constant `C`, the inverse-moment
constant `c₄` of Lemma B.8, and the conclusion of Lemma B.7 (B.6)
itself, `E[B_N] ≤ C² c₄ / (8 μ_harm)`. The Hölder step of
Lemma B.7 (exponents `(3, 3/2)`) and the implicit-function response
bound `δ_b ≲ C s_b / |q̄_b|` it consumes are analytic inputs,
registered as gap G-15; the multi-bond SU(2) transport extension
that Proposition B.10 also names as remaining is registered as
gap G-16. -/
structure CohAssemblyData {g : GaugeGroup} {C : WilsonFamily g}
    (S : TunnelingSchedule) where
  /-- The coherent-block moment `E[B_N]` at `(N, p)`. -/
  blockMoment : ℕ → ℕ → ℝ
  /-- The response constant `C` of Lemma B.7. -/
  respC : ℝ
  /-- The inverse-moment constant `c₄` of Lemma B.8. -/
  c4 : ℝ
  /-- The harmonic platform value `μ_harm > 0` (design bound). -/
  muHarm : ℝ
  respC_pos : 0 < respC
  c4_pos : 0 < c4
  muHarm_pos : 0 < muHarm
  /-- **Lemma B.7's bound (B.6)**, as the assembly input. -/
  b7_bound : ∀ N p, blockMoment N p ≤ respC ^ 2 * c4 / (8 * muHarm)
  /-- `B*` is the value Lemma B.7's bound supplies (the convention
  of Corollary B.11). -/
  Bstar_eq : S.Bstar = respC ^ 2 * c4 / (8 * muHarm)

/-- **Proposition B.10, the reduction step**: given the
block-algebraic clauses of Appendix B in the assembled form of
Lemma B.7 (with the design-bound platform value), hypothesis (COH)
follows. This is the formal content of Zeng's corrected
Proposition B.10: after Lemmas B.2–B.8, the remaining clause of
(COH) reduces to the design bound and the multi-bond extension,
packaged here as `CohAssemblyData`. -/
def CohAssemblyData.toCOH {g : GaugeGroup} {C : WilsonFamily g}
    {S : TunnelingSchedule} (D : CohAssemblyData (C := C) S) :
    HypothesisCOH (C := C) S :=
  ⟨D.blockMoment, fun N p => by
    rw [D.Bstar_eq]; exact D.b7_bound N p⟩

/-! ## §5 — SU(2) block algebra I: the quaternionic reduction (Lemma B.2) -/

/-- The defining representation of the quaternion with coordinate
vector `x = (a, b, c, d) ∈ ℝ⁴` (i.e. `q = a + bi + cj + dk`):
`mat(q) = [[a + bi, c + di], [-(c - di), a - bi]] ∈ M₂(ℂ)`.
Zeng, Lemma B.2 and §12 (SU(2) identified with the unit
quaternions via the defining representation). -/
def matQ (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨-(x 2), x 3⟩, ⟨x 0, -(x 1)⟩]

/-- **Lemma B.2, algebraic core (the determinant)**:
`det mat(q) = |q|²`, the sum of the four squared coordinates.
Proved in full by entrywise computation. -/
theorem det_matQ (x : Fin 4 → ℝ) :
    (matQ x).det = ((∑ i, x i ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_four, Matrix.det_fin_two]
  apply Complex.ext <;> simp [matQ, pow_two] <;> ring

/-- **Lemma B.2, algebraic core (the singular values)**:
`mat(q)ᴴ mat(q) = |q|² • I` — both singular values of `mat(q)`
equal `|q|`, since the singular values are the square roots of the
eigenvalues of `mat(q)ᴴ mat(q)`. Proved in full by entrywise
computation. -/
theorem matQ_conjTranspose_mul (x : Fin 4 → ℝ) :
    (matQ x)ᴴ * matQ x
      = ((∑ i, x i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

/-- **Lemma B.2 for block sums**: for the weighted block sum
`q̄_b = ∑_x w_x q_x` of §12 (weights `w_x ≥ 0`, `∑ w_x = 1` — the
identity itself needs neither), the determinant of the summed
matrix `Ȳ_b = mat(q̄_b)` is `|q̄_b|²`. This is the
"determinant degeneracy" of Proposition B.10: after it, `q̄_b` is a
single four-dimensional walk. The probabilistic clause of
Lemma B.2 — `P(|q̄_b| < h) ~ C (h/‖w‖₂)⁴`, i.e. the inverse-moment
exponent `γ = 4` — is a local-central-limit input and is *not*
proved here (gap G-13). -/
theorem det_matQ_blockSum {ι : Type} [Fintype ι] (w : ι → ℝ)
    (q : ι → Fin 4 → ℝ) :
    (matQ (fun i => ∑ j, w j * q j i)).det
      = ((∑ i, (∑ j, w j * q j i) ^ 2 : ℝ) : ℂ) :=
  det_matQ _

/-- The singular-value form of the block-sum identity:
`Ȳ_bᴴ Ȳ_b = |q̄_b|² • I`. -/
theorem matQ_blockSum_conjTranspose_mul {ι : Type} [Fintype ι]
    (w : ι → ℝ) (q : ι → Fin 4 → ℝ) :
    (matQ (fun i => ∑ j, w j * q j i))ᴴ
        * matQ (fun i => ∑ j, w j * q j i)
      = ((∑ i, (∑ j, w j * q j i) ^ 2 : ℝ) : ℂ)
        • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  matQ_conjTranspose_mul _

/-! ## §6 — SU(2) block algebra II: the Haar moments (Lemma B.3) -/

/-- The symmetry content of the Haar measure on `SU(2) ≅ S³` that
Lemma B.3 consumes: a probability measure on the coordinate space
`ℝ⁴`, supported on the unit sphere (the unit quaternions), and
invariant under coordinate permutations and single-coordinate sign
flips. For the product Haar measure these are exactly the facts
Zeng's Lemma B.3 cites — the reflections and permutations of the
four coordinates preserve Haar measure on `SU(2) ≅ S³`. The
construction of the Haar measure and the verification of these
symmetries for it are *not* done here (gap G-17); the moment
identities of Lemma B.3 are proved from the symmetries alone. -/
structure HaarSymmetry (μ : Measure (Fin 4 → ℝ)) : Prop where
  /-- Invariance under coordinate permutations. -/
  map_perm : ∀ π : Equiv.Perm (Fin 4),
    Measure.map (fun x i => x (π i)) μ = μ
  /-- Invariance under single-coordinate sign flips. -/
  map_flip : ∀ i : Fin 4,
    Measure.map (fun x => Function.update x i (-(x i))) μ = μ
  /-- Support on the unit sphere: `∑ j, (x j)² = 1` a.e. -/
  support_sphere : ∀ᵐ x ∂μ, ∑ j, (x j) ^ 2 = 1

/-- **Lemma B.3, first moments**: `E[u] = 0`. Each coordinate has
mean zero: the sign flip at that coordinate preserves the measure
and negates the coordinate, so the mean is its own negative. -/
theorem haar_mean_zero (μ : Measure (Fin 4 → ℝ))
    [IsProbabilityMeasure μ] (hμ : HaarSymmetry μ) (i : Fin 4) :
    ∫ x, x i ∂μ = 0 := by
  have hcont : Continuous
      fun x : Fin 4 → ℝ => Function.update x i (-(x i)) :=
    Continuous.update continuous_id i (continuous_apply i).neg
  have h2 : ∫ x, (Function.update x i (-(x i))) i ∂μ
      = ∫ x, -(x i) ∂μ :=
    integral_congr_ae (ae_of_all μ fun x =>
      Function.update_self i (-(x i)) x)
  have h1 : ∫ x, x i ∂μ = ∫ x, -(x i) ∂μ := by
    conv_lhs => rw [← hμ.map_flip i]
    rw [integral_map hcont.measurable.aemeasurable
      (continuous_apply i).aestronglyMeasurable]
    exact h2
  rw [integral_neg] at h1
  linarith

/-- **Lemma B.3, second moments**:
`E[vec u · vec uᵀ] = (1/4) I₄`, i.e.
`∫ (x i * x j) dμ = δ_ij / 4`. Diagonal entries: permutation
invariance makes all four equal, and their sum is
`∫ ∑ k, (x k)² dμ = ∫ 1 dμ = 1` by the sphere support, so each is
`1/4`. Off-diagonal entries: the sign flip at `i` preserves the
measure and negates `x i * x j`, so the integral is its own
negative. Zeng's scale-invariant form (B.3) — the same identity
after recentering the block sum, `inf λmin(Σ_N)/‖w_N‖²₂ ≥ 1/4` —
additionally consumes the independence bookkeeping across the
block sum and is registered as gap G-18. -/
theorem haar_second_moments (μ : Measure (Fin 4 → ℝ))
    [IsProbabilityMeasure μ] (hμ : HaarSymmetry μ) (i j : Fin 4) :
    ∫ x, (x i * x j) ∂μ = if i = j then 1 / 4 else 0 := by
  have hbound : ∀ᵐ x ∂μ, ∀ k, |x k| ≤ 1 :=
    hμ.support_sphere.mono fun x hx k => by
      have h1 : (x k) ^ 2 ≤ 1 := by
        rw [← hx]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ k)
      exact (sq_le_one_iff_abs_le_one (x k)).mp h1
  have hprod : ∀ k l, Integrable (fun x => x k * x l) μ := by
    intro k l
    refine Integrable.of_bound
      ((continuous_apply k).mul (continuous_apply l)).aestronglyMeasurable
      1 ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hle : |x k| * |x l| ≤ 1 * 1 :=
      mul_le_mul (hx k) (hx l) (abs_nonneg _) (by norm_num)
    simpa using hle
  have hdiag : ∀ k l : Fin 4,
      ∫ x, (x k * x k) ∂μ = ∫ x, (x l * x l) ∂μ := by
    intro k l
    have hcont : Continuous
        fun x : Fin 4 → ℝ => fun i => x (Equiv.swap k l i) :=
      continuous_pi fun i => continuous_apply _
    have hmeas : AEStronglyMeasurable (fun y : Fin 4 → ℝ => y l * y l)
        (Measure.map (fun x i => x (Equiv.swap k l i)) μ) :=
      ((continuous_apply l).mul (continuous_apply l)).aestronglyMeasurable
    conv_rhs => rw [← hμ.map_perm (Equiv.swap k l)]
    rw [integral_map hcont.measurable.aemeasurable hmeas]
    exact integral_congr_ae (ae_of_all μ fun x => by
      simp [Equiv.swap_apply_right])
  have hsum : ∑ k, ∫ x, (x k * x k) ∂μ = 1 := by
    rw [← integral_finsetSum Finset.univ (fun k _ => hprod k k)]
    have hEq : ∀ᵐ x ∂μ, (∑ k, (x k * x k)) = 1 :=
      hμ.support_sphere.mono fun x hx => by
        rw [← hx]
        exact Finset.sum_congr rfl fun j _ => (pow_two (x j)).symm
    have hone : ∫ x, (1 : ℝ) ∂μ = 1 := by simp [integral_const]
    rwa [integral_congr_ae hEq]
  have hoff : ∀ a b : Fin 4, a ≠ b →
      ∫ x, (x a * x b) ∂μ = 0 := by
    intro a b hab
    have hcont : Continuous
        fun x : Fin 4 → ℝ => Function.update x a (-(x a)) :=
      Continuous.update continuous_id a (continuous_apply a).neg
    have hmeas : AEStronglyMeasurable (fun y : Fin 4 → ℝ => y a * y b)
        (Measure.map (fun x => Function.update x a (-(x a))) μ) :=
      ((continuous_apply a).mul (continuous_apply b)).aestronglyMeasurable
    have h1 : ∫ x, (x a * x b) ∂μ = ∫ x, (-(x a) * x b) ∂μ := by
      conv_lhs => rw [← hμ.map_flip a]
      rw [integral_map hcont.measurable.aemeasurable hmeas]
      exact integral_congr_ae (ae_of_all μ fun x => by
        show Function.update x a (-(x a)) a
            * Function.update x a (-(x a)) b = -(x a) * x b
        rw [Function.update_self,
          Function.update_of_ne (Ne.symm hab)])
    have h2 : ∫ x, (-(x a) * x b) ∂μ = -∫ x, (x a * x b) ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all μ fun x => neg_mul (x a) (x b))
    linarith
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have h4 : (4 : ℝ) * ∫ x, (x 0 * x 0) ∂μ = 1 := by
      calc (4 : ℝ) * ∫ x, (x 0 * x 0) ∂μ
          = ∑ k : Fin 4, ∫ x, (x 0 * x 0) ∂μ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            norm_num
        _ = ∑ k : Fin 4, ∫ x, (x k * x k) ∂μ :=
            Finset.sum_congr rfl fun k _ => hdiag 0 k
        _ = 1 := hsum
    have hdiag_i := hdiag i 0
    linarith
  · rw [if_neg h]
    exact hoff i j h

/-! ## §7 — The flow decomposition: the counting core of (B.4) (Lemmas B.5–B.6) -/

/-- **The double-counting core of identity (B.4).** If a flow `f`
on a finite edge set decomposes as a positive combination of paths,
`f(e) = ∑_γ w_γ · #{e ∈ γ}` (with multiplicity), then
`∑_e f(e) = ∑_γ w_γ · len(γ)`: total flow equals total weighted
path length. Zeng's (B.4) is this identity for the harmonic flow,
divided by the total current: `L_harm = ∑_e f(e) / I_tot`. Pure
finite-sum algebra, proved in full. -/
theorem flow_counting {α ι : Type} [Fintype α] [Fintype ι]
    (f : α → ℝ) (w : ι → ℝ) (cnt : ι → α → ℕ) (len : ι → ℝ)
    (hcnt : ∀ γ, ((∑ e, cnt γ e : ℕ) : ℝ) = len γ)
    (hf : ∀ e, f e = ∑ γ, w γ * (cnt γ e : ℝ)) :
    ∑ e, f e = ∑ γ, w γ * len γ := by
  calc ∑ e, f e = ∑ e, ∑ γ, w γ * (cnt γ e : ℝ) :=
        Finset.sum_congr rfl fun e _ => hf e
    _ = ∑ γ, ∑ e, w γ * (cnt γ e : ℝ) := Finset.sum_comm
    _ = ∑ γ, w γ * len γ := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, ← hcnt γ, Nat.cast_sum]

/-- A harmonic potential on a finite graph, in the form of
Lemma B.5: `V` harmonic off two boundary sets `S`, `T` (the sum of
potential drops over the neighbors vanishes). Zeng works with a
weighted graph and the conductance Laplacian; the form recorded
here is the unweighted counting content used downstream. -/
structure HarmonicPotential (α : Type) [Fintype α] where
  /-- The underlying finite simple graph. -/
  graph : SimpleGraph α
  /-- The potential `V`. -/
  V : α → ℝ
  /-- Source boundary set `S`. -/
  S : Finset α
  /-- Sink boundary set `T`. -/
  T : Finset α
  /-- Harmonicity off `S ∪ T`: `∑_{y ~ x} (V x - V y) = 0`. -/
  harmonic : ∀ x : α, x ∉ S → x ∉ T →
    ∑ y ∈ graph.neighborFinset x, (V x - V y) = 0

namespace HarmonicPotential

variable {α : Type} [Fintype α] (P : HarmonicPotential α)

/-- The harmonic flow of Lemma B.5: `f(x, y) = V(x) - V(y)` on
edges, `0` off edges. -/
def flow (x y : α) : ℝ :=
  if y ∈ P.graph.neighborFinset x then P.V x - P.V y else 0

/-- Off the boundary sets the total outflow vanishes — the
harmonicity of `V`, restated for the flow. -/
theorem flow_sum_eq_zero {x : α} (hxS : x ∉ P.S) (hxT : x ∉ P.T) :
    ∑ y, P.flow x y = 0 := by
  have hsub : ∀ y ∈ P.graph.neighborFinset x,
      P.flow x y = P.V x - P.V y :=
    fun y hy => if_pos hy
  calc ∑ y, P.flow x y
      = ∑ y ∈ P.graph.neighborFinset x, P.flow x y :=
        (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy =>
          (if_neg hy : P.flow x y = 0))).symm
    _ = ∑ y ∈ P.graph.neighborFinset x, (P.V x - P.V y) :=
        Finset.sum_congr rfl hsub
    _ = 0 := P.harmonic x hxS hxT

/-- The potential strictly decreases along positive-flow edges —
the shadow of Zeng's acyclicity of the descent relation `D`
(Lemma B.6): no directed cycle can carry positive flow, since `V`
strictly decreases around it. -/
theorem V_lt_of_flow_pos {x y : α} (h : 0 < P.flow x y) :
    P.V y < P.V x := by
  by_cases hy : y ∈ P.graph.neighborFinset x
  · have hfl : P.flow x y = P.V x - P.V y := if_pos hy
    linarith
  · have hfl : P.flow x y = 0 := if_neg hy
    linarith

end HarmonicPotential

/-! ## §8 — The inverse-moment bound (Lemma B.8) -/

/-- **Lemma B.8, the layer-cake core.** Let `μ` be a probability
measure, `F` a measurable real function, and suppose the small-ball
bound `μ {|F| < r} ≤ C r³` holds for all `r > 0` (Zeng's input from
Lemma B.2's local-limit clause, with `F = q̄_b` and `C` built from
`‖w‖₂`). Then the negative second moment is finite with the
explicit bound `∫⁻ |F|⁻² dμ ≤ 1 + 8C` (the integrand read in
`ℝ≥0∞`).

Proof (dyadic shells, the elementary form of Zeng's layer cake):
the small-ball bound at `r → 0` forces `μ {F = 0} = 0`. Off that
null set: where `|F| ≥ 1` the integrand is at most `1`; where
`0 < |F| < 1`, with `n + 1` the least integer such that
`(1/2)^(n+1) ≤ |F|`, minimality gives `|F| < (1/2)^n`, so the
shell set `A_n = {|F| < (1/2)^n}` covers the point and the
integrand is at most `4^(n+1)`. Integrating the shell bound
`∫ 4^(n+1) 1_{A_n} = 4^(n+1) μ(A_n) ≤ 4^(n+1) · C (1/2)^(3n)` and
summing the geometric series gives `4C · ∑ (1/2)^n = 8C`.

Zeng's sharp values — the supremum over weight vectors of
`‖w‖²₂ E|q̄|⁻²` is `2` at `J = 2`, `2` in the analytic `J → ∞`
evaluation, and `≤ 2.1` overall, the interior values being
numerical rather than proved even in Zeng — are registered as
gap G-19; what is proved here is the implication "small-ball
`r³` bound ⟹ explicit finite negative moment" itself. -/
theorem inverse_moment_bound {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ)
    (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hsmall : ∀ r : ℝ, 0 < r →
      μ {x | |F x| < r} ≤ ENNReal.ofReal (C * r ^ 3)) :
    ∫⁻ x, (ENNReal.ofReal |F x|)⁻¹ ^ 2 ∂μ
      ≤ 1 + ENNReal.ofReal (8 * C) := by
  set A : ℕ → Set X := fun n => {x | |F x| < (1 / 2) ^ n} with hA
  have hFabs : Measurable fun x : X => |F x| := by
    have h := hF.norm
    simpa only [Real.norm_eq_abs] using h
  have hAmeas : ∀ n, MeasurableSet (A n) :=
    fun n => measurableSet_lt hFabs measurable_const
  -- Step 1: the small-ball bound forces `μ {F = 0} = 0`.
  have hzero : μ {x | F x = 0} = 0 := by
    by_contra hne
    have hle : ∀ r : ℝ, 0 < r →
        μ {x | F x = 0} ≤ ENNReal.ofReal (C * r ^ 3) := by
      intro r hr
      refine le_trans (measure_mono ?_) (hsmall r hr)
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [hx, abs_zero]
      exact hr
    set m := μ {x | F x = 0} with hm
    have hmfin : m ≠ ∞ := measure_ne_top μ _
    have hmtoReal : 0 < m.toReal := ENNReal.toReal_pos hne hmfin
    obtain ⟨r, hr0, hrC⟩ : ∃ r : ℝ, 0 < r ∧ C * r ^ 3 < m.toReal := by
      refine ⟨min (1 / 2) (m.toReal / (2 * (C + 1))), ?_, ?_⟩
      · exact lt_min (by norm_num)
          (div_pos hmtoReal (by linarith))
      · set r₀ := min (1 / 2) (m.toReal / (2 * (C + 1))) with hr₀
        have hr1 : r₀ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        have hrnn : 0 ≤ r₀ :=
          le_of_lt (lt_min (by norm_num)
            (div_pos hmtoReal (by linarith)))
        have h3 : r₀ ^ 3 ≤ r₀ := by
          have h := pow_le_pow_of_le_one hrnn hr1
            (show (1 : ℕ) ≤ 3 by norm_num)
          rwa [pow_one] at h
        have hC1 : C * r₀ ^ 3 ≤ (C + 1) * r₀ :=
          le_trans (mul_le_mul_of_nonneg_left h3 hC)
            (mul_le_mul_of_nonneg_right (by linarith) hrnn)
        have hlast : (C + 1) * r₀ ≤ m.toReal / 2 := by
          refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
            (by linarith : (0 : ℝ) ≤ C + 1)) ?_
          have hC1ne : (C + 1) ≠ 0 := ne_of_gt (by linarith)
          field_simp
          linarith [hmtoReal]
        linarith
    have hlt : ENNReal.ofReal (C * r ^ 3) < m := by
      rw [← ENNReal.ofReal_toReal hmfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hmtoReal).mpr hrC
    exact absurd (hle r hr0) (not_le_of_gt hlt)
  -- Step 2: the pointwise shell bound, almost everywhere.
  have hpt : ∀ᵐ x ∂μ, (ENNReal.ofReal |F x|)⁻¹ ^ 2
      ≤ 1 + ∑' n, (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x := by
    have hne : ∀ᵐ x ∂μ, F x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp hzero
    filter_upwards [hne] with x hFx
    by_cases h1 : (1 : ℝ) ≤ |F x|
    · have hinv : (ENNReal.ofReal |F x|)⁻¹ ≤ 1 := by
        rw [← inv_one]
        apply ENNReal.inv_le_inv.mpr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      calc (ENNReal.ofReal |F x|)⁻¹ ^ 2 ≤ (1 : ℝ≥0∞) ^ 2 :=
            pow_le_pow_left₀ zero_le hinv 2
        _ = 1 := one_pow 2
        _ ≤ 1 + ∑' n, (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x :=
            le_add_of_nonneg_right zero_le
    · have hlt1 : |F x| < 1 := not_le.mp h1
      have hFx0 : 0 < |F x| := abs_pos.mpr hFx
      obtain ⟨m, hm⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ |F x| := by
        have hlim : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
            Filter.atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num)
        obtain ⟨m, hm⟩ :=
          (hlim.eventually (eventually_lt_nhds hFx0)).exists
        exact ⟨m, hm.le⟩
      classical
      have hex : ∃ m, (1 / 2 : ℝ) ^ m ≤ |F x| := ⟨m, hm⟩
      set m₀ := Nat.find hex with hm₀def
      have hm₀ : (1 / 2 : ℝ) ^ m₀ ≤ |F x| := Nat.find_spec hex
      have hm₀pos : 1 ≤ m₀ := by
        by_contra hcon
        have hz : m₀ = 0 := by omega
        rw [hz, pow_zero] at hm₀
        linarith
      obtain ⟨n, hn⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
      have hmem : x ∈ A n := by
        have hmin : ¬ (1 / 2 : ℝ) ^ n ≤ |F x| :=
          Nat.find_min hex (by omega)
        show |F x| < (1 / 2 : ℝ) ^ n
        exact not_le.mp hmin
      have hg : (ENNReal.ofReal |F x|)⁻¹ ^ 2
          ≤ (4 : ℝ≥0∞) ^ (n + 1) := by
        have hle : ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
            ≤ ENNReal.ofReal |F x| := by
          apply ENNReal.ofReal_le_ofReal
          rwa [hn] at hm₀
        have hinv : (ENNReal.ofReal |F x|)⁻¹
            ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))⁻¹ :=
          ENNReal.inv_le_inv.mpr hle
        have hval : (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))⁻¹ ^ 2
            = (4 : ℝ≥0∞) ^ (n + 1) := by
          have e1 : ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = 2 ^ (n + 1) := by
            rw [← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
          have e2 : (2 ^ (n + 1)) ^ 2 = (4 : ℝ) ^ (n + 1) := by
            calc (2 ^ (n + 1)) ^ 2 = 2 ^ ((n + 1) * 2) :=
                  (pow_mul (2 : ℝ) (n + 1) 2).symm
              _ = 2 ^ (2 * (n + 1)) := by
                  rw [show (n + 1) * 2 = 2 * (n + 1) by ring]
              _ = (2 ^ 2) ^ (n + 1) := (pow_mul (2 : ℝ) 2 (n + 1))
              _ = 4 ^ (n + 1) := by norm_num
          rw [← ENNReal.ofReal_inv_of_pos
            (by positivity : (0 : ℝ) < (1 / 2) ^ (n + 1)),
            ← ENNReal.ofReal_pow
              (by positivity : (0 : ℝ) ≤ ((1 / 2) ^ (n + 1))⁻¹) 2,
            e1, e2, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)
              (n + 1), ENNReal.ofReal_ofNat]
        calc (ENNReal.ofReal |F x|)⁻¹ ^ 2
            ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))⁻¹ ^ 2 :=
              pow_le_pow_left₀ zero_le hinv 2
          _ = (4 : ℝ≥0∞) ^ (n + 1) := hval
      have hterm : (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x
          = (4 : ℝ≥0∞) ^ (n + 1) := by
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      calc (ENNReal.ofReal |F x|)⁻¹ ^ 2 ≤ (4 : ℝ≥0∞) ^ (n + 1) := hg
        _ = (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x := hterm.symm
        _ ≤ ∑' k, (4 : ℝ≥0∞) ^ (k + 1) * (A k).indicator 1 x :=
            ENNReal.le_tsum n
        _ ≤ 1 + ∑' k, (4 : ℝ≥0∞) ^ (k + 1) * (A k).indicator 1 x :=
            le_add_of_nonneg_left zero_le
  -- Step 3: integrate the shell bound.
  have hterm_meas : ∀ n, Measurable
      fun x => (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x :=
    fun n => measurable_const.mul (measurable_one.indicator (hAmeas n))
  have hterm_int : ∀ n, ∫⁻ x, (4 : ℝ≥0∞) ^ (n + 1)
        * (A n).indicator 1 x ∂μ
      ≤ ENNReal.ofReal (4 * C * (1 / 2) ^ n) := by
    intro n
    have hreal : (4 : ℝ) ^ (n + 1) * (C * ((1 / 2) ^ n) ^ 3)
        = 4 * C * (1 / 2) ^ n := by
      have e1 : ((1 / 2 : ℝ) ^ n) ^ 3 = (1 / 8) ^ n := by
        rw [← pow_mul, show n * 3 = 3 * n by ring, pow_mul]
        norm_num
      have e2 : (1 / 2 : ℝ) ^ n = 4 ^ n * (1 / 8) ^ n := by
        rw [← mul_pow]
        norm_num
      rw [e1, e2, pow_succ]
      ring
    calc ∫⁻ x, (4 : ℝ≥0∞) ^ (n + 1) * (A n).indicator 1 x ∂μ
        = (4 : ℝ≥0∞) ^ (n + 1) * ∫⁻ x, (A n).indicator 1 x ∂μ :=
          lintegral_const_mul _ (measurable_one.indicator (hAmeas n))
      _ = (4 : ℝ≥0∞) ^ (n + 1) * μ (A n) := by
          rw [lintegral_indicator_one (hAmeas n)]
      _ ≤ (4 : ℝ≥0∞) ^ (n + 1)
            * ENNReal.ofReal (C * ((1 / 2) ^ n) ^ 3) :=
          by
            gcongr
            exact hsmall ((1 / 2) ^ n) (by positivity)
      _ = ENNReal.ofReal (4 * C * (1 / 2) ^ n) := by
          rw [← ENNReal.ofReal_ofNat (n := 4),
            ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4) (n + 1),
            ← ENNReal.ofReal_mul
              (by positivity : (0 : ℝ) ≤ 4 ^ (n + 1)), hreal]
  have hsumm : Summable fun n : ℕ => 4 * C * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
      (4 * C)
  have htsum : ∑' n : ℕ, 4 * C * (1 / 2 : ℝ) ^ n = 8 * C := by
    rw [tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    field_simp
    ring
  calc ∫⁻ x, (ENNReal.ofReal |F x|)⁻¹ ^ 2 ∂μ
      ≤ ∫⁻ x, (1 + ∑' n, (4 : ℝ≥0∞) ^ (n + 1)
          * (A n).indicator 1 x) ∂μ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ x, (1 : ℝ≥0∞) ∂μ + ∫⁻ x, (∑' n, (4 : ℝ≥0∞) ^ (n + 1)
          * (A n).indicator 1 x) ∂μ :=
        lintegral_add_left measurable_const _
    _ = 1 + ∑' n, ∫⁻ x, (4 : ℝ≥0∞) ^ (n + 1)
          * (A n).indicator 1 x ∂μ := by
        rw [lintegral_one, measure_univ,
          lintegral_tsum (fun n => (hterm_meas n).aemeasurable)]
    _ ≤ 1 + ∑' n, ENNReal.ofReal (4 * C * (1 / 2) ^ n) :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum hterm_int)
    _ = 1 + ENNReal.ofReal (8 * C) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (mul_nonneg (by norm_num) hC)
            (pow_nonneg (by norm_num) n)) hsumm, htsum]

/-! ## §9 — The feasibility window (Corollary B.11) -/

/-- **Corollary B.11, the `κ*` computation**: with `B*` supplied by
Lemma B.7's bound, `B* = C² c₄ / (8 μ_harm)`, the schedule constant
`κ* = (2 b₀ cK B*)⁻¹` equals `4 μ_harm / (b₀ cK C² c₄)`. Pure
algebra in positive reals. -/
theorem kappaStar_eq {b0 cK C c4 μ : ℝ} (hb0 : 0 < b0) (hcK : 0 < cK)
    (hC : 0 < C) (hc4 : 0 < c4) (hμ : 0 < μ) :
    (2 * b0 * cK * (C ^ 2 * c4 / (8 * μ)))⁻¹
      = 4 * μ / (b0 * cK * C ^ 2 * c4) := by
  have hb0' : b0 ≠ 0 := hb0.ne'
  have hcK' : cK ≠ 0 := hcK.ne'
  have hC' : C ≠ 0 := hC.ne'
  have hc4' : c4 ≠ 0 := hc4.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  field_simp
  ring

/-- **Corollary B.11, the window**: `κ* ≥ 2` is equivalent to
`C² ≤ 2 μ_harm / (b₀ cK c₄)`. With Zeng's recorded one-loop
normalization `2/b₀ = 48π²/11 ≈ 43.07` and `cK = 1`, the right
side is `C² ≤ 43.07 μ_harm / c₄` — his window
`2 ≤ C ≤ √(43.07 μ_harm / c₄)`. -/
theorem kappaStar_ge_two_iff {b0 cK C c4 μ : ℝ} (hb0 : 0 < b0)
    (hcK : 0 < cK) (hC : 0 < C) (hc4 : 0 < c4) (hμ : 0 < μ) :
    2 ≤ (2 * b0 * cK * (C ^ 2 * c4 / (8 * μ)))⁻¹
      ↔ C ^ 2 ≤ 2 * μ / (b0 * cK * c4) := by
  rw [kappaStar_eq hb0 hcK hC hc4 hμ]
  constructor
  · intro h
    rw [le_div_iff₀ (show (0 : ℝ) < b0 * cK * C ^ 2 * c4 by
      positivity)] at h
    rw [le_div_iff₀ (show (0 : ℝ) < b0 * cK * c4 by positivity)]
    nlinarith [h]
  · intro h
    rw [le_div_iff₀ (show (0 : ℝ) < b0 * cK * c4 by positivity)]
      at h
    rw [le_div_iff₀ (show (0 : ℝ) < b0 * cK * C ^ 2 * c4 by
      positivity)]
    nlinarith [h]

/-- **Corollary B.11, feasibility**: a constant `C ≥ 2` with
`κ* ≥ 2` exists if and only if `2 b₀ cK c₄ ≤ μ_harm` (the witness
is `C = 2`). With `2/b₀ ≈ 43.07` and `cK = 1` this is Zeng's
nonemptiness criterion `μ_harm ≥ 4 c₄ / 43.07`, i.e. `μ_harm ≥
0.1857` at his recorded `c₄ = 2`. -/
theorem feasibility_window {b0 cK c4 μ : ℝ} (hb0 : 0 < b0)
    (hcK : 0 < cK) (hc4 : 0 < c4) (hμ : 0 < μ) :
    (∃ C : ℝ, 2 ≤ C
      ∧ 2 ≤ (2 * b0 * cK * (C ^ 2 * c4 / (8 * μ)))⁻¹)
      ↔ 2 * b0 * cK * c4 ≤ μ := by
  constructor
  · rintro ⟨C, hC2, hκ⟩
    have hC : 0 < C := by linarith
    rw [kappaStar_ge_two_iff hb0 hcK hC hc4 hμ,
      le_div_iff₀ (show (0 : ℝ) < b0 * cK * c4 by positivity)] at hκ
    have h4 : (4 : ℝ) * (b0 * cK * c4) ≤ C ^ 2 * (b0 * cK * c4) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hC2, hC])
        (mul_pos (mul_pos hb0 hcK) hc4).le
    nlinarith [hκ, h4]
  · intro hμ2
    refine ⟨2, le_rfl, ?_⟩
    rw [kappaStar_ge_two_iff hb0 hcK (by norm_num) hc4 hμ,
      le_div_iff₀ (show (0 : ℝ) < b0 * cK * c4 by positivity)]
    have e : (2 : ℝ) ^ 2 * (b0 * cK * c4) = 2 * (2 * b0 * cK * c4) := by
      ring
    rw [e]
    linarith

/-- Corollary B.11 read off the schedule: if `B*` is the value
Lemma B.7's bound supplies for the schedule `S`, then
`κ* = 4 μ_harm / (b₀ cK C² c₄)`. -/
theorem TunnelingSchedule.κstar_eq_of_Bstar_eq (S : TunnelingSchedule)
    {C c4 μ : ℝ} (hC : 0 < C) (hc4 : 0 < c4) (hμ : 0 < μ)
    (hB : S.Bstar = C ^ 2 * c4 / (8 * μ)) :
    S.κstar = 4 * μ / (S.b0 * S.cK * C ^ 2 * c4) := by
  rw [κstar, hB]
  exact kappaStar_eq S.b0_pos S.cK_pos hC hc4 hμ

end YangMills

end
