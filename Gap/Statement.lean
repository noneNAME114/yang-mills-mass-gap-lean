import ChallengeSpec

/-! # Mass-gap reference statements for the OpenAI Yang–Mills construction

This file freezes, as Comparator-style reference statements, the three faces
of the mass-gap predicate for the Yang–Mills construction of
`yang-mills-group/OpenAI-YM-20261028` (existence endorsed by the Gross panel,
2026-11-10). The statements are the certification boundary of the mass-gap
question for that construction: they record what a mass gap *would say*,
in machine-checkable form. Nothing in this file proves a mass gap, and no
equivalence between the three faces is asserted here (face equivalences are
later bricks; the PVM ⟺ spectral equivalence needs Stone/SNAG, which
Mathlib does not have — see the stage-0 survey, §3).

Paper prototypes: Zeng Chunping, "Conditional mass gap for the OpenAI
Yang–Mills construction" (2026-11-17):

* Definition 1.2 — the theory has a mass gap `Δ > 0` iff
  `σ(H) ⊆ {0} ∪ [Δ, ∞)` for the reconstructed Hamiltonian `H ≥ 0`.
* Theorem 10.17, hypothesis (MG2′′) — the volume-uniform transfer-matrix
  condition `‖T_{N,p}|_{Ω^⊥}‖ ≤ e^{-a_N ε₀}` for all `N, p`.
* Proposition 10.26 — the single remaining predicate (MG): a volume- and
  label-uniform exponential clustering rate for the fixed-volume
  correlations `S_p`.

The vendored public layer (`PublicTheory` / `PublicWilson` /
`ChallengeSpec`, see `PROVENANCE.md`) contains **no** gap predicate and,
at the public level, no Hamiltonian and no transfer operator. Face 1 is
therefore stated directly against the public layer's projection-valued
energy–momentum measure; faces 2 and 3 are stated against the minimal
abstract interfaces below, with the missing concrete objects registered
in `PROGRESS.md`. -/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set Function
open scoped Topology InnerProductSpace

/-! ## Face 1 — the projection-valued-measure (PVM) face

Zeng Definition 1.2, written with the public layer's
`EnergyMomentumMeasure.projection` (survey §2, item 1): positive energy
(`W0.positiveEnergy`: the projection vanishes outside the forward cone)
plus vacuum uniqueness (`W0.uniqueVacuum`: the zero-energy space is the
vacuum line) reduce `σ(H) ⊆ {0} ∪ [Δ, ∞)` to the vanishing of the
projection of the open energy slab `0 < p⁰ < Δ`. -/

/-- PVM face of the mass gap, with the gap width `Δ` explicit:
the energy–momentum projection of the slab `0 < p⁰ < Δ` is zero.
Read together with `WightmanTheory.W0` (positive energy, unique vacuum).
Source: Zeng, Definition 1.2; survey §2(1). -/
def MassGapPVMWith {H : HilbertSpace} {Labels : FieldLabels}
    (theory : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ theory.energyMomentum.projection
    {p : Spacetime | 0 < time p ∧ time p < Δ} = 0

/-- PVM face of the mass gap: some `Δ > 0` has vanishing slab projection.
Source: Zeng, Definition 1.2. -/
def MassGapPVM {H : HilbertSpace} {Labels : FieldLabels}
    (theory : WightmanTheory H Labels) : Prop :=
  ∃ Δ : ℝ, MassGapPVMWith theory Δ

/-- An explicit width witnesses the existential face. -/
theorem MassGapPVMWith.toMassGapPVM {H : HilbertSpace} {Labels : FieldLabels}
    {theory : WightmanTheory H Labels} {Δ : ℝ}
    (h : MassGapPVMWith theory Δ) : MassGapPVM theory :=
  ⟨Δ, h⟩

/-! ## Face 2 — the transfer-matrix face (MG2′′)

Zeng's Theorem 10.17 takes as hypothesis
`(MG2′′) ∃ ε₀ > 0 : μ^ψ_{N,p}(0, ε₀) = 0 for all p and all ψ ⊥ Ω`,
equivalently `‖T_{N,p}|_{Ω^⊥}‖ ≤ e^{-a_N ε₀}` for all `N, p`, where
`T_{N,p}` is the reflection-positive transfer operator of the
finite-volume Gibbs measure and `a_N` is the lattice mesh
(`WilsonFamily.mesh`). By Theorem 10.17, (MG2′′) implies
`σ(H) ⊆ {0} ∪ [ε₀, ∞)` for every infinite-volume subsequential limit,
with the same `ε₀`.

The public layer exports no transfer operator (the OS semigroup objects
live in the submission's internal files, which this project does not
vendor), so the face is stated against the minimal interface
`TransferSystem`: a family of finite-volume Hilbert spaces with a
distinguished unit vacuum fixed by the transfer operator — the data
Zeng's clause (B-a) of Proposition 10.26(1) presupposes. Only the
operator-norm form is stated here; the spectral-measure form
`μ^ψ_{N,p}(0, ε₀) = 0` awaits a projection-valued-measure interface
(registered in `PROGRESS.md`). -/

/-- Abstract finite-volume transfer data over a Wilson family:
for each mesh index `N` and volume index `p`, a Hilbert space, a unit
vacuum, and a transfer operator fixing the vacuum. Interface for the
submission's internal OS transfer operators, which the public layer
does not export. -/
structure TransferSystem {g : GaugeGroup} (C : WilsonFamily g) where
  /-- Finite-volume OS Hilbert space at `(N, p)`. -/
  space : ℕ → ℕ → HilbertSpace
  /-- Finite-volume vacuum `Ω_{N,p}`. -/
  vacuum : ∀ N p, (space N p).carrier
  /-- The vacuum is a unit vector. -/
  vacuumNorm : ∀ N p, ‖vacuum N p‖ = 1
  /-- Transfer operator `T_{N,p}` (one time step of size `C.mesh N`). -/
  transfer : ∀ N p, (space N p).Operator
  /-- The transfer operator fixes the vacuum (Zeng, clause (B-a)). -/
  vacuumInvariant : ∀ N p, transfer N p (vacuum N p) = vacuum N p

/-- (MG2′′) with the uniform rate `ε₀` explicit: every vector orthogonal
to the vacuum is contracted by `T_{N,p}` by at least `e^{-a_N ε₀}`,
uniformly in `N` and `p`. Source: Zeng, Theorem 10.17 (hypothesis);
Proposition 10.26(1), clause (B-a). -/
def UniformTransferGapWith {g : GaugeGroup} {C : WilsonFamily g}
    (T : TransferSystem C) (ε₀ : ℝ) : Prop :=
  0 < ε₀ ∧ ∀ N p (ψ : (T.space N p).carrier),
    inner ℂ (T.vacuum N p) ψ = 0 →
      ‖T.transfer N p ψ‖ ≤ Real.exp (-(C.mesh N * ε₀)) * ‖ψ‖

/-- (MG2′′): some volume-uniform rate `ε₀ > 0` bounds every
finite-volume transfer operator on `Ω^⊥`. Source: Zeng, Theorem 10.17. -/
def UniformTransferGap {g : GaugeGroup} {C : WilsonFamily g}
    (T : TransferSystem C) : Prop :=
  ∃ ε₀ : ℝ, UniformTransferGapWith T ε₀

/-- An explicit rate witnesses the existential face. -/
theorem UniformTransferGapWith.toUniformTransferGap
    {g : GaugeGroup} {C : WilsonFamily g} {T : TransferSystem C} {ε₀ : ℝ}
    (h : UniformTransferGapWith T ε₀) : UniformTransferGap T :=
  ⟨ε₀, h⟩

/-! ## Face 3 — the uniform-rate clustering face (MG)

Zeng's Proposition 10.26 compresses the whole mass-gap question for this
construction into the single predicate

`(MG) ∃ ε₀ > 0 : ∀ A ∃ C_A < ∞ : sup_p |S_p(A* A_s) − |S_p(A)|²| ≤ C_A e^{-ε₀ s}`  `(s ≥ 0)`,

where `S_p` is the fixed-volume (continuum, pre-volume-limit) correlation
functional, `A` ranges over registered label words, `A*` is the adjoint
word and `A_s` the time translate by `s`. The rate `ε₀` is uniform over
all volumes `p` and all words `A`; dropping either uniformity invalidates
the conclusion (Proposition 10.26(4)).

The public layer does not export `S_p` as an object (`WilsonFamily.Converges`
quantifies the fixed-volume limit `row p` existentially, and
`Hierarchy.correlation` is the post-volume-limit functional), so the face
is stated against the minimal interface `VolumeCorrelations`. -/

/-- Abstract fixed-volume correlation data: a type of label words with
concatenation, an adjoint-word operation, time translation, and the
fixed-volume correlation functional `corr p = S_p`. Interface for the
construction's fixed-volume correlations, which the public layer does
not export as an object. -/
structure VolumeCorrelations (Labels : FieldLabels) where
  /-- Registered label words. -/
  Word : Type
  /-- Word concatenation `A B`. -/
  append : Word → Word → Word
  /-- Adjoint word `A*`. -/
  adjointWord : Word → Word
  /-- Time translation `A ↦ A_s`. -/
  timeTranslate : ℝ → Word → Word
  /-- Fixed-volume correlation `S_p`. -/
  corr : ℕ → Word → ℂ

/-- (MG) with the uniform rate `ε₀` explicit: for every word `A` there
is a constant `C_A` (which may depend on `A`, but not on `p` or `s`)
with `|S_p(A* A_s) − |S_p(A)|²| ≤ C_A e^{-ε₀ s}` for all `s ≥ 0` and
all volumes `p`. Source: Zeng, Proposition 10.26. -/
def UniformRateMGWith {Labels : FieldLabels}
    (S : VolumeCorrelations Labels) (ε₀ : ℝ) : Prop :=
  0 < ε₀ ∧ ∀ A : S.Word, ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, 0 ≤ s → ∀ p : ℕ,
      ‖S.corr p (S.append (S.adjointWord A) (S.timeTranslate s A))
        - ((‖S.corr p A‖ ^ 2 : ℝ) : ℂ)‖ ≤ C * Real.exp (-ε₀ * s)

/-- (MG): some rate `ε₀ > 0`, uniform over volumes and label words,
controls the fixed-volume clustering of every word.
Source: Zeng, Proposition 10.26. -/
def UniformRateMG {Labels : FieldLabels}
    (S : VolumeCorrelations Labels) : Prop :=
  ∃ ε₀ : ℝ, UniformRateMGWith S ε₀

/-- An explicit rate witnesses the existential face. -/
theorem UniformRateMGWith.toUniformRateMG {Labels : FieldLabels}
    {S : VolumeCorrelations Labels} {ε₀ : ℝ}
    (h : UniformRateMGWith S ε₀) : UniformRateMG S :=
  ⟨ε₀, h⟩

end YangMills

end
