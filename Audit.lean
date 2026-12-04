import Gap

-- Axiom audit for every proved declaration of the reference statements.
-- Expected output for each: depends only on
-- [propext, Classical.choice, Quot.sound] (or a subset).
-- Run with: lake env lean Audit.lean
#print axioms YangMills.MassGapPVMWith.toMassGapPVM
#print axioms YangMills.UniformTransferGapWith.toUniformTransferGap
#print axioms YangMills.UniformRateMGWith.toUniformRateMG
-- Brick 1 (bridge layer I): Lemma 10.1 toolkit and Proposition 10.19.
#print axioms YangMills.laplaceTail_le_exp_mul
#print axioms YangMills.lintegral_Ici_exp_le_exp_mul
#print axioms YangMills.eq_zero_of_laplaceTail_le_of_lt
#print axioms YangMills.eq_zero_of_laplaceTail_le
#print axioms YangMills.laplace_support_iff
#print axioms YangMills.spectralSupportGap_iff_uniformRateClustering
#print axioms YangMills.LimitSpectralData.corr_le_of_spectralSupportGap
#print axioms YangMills.UniformSpectralGapWith.toUniformTransferGapWith
-- Brick 2 (bridge layer II): Theorem 10.17, the PVM junction, and the
-- Proposition 10.26(1) conditional architecture.
#print axioms YangMills.VolumeSpectralApproximation.spectralSupportGap
#print axioms YangMills.VolumeSpectralApproximation.uniformRateClustering
#print axioms YangMills.VolumeSpectralApproximation.approxSupportGap_of_laplaceRate
#print axioms YangMills.VolumeSpectralApproximation.spectralSupportGap_of_laplaceRate
#print axioms YangMills.EnergyMomentumMeasure.projection_eq_zero_of_diagonal_eq_zero
#print axioms YangMills.PVMSpectralJunction.spectralSupportGap_iff_massGapPVMWith
#print axioms YangMills.GapTransportData.uniformSpectralGapWith_of_transport
#print axioms YangMills.GapTransportData.uniformTransferGapWith_of_MG
