import Gap

-- Axiom audit for every proved declaration of the reference statements.
-- Expected output for each: depends only on
-- [propext, Classical.choice, Quot.sound] (or a subset).
-- Run with: lake env lean Audit.lean
#print axioms YangMills.MassGapPVMWith.toMassGapPVM
#print axioms YangMills.UniformTransferGapWith.toUniformTransferGap
#print axioms YangMills.UniformRateMGWith.toUniformRateMG
-- Brick 1 (bridge layer I): Lemma 10.1 toolkit and Proposition 10.19.
#print axioms laplaceTail_le_exp_mul
#print axioms lintegral_Ici_exp_le_exp_mul
#print axioms eq_zero_of_laplaceTail_le_of_lt
#print axioms eq_zero_of_laplaceTail_le
#print axioms laplace_support_iff
#print axioms YangMills.spectralSupportGap_iff_uniformRateClustering
#print axioms YangMills.LimitSpectralData.corr_le_of_spectralSupportGap
#print axioms YangMills.UniformSpectralGapWith.toUniformTransferGapWith
