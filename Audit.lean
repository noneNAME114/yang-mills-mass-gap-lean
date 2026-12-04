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

-- Brick 3 (counterexample layer): Propositions 10.5 and 10.7 —
-- the registered input package does not imply a gap.
#print axioms YangMills.gffAtom_pos
#print axioms YangMills.gffAtom_eq
#print axioms YangMills.gffWeight_eq
#print axioms YangMills.gffWeight_pos
#print axioms YangMills.gffMeasure_apply
#print axioms YangMills.gffMeasure_univ
#print axioms YangMills.gffMeasure_Iio_zero
#print axioms YangMills.gffMeasure_singleton_zero
#print axioms YangMills.gffMeasure_Ioo_pos
#print axioms YangMills.gffData_specMeasure_vacuum
#print axioms YangMills.not_spectralSupportGap_gffData
#print axioms YangMills.exists_limitSpectralData_no_gap
#print axioms YangMills.not_uniformRateClustering_gffData
#print axioms YangMills.gffAtom_summable
#print axioms YangMills.gffAtom_le_half
#print axioms YangMills.gffCorr_summable
#print axioms YangMills.laplaceTail_smul
#print axioms YangMills.laplaceTail_gffMeasure
#print axioms YangMills.gffData_corr
#print axioms YangMills.gffCorr_tendsto_zero
#print axioms YangMills.gffData_corr_tendsto_zero
#print axioms YangMills.gffDataUV_hypotheses_of_support
#print axioms YangMills.not_spectralSupportGap_gffDataUV
#print axioms YangMills.exists_atom_sandwich
#print axioms YangMills.gffCorr_lower_bound
-- Brick 4 (Part II conditional layer, Gap/PartII.lean)
#print axioms YangMills.TunnelingSchedule.A_pos
#print axioms YangMills.TunnelingSchedule.κstar_pos
#print axioms YangMills.TunnelingSchedule.cK_mul_κ_mul_Bstar
#print axioms YangMills.TunnelingSchedule.matching_identity
#print axioms YangMills.TunnelingSchedule.mesh_pos
#print axioms YangMills.TunnelingSchedule.mesh_le_one
#print axioms YangMills.TunnelingSchedule.κ_mesh_pos
#print axioms YangMills.HypothesisTUN.prefactorLo_pos
#print axioms YangMills.HypothesisTUN.prefactor_bounds
#print axioms YangMills.TunnelingRateData.err_factor_ge
#print axioms YangMills.TunnelingRateData.rate_fine
#print axioms YangMills.TunnelingRateData.rate_uniform
#print axioms YangMills.theorem_14_1
#print axioms YangMills.CohAssemblyData.toCOH
#print axioms YangMills.det_matQ
#print axioms YangMills.matQ_conjTranspose_mul
#print axioms YangMills.det_matQ_blockSum
#print axioms YangMills.matQ_blockSum_conjTranspose_mul
#print axioms YangMills.haar_mean_zero
#print axioms YangMills.haar_second_moments
#print axioms YangMills.flow_counting
#print axioms YangMills.HarmonicPotential.flow_sum_eq_zero
#print axioms YangMills.HarmonicPotential.V_lt_of_flow_pos
#print axioms YangMills.inverse_moment_bound
#print axioms YangMills.kappaStar_eq
#print axioms YangMills.kappaStar_ge_two_iff
#print axioms YangMills.feasibility_window
#print axioms YangMills.TunnelingSchedule.κstar_eq_of_Bstar_eq
