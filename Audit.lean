import Gap

-- Axiom audit for every proved declaration of the reference statements.
-- Expected output for each: depends only on
-- [propext, Classical.choice, Quot.sound] (or a subset).
-- Run with: lake env lean Audit.lean
#print axioms YangMills.MassGapPVMWith.toMassGapPVM
#print axioms YangMills.UniformTransferGapWith.toUniformTransferGap
#print axioms YangMills.UniformRateMGWith.toUniformRateMG
