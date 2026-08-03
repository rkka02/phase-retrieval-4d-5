/-
Review-facing kernel dependency inventory.

Run with:
  lake env lean AxiomAudit.lean

The classification is a conditional formalization over exactly two custom
assumptions documented in AXIOMS.md, both classical literature packages
(`ax_odd_catalan_real_section`, `ax_parity_kernel`).  Both former
project-internal inputs have been discharged: `ax_escape_extraction`
(analytic, v1.1) is now the theorem `escape_extraction`
(ExtractionLimit.lean, Campaign A), and `ax_strong_completion` (geometric)
is now the theorem `strong_completion` (StrongCompletion.lean, Campaign B).
The entire even-dimensional existence pipeline is axiom-free end to end.
The arithmetic and elementary modules below must have no custom-axiom
dependency.
-/
import PhaseRetrieval

#print axioms PhaseRetrieval.classification
#print axioms PhaseRetrieval.separator_existence
#print axioms PhaseRetrieval.propagation
#print axioms PhaseRetrieval.even_escape_eventually
#print axioms PhaseRetrieval.even_escape_separator
#print axioms PhaseRetrieval.escape_extraction
#print axioms PhaseRetrieval.strong_completion
#print axioms PhaseRetrieval.line_bpf
#print axioms PhaseRetrieval.plucker_decompose
#print axioms PhaseRetrieval.escape_algebraic
#print axioms PhaseRetrieval.natDegree_wronskian_le
#print axioms PhaseRetrieval.two_le_rootMultiplicity_of_nonneg

#print axioms PhaseRetrieval.thetaTop_not_integral
#print axioms PhaseRetrieval.thetaTop_binomial_collapse
#print axioms PhaseRetrieval.thetaTop_integral_iff_not_pow_two
#print axioms PhaseRetrieval.thetaTop_integral_iff_binaryDigitSum_two_le
#print axioms PhaseRetrieval.thetaCoeff_truncated_integral_iff_not_pow_two
#print axioms PhaseRetrieval.thetaCoeff_truncated_integral_iff_binaryDigitSum_two_le
#print axioms PhaseRetrieval.catalan_two_adic_valuation
#print axioms PhaseRetrieval.detDegree_two_adic_valuation
#print axioms PhaseRetrieval.thetaKClass_not_integral

#print axioms PhaseRetrieval.zeroFlip
#print axioms PhaseRetrieval.deltaC_eq_zero_forall_dependent
#print axioms PhaseRetrieval.frameFromSeparator
#print axioms PhaseRetrieval.doubling
