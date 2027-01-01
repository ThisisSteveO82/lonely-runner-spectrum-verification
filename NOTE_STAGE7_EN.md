# Lean verification: Stage 7 (1 January 2027)

We formalized the analytic and algebraic reduction of the 2/19
two-plane gap to two explicit inputs, LowNineCore and CorePairRigidity.
LowNineCore is the lower-dimensional gap for distinct positive lists of
at most nine speeds, in scaled form. CorePairRigidity is a finite
structural assertion about compatible signed consecutive-nine-core pairs.
Neither premise is proved in Lean by this stage.

A critical scope correction: Stage 5/6 used a stronger gap premise
for all off-family tuples. The archived manuscript's geometric argument
also requires near-tightness. CorrectedGap.lean contains a kernel-checked
counterexample to the broader statement: (2,4,6,8,10,12,14,16,18,1)
has an independent centered plane at modulus 2 with no 2/19 witness
because its nine core coordinates are proportional to 1,...,9.
The tuple does attain 1/10 (rational time 11/20), so it is outside the
proper near-tight domain. NearGap10 states the weaker correct hypothesis;
NearGapNative.lean verifies that the classification only needs this.

The general analytic reduction constructs two independent coalescence
lines with no zero coordinates using extreme and next-distinct ratios,
rather than angular cyclic ordering. PlaneCore.lean deduplicates
absolute entries and transports witnesses. PlanePairReduction.lean
normalizes the lines, proves the change-of-basis and determinant
compatibility tests, transports the proportional core back to an
integer product direction, and obtains the contradiction with
near-tightness outside the family. The final analytic theorem is
near_gap_from_core_pair. The main conditional result is
p17_or_p19_classification_core_pair_native (PlaneClassificationNative.lean),
using the unchanged Stage 6 modular certificates and sieve.

Both earlier C++ signed-pair searches were freshly compiled and rerun:
41,803,776,000 formal pairs counted by pruned subtree sizes,
41,803,775,838 excluded, 162 product pairs, zero other pairs. These
are internally reproduced computational results, not yet
Lean-verified completeness or external peer review. The next step is
formal certification of symmetry normalization and exhaustive pruning
for CorePairRigidity. The other 39 ten-speed covering prime trees,
global cover, and complete nine-speed formal verification remain open.

Lean 4.19.0/Mathlib v4.19.0. The analytic reduction is kernel-checked
using standard Lean axioms; the concrete modular certificates and
dependent classifiers retain the native_decide trust dependency
Lean.ofReduceBool. Neither unproved premise is an added Lean axiom:
both are explicit theorem arguments. See README_DE.md, plane_census/,
verification_stage7/, and reproduce.sh. No unconditional solution
or priority claim.

Audit: 648 theorem declarations without native dependency, 46 with native dependency; no sorryAx.
