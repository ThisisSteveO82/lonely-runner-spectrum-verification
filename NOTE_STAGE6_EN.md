# Lean verification: Stage 6 (1 January 2027)

The additional dyadic divisibility sieve hypothesis used in the Stage 5
p=17 ten-speed classification has now been discharged in Lean, from
the same explicit independent-plane gap hypothesis (2/19) and near-tightness.

The proof is general, not a bounded computational check:
for any D=2^e, consider shifts t+j/D. Coordinates divisible by D that
are good at t remain good; a nondivisible coordinate of order two has
at most D/2 bad shifts, and one of higher dyadic order has at most D/4.
These bounds follow from an injective map from the bad shifts times
Fin r to Fin D, r=2 or 4, using a step of phase o/r with gcd(o,r)=1.
A collision implies a certain integer has absolute value < r/5 ≤ 4/5,
so it vanishes; coprimality then forces equal indices. The finite
union bound yields a feasible time whenever the dyadic weight is <4
and the divisible coordinates have a simultaneous base witness.
Under the plane gap, primitivity and ten positive speeds, such a
base witness exists in the low-weight case, by the Stage 5 subset lemma.
Thus a near-tight tuple has dyadic weight at least four, and the
Stage 5 transport lemma yields DivisibilitySieve10.

New kernel-checked modules: ShiftSieve.lean and SieveConsequence.lean.
Main abstract theorem: divisibility_sieve_from_gap. The new
classification theorems p17_classification_gap_native,
p17_exact_spectrum_gap_native, p17_or_p19_classification_gap_native
(in P17GapNative.lean) no longer have an hsieve argument. The certificates
for the p=17/p=19 trees are unchanged. The two sporadic tuples have
exact loneliness 3/31 and the consecutive family has s/(10s+1).
The p=19-only result from Stage 4 is unchanged and stronger than the
combined result in its own domain.

The independent-plane gap remains an explicit unproved hypothesis.
This is a conditional classification for tuples avoiding at least one
of 17 and 19, not a global cover or an unconditional Lonely Runner
proof; the other 39 covering prime trees, geometric reduction/cover
and complete nine-speed formal verification remain open in this project.
Native-decide for the large certificates retains the Lean.ofReduceBool
trust dependency. All new analytic sieve lemmas use only the standard
Lean axioms. No external peer review or novelty is claimed.
Pinned Lean 4.19.0 and Mathlib v4.19.0. See reproduce.sh,
README_DE.md and verification_stage6/ for details.

Audit: 637 theorem declarations without native dependency, 44 with native dependency; no sorryAx.
