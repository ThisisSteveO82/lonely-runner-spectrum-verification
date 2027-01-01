# Stage 8 — finite signed-core rigidity

The finite combinatorial input from Stage 7 is reduced to an executable Boolean
certificate. The definitions and proof use the original `CorePairRigidity`,
not a weakened replacement.

## Proof architecture

1. `CorePairSymmetry.lean`: every signed nine-core has one repeated magnitude
   in 1,...,9. Reindex its ten coordinates and apply a common coordinate-wise
   sign change to both generators. The first core becomes
   (1,2,...,9,r). Such changes preserve the coalescence compatibility conditions,
   and any nine-coordinate proportionality conclusion transports back.
2. `CorePairChecker.lean`: a prefix is checked only on already assigned pairs
   of indices, for both signs. Coincident forms are impossible. If some
   completion could have a zero in a coalescence line, the check conservatively
   retains the prefix. Otherwise every valid completion has scaled absolute
   support 1,...,9. All known coordinates are at most nine times their gcd.
   On a complete prefix, the gcd must be the true scale and every normalized
   magnitude 1,...,9 must occur. The theorem `prefixOK_sound` proves that no
   compatible completion is discarded.
3. `CorePairSearch.lean`: both signed choices for each remaining magnitude
   are covered, using a multiset consisting of 1,...,9 and one extra s.
   The recursive soundness theorem proves that every compatible completion
   satisfies the checked leaf conclusion if the Boolean search succeeds.
   `canonical_of_jobs` connects the 81 jobs to the canonical statement and
   `rigidity_of_canonical` transports it to arbitrary signed cores.
4. `CorePairRow*Native.lean`: nine row checks, each containing nine jobs.
   `CorePairRigidityNative.lean` assembles their results and connects the
   finite rigidity statement to the ten-speed near-gap and to the previously
   checked p=17/p=19 classification.

## Independent cross-check

`relaxed_reference.cpp` uses the same conservative principle but a separate
integer implementation, with both signs of the first entry and all 81 ordered
duplicate pairs. It counts 150,493,593,600 formal full assignments,
4,898,919 visited prefix nodes, 150,493,592,988 rejected assignments and
612 surviving product pairs, no other pairs. The counts are a diagnostic from
the C++ run, not the statement checked by Lean. The Lean Boolean search
certifies the inclusion of all compatible pairs in the product form.
The counts differ from the Stage 7 symmetry-reduced 162 because this run
uses all ordered duplicate pairs and both global signs.

## Scope

The remaining analytic input is `LowNineCore`: for at most nine positive
distinct speeds, loneliness strictly below 2/19 forces a scaled nine-core.
The p=17/p=19 result also retains the explicit prime-avoidance hypothesis,
positivity, distinctness and primitivity. It is not a proof of the entire
ten-speed spectrum classification or the Lonely Runner Conjecture.

The native finite checks rely on Lean's `native_decide` trust boundary
(`Lean.ofReduceBool`); the symmetry, pruning and recursive soundness
proofs do not depend on this native axiom. See the axiom audit.

## Observed verification

All 81 jobs succeeded, and the final assembly module built successfully in
Lean 4.19.0. The axiom audit checked 671 core and 59 native theorem declarations;
no `sorryAx` was found. The prior certificate data hashes also match.
