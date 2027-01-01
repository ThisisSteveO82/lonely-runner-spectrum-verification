# Stage 9 — Direct threshold approach to LowNineCore

**Status: partial formal verification, not a proof of LowNineCore.** The
direct C++ search has closed all 42 selected trees. Only the p=19 branch is
fully checked in Lean, conditional on the explicit ordinary lower-dimensional
bound. The global norm reduction and all remaining branches must still be
formally checked.

## Shortcut

The target is 2/19, not the full nine-speed spectrum below 1/9. Define
OrdinaryEight as the statement that every nodup positive list of at most
eight speeds has a witness at 1/9. This statement remains an explicit
hypothesis in Lean. On an independent rational plane containing nine
positive distinct speeds, the already checked coalescence construction
produces a line with at most eight distinct nonzero magnitudes. Applying
OrdinaryEight gives the generic plane separation 1/9. The rounding proof
therefore forces parallelism when
  171 * max(abs(centered residue)) <= 2 * modulus.
No stronger eight-speed spectrum gap and no nine-dimensional signed-core
pair enumeration are needed. The primitive direction is recovered by the
integer-scale (Bezout) argument. Scaling and reduction to a primitive
nine-speed tuple are fully formalized.

For the computational experiment, the previously described Minkowski/
Vaaler + dimension-gap scheme, with the ordinary lower bounds at each
smaller cardinality (not merely the common 1/9 bound), yields the successive
prefix increments
  2/171, 1/36, 1/28, 1/21, 1/15, 1/10, 1/6, 1/3.
Their reciprocal product is 4,886,632,800. The analytic implication of
this norm cutoff is not proved in Lean; the integer arithmetic and
prime-product implication *given* the cutoff are proved. The code uses
the 42 primes listed in cover.txt; an attempted p=11 run exceeded its
frontier cap and is excluded from that cover. Its log is retained only
as a failed exploratory run. The ordinary lower bounds are also used in
the computational dyadic sieve. The small p=19 Lean certificate does not
use that sieve.

## Recorded computational result

All 42 selected C++ trees closed at the direct 2/19 threshold, processing
1,944,006 parent representatives and 606,437,776 lift representatives.
Every valid recovered direction, including product directions, was
recorded. There are exactly six distinct recovered directions:

| v | exact loneliness |
|---|---|
| 1 2 3 4 5 6 7 8 9 | 1/10 |
| 1 2 3 4 5 6 7 8 18 | 2/19 |
| 1 2 3 4 5 6 7 9 16 | 2/19 |
| 1 2 3 5 6 7 8 9 30 | 4/37 |
| 1 2 3 5 7 8 11 13 18 | 2/19 |
| 2 5 6 8 9 11 13 14 17 | 2/19 |

The C++ counts are not Lean counting theorems. Six selected trees
(p=13,17,19,23,29,211) were rerun with alternate normalized support
enumeration and direct lift tests. Their canonical frontier counts and
direction sets agree. The check script verifies the archived counts,
exact rational values, and prime-product inequality, not the global
completeness of the external programs.

## Lean proof architecture

- LowNineReduction: OrdinaryEight and PrimitiveNineGap are explicit;
  the latter plus OrdinaryEight implies LowNineCore, including scaling,
  positivity and smaller cardinalities. The generic plane gap and new
  short residue bound/recovery are proved. The prime cover given the
  norm cutoff is proved.
- LowNineCandidates: exact formal exclusion of the five other directions
  at 2/19, with the consecutive core strictly below 2/19.
- LowNineTree: exact rational modular witness soundness, the unique
  p=19 root, all binary lifts covered by masks and reached edges, short
  terminal checks against the six directions, and terminal recovery.
- LowNineP19Native: six lift levels (19 -> 1216), exhaustive 89,088 raw
  binary assignments, with all-even cuts only; no parity-weight sieve.
  The native checker proves the tree closes, and the final theorem
  low_nine_p19_native states that a primitive positive distinct nine-speed
  tuple avoiding 19 and below 2/19 must be the consecutive core, given
  OrdinaryEight. The finite checker uses native_decide.

The remaining items are: OrdinaryEight in Lean, the global analytic norm
cutoff, and formal root, lift, and terminal coverage for the other 41
covering primes. LowNineCore is not yet a theorem without assumptions.
Consequently the Stage 8 ten-speed geometry is not yet unconditional.
No new claim of scientific novelty or peer review is made.

Run ./reproduce.sh, or ./reproduce.sh --rerun-direct to rerun the selected
C++ computations as well. Earlier stages are preserved as archives.
