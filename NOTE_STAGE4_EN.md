# Lean Stage 4 — conditional classification of the full p=19 branch (ten speeds)
28 December 2026 — Stephan Ogris, with OpenAI ChatGPT.

## Main statement

For a primitive tuple of ten distinct positive integer speeds, all avoiding 19, assume the explicit independent-plane gap 2/19 off the consecutive family (the precise hypothesis is stated in Lean). Then `p19_classification_native` proves that failure of feasibility at threshold 1/10 is equivalent to membership, up to permutation, in the consecutive family (1,...,9,10s), s positive, or the single sporadic direction (1,2,3,4,5,6,7,9,16,30). The avoidance hypothesis excludes s divisible by 19. `p19_exact_spectrum_native` proves the corresponding exact loneliness values s/(10s+1) and 3/31.

This is conditional on the independent-plane gap; it is **not** an unconditional classification of the nine- or ten-speed spectrum. The remaining forty ten-speed covering prime trees, the analogous nine-speed formalization and the upstream geometric reductions are not proved here. The exact values and isolated example were already known in the earlier finite enumeration, with no scientific priority claimed. No external peer review is implied.

## Terminal verification

Stage 3 supplied a full conservative 13-level modular tree from p=19 to 155648. The new formal checker reconstructs each terminal residue from the parent and short multiplier; verifies uniqueness, shortness and nonzero status; and verifies its gcd-normalized direction. All 68,464 terminal records (with multiplicity) are checked: 344 invalid normalized lists (zero or repeat), 68,070 valid product-form records, and 50 other records with exactly 25 distinct directions. The 24 excluded directions have explicit rational witnesses at threshold 1/10; the witness table is verified by kernel-only reduction. The previously established exact value of the remaining sporadic direction is 3/31. A separately implemented Python replay independently reproduces all terminal counts and the candidate list.

For the product form (a,2a,...,9a,b), primitivity implies gcd(a,b)=1. For a≥2 an elementary Bezout/rounding argument (choosing a time (1/10+Bk)/a) achieves core distances at least 1/10 and a last-coordinate distance at least 1/4. For a=1 and 10 not dividing b, the time 1/10 works. Thus every positive primitive near-tight product direction is the consecutive infinite family, with no bound on s and no plane-gap or computation hypothesis. The converse and exact value are also kernel-proved. For arbitrary nonzero short residues the signed residue and Bezout arguments show, under the independent-plane gap, that dividing the absolute residue list by its gcd recovers the actual primitive speed direction up to permutation.

## Audit and reproduction

The general soundness, recovery, product and witness theorems use only standard Lean axioms. The concrete exhaustive modular and terminal computations use native_decide and thus Lean.ofReduceBool, explicitly distinguished from kernel-only checking. The final theorem inherits this additional compiler-trusted axiom, not sorryAx. The separate audit scripts and logs document each theorem group. All prior Stage 3 sources and certificates are included unchanged except the root imports and new Stage 4 audit/reproduction files. Use Lean 4.19.0 / Mathlib v4.19.0 and run `bash reproduce.sh`; an optional `--regenerate` recreates the untrusted generator data. See README_DE.md for details.
