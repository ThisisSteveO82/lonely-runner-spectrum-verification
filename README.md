# Lonely Runner Spectrum Verification

Computational investigations and partial Lean 4 formalization of the Loneliness Spectrum for nine and ten distinct positive integer speeds.

**Maintainer:** Stephan Ogris  
**Research assistance:** OpenAI ChatGPT  
**Status:** Work in progress — not independently peer reviewed.  
**Snapshot:** 28 December 2026

## Scope

For a primitive tuple of distinct positive integers v, the loneliness is

L(v) = max over real t of min_i dist(t v_i, Z).

This is the stationary-runner formulation: nine speeds correspond to ten runners in total, and ten speeds to eleven runners. The project investigates tuples with L(v) below 1/9 or 1/10, respectively, and their classification into infinite families and sporadic directions.

## Current results and verification status

| Component | Current computational or formal status |
|---|---|
| Nine speeds | Proposed computer-assisted classification below 1/9: one consecutive infinite family and seven sporadic tuples; largest squared norm among those seven is 3742. The eight-speed gap needed by the original argument has a separate computational proof proposed in the addendum. The global argument and its computations still require external review. |
| Ten speeds | Conditional classification below 1/10: one consecutive infinite family and three sporadic tuples, each with L = 3/31; largest squared norm among those three is 1955. Depends on the proposed nine-speed classification, smaller-dimensional bounds and the validity of the computational reductions. |
| Lean 4, Stage 1 | Exact loneliness values of the ten listed sporadic tuples, finite candidate-list checks (183 nine-speed and 93 ten-speed directions), and conditional prime-cover lemmas. |
| Lean 4, Stage 2 | Exact values of both consecutive infinite families for every positive integer s; modular witness and lift rules, conditional short-direction lemma, three root enumerations (p = 13, 17, 19) and unpruned first-level lift counts. The saved axiom audit covers 524 theorem declarations; no sorryAx or native-evaluation/compiler axiom was found in the audited declarations. |

The earlier numerical searches closed 42 nine-speed and 41 ten-speed covering prime trees in C++ computations. These are **not** yet complete Lean-certified search trees. The Lean files do not establish completeness of the original candidate lists for all integer tuples.

No claim is made to an unconditional proof of the general Lonely Runner Conjecture, scientific priority, or independent peer review. Known examples and infinite families are not presented as new discoveries.

## Where to start

1. [Nine-speed classification note](notes/nine-speeds-classification.md)
2. [Eight-speed gap addendum](notes/eight-speed-gap.md)
3. [Critical internal audit of the nine-speed argument](notes/critical-audit-nine-speeds.md)
4. [Ten-speed conditional classification note](notes/ten-speeds-classification.md)
5. [Lean Stage 2 technical summary](NOTE_EN.md) and [German documentation](README_DE.md)
6. [Lean axiom audit summary](verification_stage2/stage2axioms_summary.txt)

The reading copies in notes/ are unchanged extracts of the original reports. Their references to data, logs and other scripts refer to the corresponding original archives in archives/, not to the notes/ directory. The archives preserve the original source code, data, logs and reproduction instructions. The archive checksums are listed in [SHA256SUMS.txt](archives/SHA256SUMS.txt).

## Reproducing the Lean checks

The Lean project is pinned to Lean 4.19.0 and Mathlib v4.19.0. With Elan, Python 3 and a suitable shell installed, run from the repository root:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```

The reproduction script regenerates certificate sources, checks their hashes, builds the Lean modules and audits theorem dependencies. The previously executed logs are in verification/ and verification_stage2/. The original C++ searches require separate reproduction scripts and substantial computation time. They are not run by the Lean script.

## Remaining work

- Formalize the geometric reductions and required plane-gap arguments.
- Finish a complete Lean-certified prime tree, beginning with p = 19 for ten speeds.
- Prove symmetry transport, parity pruning, primitive direction recovery and all later modular lifts.
- Formalize the remaining prime roots and tree certificates.
- Verify the global dependency chain and seek independent mathematical review.
- Check related work and establish what, if anything, is genuinely new.

## References and discussion

The modular method builds on Cinna Davis's work. The original reports provide the detailed mathematical references and attribution. Earlier public discussions:

- [Eight-speed norm-bound investigation, issue #2879](https://github.com/1337isnot1337/solved-conjectures/issues/2879)
- [Nine-speed classification, issue #2917](https://github.com/1337isnot1337/solved-conjectures/issues/2917)

Constructive criticism, counterexamples, corrections, independent implementations and Lean contributions are very welcome. Please open an issue specifying the claim, source file, theorem or calculation in question and, where possible, reproduction steps.

## Licensing

No repository-wide reuse license has been selected yet. Third-party work and dependencies retain their respective licenses and attribution.
