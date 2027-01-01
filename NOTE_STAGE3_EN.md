# Lean Stage 3 — p=19 modular tree certificate (ten speeds)
28 December 2026 — Stephan Ogris, with OpenAI ChatGPT.

## Result and trust boundary

The complete conservative modular tree starting at p=19 has been checked up to modulus 155648 (13 doubling levels). The actual root coverage, lift transport, bit-mask checker soundness, closure stitching, first transition, primitivity-to-odd lemma and signed-residue/Bezout bridge have kernel-only proofs with standard Lean axioms. The concrete full-tree evaluation uses `native_decide`; its transitive axiom list includes `Lean.ofReduceBool`, and does not include `sorryAx`. This is explicitly a compiler-trusted concrete check, not an all-kernel numerical proof.

For ten natural speeds v avoiding 19, with at least one odd entry and no time feasible at threshold 1/10, `p19_short_native` proves that there exist 1 ≤ k ≤ 13 and a multiplier t giving a nonzero short residue: at M=19·2^k, every coordinate satisfies 95 fold_M(t d) ≤ M, and at least one folded residue is positive. For primitive v the odd-entry premise is automatic, as shown in `p19_primitive_short_native`.

The signed centered residue construction and Bezout argument (`short_residue_primitive_bound_ten`) additionally show that for a primitive tuple, if independent centered residues give a feasible two-plane at gap 2/19, the short residue is an integer nonzero multiple of the actual speed direction. Consequently 95 v_i ≤ M, and `p19_primitive_bound_native` gives v_i ≤ 1638 for all i under that explicit geometric premise. The plane-gap proof (and its product-plane exclusion premise) is not formalized here.

This closes the **finite modular search to short-residue exits**, not the full p19 spectrum classification: the exact terminal direction lists and product-family cases are not yet formally classified. The other prime trees and global geometric/classification dependencies are still open. No priority claim or peer review is implied.

## Certificate
The generator's 13 plain-text certificates have 96,502 parent rows and cover 98,818,048 raw binary assignments with multiplicity (1024 per row), using verified masks rather than individual explicit loops over every assignment. There are zero final unresolved rows. More conservative than the earlier C++ search, it does not rely on the weighted divisibility sieve or canonical minimum choice. A witness, a nonzero short residue, an all-even row, or an explicitly checked odd multiplier/permutation to the following frontier is required for every bit. The first 1024 assignments are also checked directly by kernel reduction (1 all even, 677 witnesses and 346 forwarding records to a list of 239 representatives). The first-step data are not claimed to be a minimal or duplicate-free orbit quotient by the Lean theorem.

To reproduce, install pinned Lean 4.19.0 and Mathlib v4.19.0 and run `bash reproduce.sh` (see German README). The optional `--regenerate` flag regenerates the data using the untrusted generator and compares them to the supplied certificates. All prior Stage 2 sources are included. A separate axiom audit distinguishes the kernel-only and compiler-trusted theorem groups.
