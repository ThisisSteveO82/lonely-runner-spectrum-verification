# Removing the unproved eight-speed gap hypothesis in the nine-speed Loneliness Spectrum calculation

**25 December 2026 — Stephan Ogris, with OpenAI ChatGPT assistance. Computational addendum for mathematical review.**

This addendum concerns GitHub issue https://github.com/1337isnot1337/solved-conjectures/issues/2917 and the accompanying stage-3 note (included as a separate, unchanged ZIP). Stage 3 established a classification of primitive nine-speed vectors below loneliness 1/9, conditional on H1 (the ordinary Lonely Runner bounds at at most eight distinct nonzero absolute speeds) and H2 (the eight-speed gap below 2/17). Here we discharge the two inputs without assuming the full eight-speed spectrum or seven-speed spectrum classifications.

## 1. Statement and literature dependence

For a finite set of distinct positive integers v, let L(v) = max over real t of min_i dist(tv_i,Z). Normalize by gcd(v)=1. An eight-speed tuple means eight moving runners relative to the stationary runner, i.e. nine runners in total.

**Gap lemma (computer-assisted).** If v is a primitive eight-speed tuple and L(v)<2/17, then v=(1,2,3,4,5,6,7,8), up to permutation, with L(v)=1/9.

Equivalently, every other primitive eight-speed tuple has L(v)>=2/17. The inequality is strict on the hypothesis: seven checked directions in the search attain precisely 2/17 and are not exceptions. The full eight-speed classification is NOT required to prove this lemma; nor is any lower-dimensional spectrum classification or tight-instance classification.

H1 is an established ordinary lower-bound result, not an open hypothesis: the small cases are known, and Rosenfeld proved the cases of seven and eight moving speeds (eight and nine runners counting the stationary runner); see:
- Matthieu Rosenfeld, *The lonely runner conjecture holds for eight runners*, https://arxiv.org/abs/2509.14111.
- Matthieu Rosenfeld, *The lonely runner conjecture holds for nine runners*, https://arxiv.org/abs/2512.01912.
- Tanupat Trakulthongchai, *Nine and Ten Lonely Runners*, Electronic Journal of Combinatorics 33(2), P2.46, 2026, https://doi.org/10.37236/14972 (published computer-assisted proofs of the nine- and ten-runner cases).

We use those ordinary bounds, plus standard geometry-of-numbers theorems below. The gap lemma follows from the more general eight-speed classification claimed by Cinna Davis and OpenAI Codex (https://itsdavis.com/solved-conjectures/results/eight-speed-spectrum/proof/); this addendum provides a direct computational verification of only the smaller statement needed for stage 3, not a claim of priority for the gap itself. The modular approach is adapted from that work and our preceding stage-3 calculation. No external classification table is used as input.

## 2. A priori finite reduction

For any rational subspace E of R^8 containing a positive vector with all coordinates distinct, define L(E)=max_{x in E} min_i dist(x_i,Z). The image of E in the torus is compact since E is rational, so the maximum exists.

If dim E = ell >=2, minimize the coordinate sum over E intersected with x_i>=1. This polyhedron is nonempty by scaling the given positive vector. Its minimizing face is compact: all coordinates are at least one, and their sum is fixed. Choose a vertex. There are at least ell independent active coordinate inequalities; otherwise a nonzero direction in E preserving all active equalities would allow small perturbations in both directions, contradicting extremality (at a minimizer, the feasible perturbations would necessarily preserve the objective). The vertex is rational and has at least ell coordinates equal to 1. Multiply by a common denominator and divide by gcd. The resulting integer vector has at most 9-ell distinct positive speeds. The established ordinary Lonely Runner bound gives L(E)>=1/(10-ell). In particular every rational two-plane containing v has L(E)>=1/8, with no exceptions.

Orthogonally project Z^8 onto v-perp. The rank-seven projected lattice Lambda has Euclidean covolume 1/||v||_2: complete the primitive v to an integer basis of determinant +/-1 and factor the Euclidean volume along v. Write lambda_1<=...<=lambda_7 for successive minima with respect to the section of the sup-norm unit cube by v-perp. Minkowski's second theorem and Vaaler's central section lower bound imply product_i lambda_i <= det Lambda = 1/||v||_2. (The cube section has 7-dimensional volume >=2^7.)

Choose independent vectors realizing these ordered minima and integral lifts. For j lifts, the rational subspace E spanned by them and v has dimension j+1. Any point of E can be reduced modulo integer coordinates by rounding the j lift coefficients into [-1/2,1/2]; the components parallel to v are absorbed into the real parameter on its line. Since distance to an integer is 1-Lipschitz in the sup norm,

    L(E) <= L(v) + (1/2) sum_{i=1}^j lambda_i.

If L(v)<2/17, the universal dimension bounds imply that every prefix sum of the lambda_i strictly exceeds the corresponding prefix sum of

    y=(1/68, 1/28, 1/21, 1/15, 1/10, 1/6, 1/3).

Indeed the prefix bounds are 2(1/(9-j)-2/17). For each i, log(lambda_i)-log(y_i) >= (lambda_i-y_i)/lambda_i. Summation by parts gives a strictly positive sum of the right-hand sides, because the prefixes of lambda-y are positive and the weights 1/lambda_i are positive and nonincreasing. Hence product(lambda_i)>product(y_i), and

    ||v||_2 < B = 68*28*21*15*10*6*3 = 107,956,800.

## 3. Exact prime cover

For d=2,...,8, some coordinate of v must be divisible by d: otherwise t=1/d witnesses L(v)>=1/d>=1/8>2/17. Thus 840=lcm(2,...,8) divides D=product_i v_i.

Take the following 33 primes, all coprime to 840:

    11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
    79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157.

Let P denote their product. The exact integer comparison (840P)^2 * 8^8 > B^16 is checked in verify.py (ratio about 986.82). If every listed prime divided at least one coordinate, 840P would divide D; AM-GM on the squares gives D^2 <= (||v||_2^2/8)^8 < B^16/8^8, a contradiction. Therefore at least one listed prime p divides no speed. It is sufficient to cover every primitive p-avoiding vector for every prime in the list. There is no assumption about which prime avoids a hypothetical counterexample.

## 4. Modular tree and sound exclusions

For modulus m=p*2^k, define fold_m(x)=min(x mod m, m-(x mod m)). A modular witness t at modulus m is exactly the integer inequality

    17 fold_m(t v_i) >= 2m for every i.

It proves L(v)>=2/17. Sign changes independently by coordinate, permutation and a common invertible multiplier modulo m preserve the witness property. A p-avoiding primitive vector has a unit coordinate at every modulus (when even, at least one coordinate is odd; none is divisible by p). A canonical representative is the least sorted folded tuple amongst those obtained by sending a unit coordinate to 1. The lexicographically least representative in the full orbit must start at 1, so considering the inverses of all unit coordinates suffices (the negative inverse gives the same folded tuple).

### Root generation at p

All folded values are 1,...,(p-1)/2. A one-element support has a witness. For each larger support there is a normalization containing 1 and b, where b is the smallest folded quotient over ordered pairs of distinct support elements. Every other member exceeds b and every pair has folded quotients >=b. The primary code exhausts these compatible supports of size at most eight. Each trial multiplier t gives a bad-set clause, i.e. the set of residues r with 17 fold_p(tr)<2p. Witnessless support means every clause is hit. To enumerate such supports, choose a smallest unhit clause restricted to still available compatible elements. If it is empty, the branch cannot work. If more pairwise disjoint restricted clauses than remaining slots are found, the branch cannot work. Otherwise choose the first member of the clause included in the eventual support, branching over all members while excluding earlier possibilities. This partitions completions. Once all clauses are hit, exhaust all compatible support extensions up to eight members, then all positive multiplicities summing to eight. This includes every p-avoiding witnessless multiset orbit.

The alternate implementation instead normalizes to start at 1, enumerates b as the second smallest entry, and omits pair-quotient restrictions. It uses the same valid hitting-set principle. Full sorted canonical root lists and all subsequent level lists were compared byte-for-byte, not merely by their counts.

### Binary lifts and witnesses

For a folded parent x at m, all signed/permuted child classes at 2m occur among fold_(2m)(x_i+e_i m), with e_i=0 or 1. Common units lift to common units (choose an odd lift if m is odd). When m is even, multiplication by the unit 1+m toggles the bits on odd entries and fixes even entries, so the first coordinate, normalized to 1, may have its bit fixed to zero. The primary sorts bits at ties; the alternate enumerates both bit orders. A midpoint m/2 is impossible for a p-avoiding tuple at even m; the primary handles it conservatively. All-even children contradict primitivity; all-odd children have a witness at 1/2. Odd multipliers 1<=t<=m cover the new witness checks modulo sign, and even multipliers correspond to the old grid. With fixed coordinate 1 at even m, only t>=ceil(2*(2m)/17) can witness at the child modulus. Witness tests either evaluate direct bad-bit masks for both lifts or use an equivalent ternary bit-mask table, all exact integers.

### Divisibility sieve

For any power of two d dividing the modulus let S be the coordinates divisible by d. If S is proper nonempty, use the known ordinary lower bound at at most seven distinct speeds to find a time where every S coordinate has distance >=1/8, hence >=2/17. Shifts t+k/d leave these coordinates unchanged. A remaining coordinate has q=d/gcd(v_i,d) distinct equally spaced phases. At most ceil(4q/17) lie in the open bad arc of length 4/17. For q=2 the fraction is at most 1/2; for q a power of two >=4 it is at most 1/4 (4q/17<q/4). Consequently the union bound supplies a witness if twice the number of q=2 outsiders plus the number of q>=4 outsiders is <4. S empty cannot satisfy this inequality; S all violates primitivity. Both implementations use only this sufficient exclusion. The primary checks only newly introduced powers of two after the initial level because lower-power divisibility is inherited; the alternate checks all powers of two by gcd.

### Short direction (no product-plane exclusions)

If w is a nonzero signed centered residue of a multiple of the actual vector v modulo M and 68||w||_infinity<=M, then w is parallel to v. Otherwise let z=(w-tv)/M, an independent integral lift. Rounding the z coefficient of an arbitrary point in E=span(v,z) to the nearest integer and absorbing the v component of w gives

    1/8 <= L(E) <= L(v) + ||w||_infinity/(2M)
                  < 2/17 + 1/136 = 1/8.

This contradiction proves parallelism. The plane bound applies also after sign/permutation normalization, by undoing that transformation. An odd tested multiplier yields a nonzero residue because there is a unit coordinate. Absolute folded values therefore recover the actual primitive vector by gcd normalization and sorting. A zero or repeated absolute coordinate cannot represent the actual eight distinct nonzero speeds. Every other recovered direction is logged, without any special-family or norm pruning. At even parent modulus the fixed coordinate 1 restricts short candidates to t<=M/68. At odd parent modulus all odd t<=m are considered. If an earlier even multiplier happened to be short but was not used, retaining a class is conservative; a class is removed only by an exact witness, a proved divisibility exclusion, or a valid short direction.

## 5. Completed checks

Both C++17 programs were compiled with undefined-behavior sanitization and run across all 33 primes. All trees terminate; caps are present only to signal failure and were not reached. The primary and alternate calculations independently agree on every canonical class list at every level, including the root and the empty final list. Their common canonicalization and hitting-set principle mean these are not completely independent mathematical proofs. Both also return identical sets of recovered directions for each prime.

- 33/33 prime trees closed in each implementation.
- 96,870 canonical root classes in total.
- 51,761,456 lift representatives processed by the primary, and 52,678,528 by the alternate (different symmetry pruning, including intermediate survivors).
- 14 distinct primitive candidate directions.
- 0 unresolved classes; no sanitizer error in completed runs.

For each exact candidate, the maximum of the minimum distance tents is obtained at a breakpoint or intersection, so enumerate rational times k/(2a), k/(a+b), k/|a-b| in [0,1/2], for speeds a,b. The exact fractions are computed in verify.py and stored in directions_exact.tsv. A second test enumerates entering endpoints (17j+2)/(17a) and verifies the existence or absence of a witness at threshold 2/17. They agree for all 14. Only (1,2,3,4,5,6,7,8) falls strictly below 2/17, at L=1/9. Seven directions have L=2/17, five L=1/8, and one L=3/25.

The consecutive tuple has L=1/9 directly: among 0,t,...,8t a circular gap is at most 1/9 and its endpoints differ by jt for some j=1,...,8; t=1/9 attains the upper bound.

For an arbitrary actual primitive eight-speed vector with L<2/17, the exact prime cover supplies a prime dividing no coordinate. Its class must follow that prime's tree from the root. Exclusion by a modular witness or divisibility sieve would contradict its loneliness, and exclusion as an invalid short direction would contradict its speed assumptions. Since every tree closes, it must be a logged actual short direction. Only the consecutive tuple qualifies. This proves the claimed gap by finite computation using the established ordinary bounds.

## 6. Consequence for stage 3

The previous stage-3 theorem used H1 and H2 and no other **unproved** spectrum hypothesis in sections 1–6. H1 is a published prior result; the present lemma establishes H2 by a separate finite search using only established ordinary lower bounds and classical lattice theorems. In particular the 1,500,000 geometric refinement in stage-3 section 7 is NOT needed and its stronger assumptions are not inherited into this implication.

Combining the two proofs therefore yields the following candidate computer-assisted theorem without treating H1 or H2 as unproved assumptions: a primitive set of nine distinct positive integer speeds has L<1/9 if and only if it belongs to the family (1,2,3,4,5,6,7,8,9s), s>=1, or is one of the seven sporadic tuples in stage 3. The resulting spectrum below 1/9 is {s/(9s+1): s>=1}. Outside the family every such tuple has squared norm at most 3742. The old stage-3 computations have not been independently repeated by an external researcher in this addendum; their correctness and the completeness reasoning in both manuscripts still require expert scrutiny. This is not a formal Lean proof, does not prove the conjecture for every number of runners, and does not establish priority or acceptance of the nine-speed result. The ordinary nine-moving-speed bound was already published by Trakulthongchai; the stronger spectrum/tuple classification is the result at issue.

## 7. Reproduction

Run bash reproduce.sh in the addendum directory (requires g++, OpenMP, Python 3, sha256sum). It recreates both complete computations, compares the full canonical class traces, regenerates root comparison records, and checks exact candidate loneliness and count accounting. The hashes in full_trace_checks/compare.log are of the exactly compared full text traces, not a substitute for actually reproducing them. Running python3 verify.py alone checks the archived logs, exact cover and candidate fractions, but does not rerun enumeration. The stage-3 archive is included unchanged under its original filename; to reproduce it use its own instructions. See the separate SHA-256 manifest for provenance. No scientific review or formal verification is asserted.
