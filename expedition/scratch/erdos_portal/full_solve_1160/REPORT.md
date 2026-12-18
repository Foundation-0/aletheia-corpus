# Erdos #1160: the prior proof and an independent partial verification

18 December 2026. Write \(b(k)=g(2^k)\), where \(g(n)\) counts isomorphism
classes, not presentations or labelled groups.

**Prior-art disposition: `ALREADY_SOLVED_IN_PRIOR_ART` (unreviewed full-proof
preprint).** Aydin Heugh's [v5 manuscript](https://doi.org/10.5281/zenodo.24912759)
states the exact all-orders theorem on p. 3 and gives an argument for it.
The PDF is dated 6 December; the version-specific deposit is dated 7 December
2026. The author explicitly says that no human expert had checked the proof.
This is the dossier's exclusion criterion for a prior *full-result claim*.
It is not a new solution, a registry change, or a claim that two arithmetic
programs have certified the whole manuscript.

**Result checked here.** Independently of Heugh's all-orders theorem, the
comparison holds (i) for every odd \(n\), at **every** exponent; (ii) for
every \(n\le 2^k\) when \(k\le12\); and (iii) whenever \(n\) is a power of
two. In particular, neither \(3^b\) nor the missing catalogue entry at
\(3072\) can furnish a counterexample. The proofs below use published group
counts and standard group theory; they are not an independent proof of the
remaining even mixed orders. No priority claim is made for these subcases.

## Which statement, and which prior art?

The [problem page](https://www.erdosproblems.com/1160) says:
"Let \(g(n)\) denote the number of groups of order \(n\). If \(n\leq 2^m\)
then \(g(n)\leq g(2^m)\)." Thus \(m\ge0\) and \(1\le n\le2^m\);
equality is allowed. Blackburn, Neumann and Venkataraman (BNV), Question
22.16, say the attribution to Erdos or Higman is uncertain. Their Question
22.18 about the **sum** of the smaller counts is stronger and eventual.
Its small failures are not counterexamples here.

- I read both requested dossier entries and checked the live problem,
  discussion and claims pages. Of the [four posts](https://www.erdosproblems.com/forum/thread/1160),
  3796 and 3806 give numerology and a sum variant; 3798 discusses the odd-order
  result attributed through BNV to Pantelidakis (\(m\ge3619\)); 8713 checks
  \(m\le11\). The page shows zero proof claims. I did not inspect the thesis.
- The [teorth registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)
  says *falsifiable*, not *false*. PR 508 labels the problem; PR 232 adds
  OEIS A000001. [Formal Conjectures PR 7688](https://github.com/google-deepmind/formal-conjectures/pull/7688)
  adds the statement. The downloaded `upstream-1160.lean` still has `sorry`
  in both research declarations.
- I found no main solution in the requested GitHub locations. Indexed
  `1160 in:path` returned zero for `humanfia/math` and
  `1337isnot1337/solved-conjectures`, and eight unrelated simulation paths
  for `user:0thernes`. Issue/PR search found no relevant claim; the 1337
  match concerns Waring-gap symmetry. I also checked Humanfia's `erdos/`
  listing, 1337's contents index and the dossier's tree/alias audit. These
  are scoped negative searches, not proof of absence from every unindexed
  branch. The decisive positive hit is on **Zenodo**, outside those repos.
- [Su and Xia, Corollary 8.10](https://arxiv.org/html/2610.11092v1) give
  \(\sum_{n<2^k}g(n)/b(k)=O(2^{-c k^2})\) for some \(c>0\).
  [Li and Qiao, Corollary 1.5](https://arxiv.org/html/2610.14509v3) also
  give strict pointwise domination for sufficiently large \(k\). These
  preprints address the asymptotic question; neither corollary, as stated,
  connects an explicit threshold to the SmallGroups table.
- Heugh covers the missing quantifier. Sections 1-2 reduce to the least
  dyadic endpoint and assign central-extension weights to individual
  2-group quotients without spending the same target group more than once.
  Section 3 covers the initial range; Section 4 treats odd cofactors
  \(q\ge17\); Sections 5-6 treat \(3,5,7,11,13,9,15\). The five prime
  cases include a separate \(S_3\)-quotient argument for \(q=3\). Key
  non-arithmetic inputs are the marked-root estimates in Appendix A, the
  outer-action orbit count in B, the chief-series estimate in C, and the
  simple-group and quotient bounds in D-E. Replaying the supplements does
  not establish those reductions.

## Why the classical asymptotics alone do not close it

[Higman](https://doi.org/10.1112/plms/s3-10.1.24) and
[Sims](https://doi.org/10.1112/plms/s3-15.1.151) give
\(\log_2 b(k)=2k^3/27+O(k^{8/3})\); the Newman-Seeley refinement of the
classical upper error is \(O(k^{5/2})\). The explicit lower exponent
\(Q(k)=2k^3/27-4k^2/9\) suffices below.
[Pyber](https://annals.math.princeton.edu/1993/137-1/p06) bounds the number
with *prescribed* Sylow types by \(n^{75\mu+16}\), with
\(\mu=\max_{p\mid n}v_p(n)\). Summing over Sylow types with the classical
Sims bound gives \(g(n)\le n^{(2/27)\mu^2+O(\mu^{5/3})}\).
Using the Newman-Seeley input instead gives \(O(\mu^{3/2})\) in that exponent.

For \(n=3\cdot2^{k-2}\), \(\mu=k-2\) for large \(k\), and
\(\log_2 n=k-(2-\log_2 3)\). The difference between the two **leading**
binary exponents is only \(\Theta(k^2)\). Even a known positive constant
times \(k^{5/2}\) is eventually larger than this gap. Thus explicitly
evaluating the constants in these coarse error terms is not a proof of
an \(N_0\). For \(\mu\le(1-\epsilon)k\) with fixed \(\epsilon>0\) there
is instead a cubic gap. It is the near-powers, not those orders, that
make the proposed comparison difficult.

## The endpoint supply

Krull-Remak-Schmidt makes \(P\mapsto P\times C_2\) injective on finite
2-group isomorphism classes. Thus \(b\) is nondecreasing and it suffices
to use \(k=\lceil\log_2 n\rceil\). The cases \(n=1\) and \(n=2^k\) follow.

Write \(D(d)=d(d+1)/2\) and \({D\brack e}_2\) for a Gaussian binomial
(zero for \(e>D\)). Higman's construction, also given in Heugh Section 2, gives

\[
 b(k)\ \ge\ E(k)=\sum_{d=1}^k
   \left\lceil { {D(d)\brack k-d}_2\over |\mathrm{GL}_d(2)|}\right\rceil .
\]

Indeed, take elementary abelian quotient \(V\) of rank \(d\) and central
elementary abelian kernel \(W\) of rank \(e=k-d\). A central extension
specifies \(W^*\to H^2(V,\mathbf F_2)\), the latter of dimension \(D(d)\).
Injectivity says exactly that \(W\) is the full Frattini subgroup:
a nonzero functional in the kernel gives a split line pushout, and a
functional vanishing on the Frattini subgroup gives such a pushout.
The kernel is then characteristic, so isomorphism classes correspond
to orbits of the image planes under \(\mathrm{GL}(V)\); different \(d\)
cannot collide. Dividing by the **largest possible orbit**, and rounding
up separately by rank, gives a lower bound, not an exact group count.
For \(k\ge3\), take \(d=\lfloor2k/3\rfloor\), \(e=k-d\);
the product formula gives exponent at least \(e(D(d)-e)-d^2\).
Subtracting \(Q(k)\) leaves \(0,j-17/27,2j/3+5/27\) for
\(k=3j,3j+1,3j+2\), respectively. In particular \(b(k)\ge2^{Q(k)}\).

## All orders through the endpoint 4096

The [OEIS b-file](https://oeis.org/A000001/b000001.txt) and
[Horn's catalogue](https://groups.quendi.de/) agree on every positive
order through 2047. Horn's raw columns are nonsolvable count and solvable
count; a negative field means **unknown**, not zero. The raw table has
exactly two such orders below 4096: 2048 and 3072. These data incorporate
[Burrell's correction at 1024](https://doi.org/10.1080/00927872.2021.2006680).
For \(k=2,\ldots,11\), the strict-interior maxima in increasing order of
\(k\) are \(1,2,5,15,52,231,1543,20169,1090235,408641062\). At \(k=11\)
already \(E(11)=1773495872887972\) suffices. In the next open interval,
the largest of the 2046 **known** entries is \(g(2560)=409978059\).
The left endpoint 2048 is handled by monotonicity, not by treating its
lower bound as its count.

Here are the requested competitors. Columns name the odd part \(q\);
the order in a cell is \(q\,2^{k-\lceil\log_2 q\rceil}\).

| \(k\) | 3 | 5 | 7 | 9 | 15 |
|---:|---:|---:|---:|---:|---:|
| 10 | 1090235 | 21541 | 19349 | 8681 | 11394 |
| 11 | 408641062 | 1116461 | 1083553 | 157877 | 241004 |
| 12 | at most 21905225344632268945 | 409978059 | 408526993 | 15756130 | 27959405 |

**The missing order.** Let \(|G|=3072=3\cdot2^{10}\). With normal Sylow
3-subgroup, Schur-Zassenhaus gives at most \(2^{10}b(10)\) groups: for
each complement \(P\), count homomorphisms \(P\to C_2\). With normal Sylow
2-subgroup, conjugate the image of a generator of \(C_3\) into a fixed
Sylow 3-subgroup of \(\mathrm{Aut}(P)\). Its order is at most
\(|\mathrm{GL}_{10}(2)|_3=729\), since the kernel on the Frattini quotient
is a 2-group. Here \(|X|_p\) is the \(p\)-part. These two sectors may
overlap; adding them is safe for an upper bound.

Otherwise there are three Sylow 2-subgroups. Their permutation image is
\(S_3\): a transitive image of order three would have a normal Sylow
2-kernel. The kernel \(K\) has order 512. Write \(d=d(K)\le9\). The
outer action \(S_3\to\mathrm{Out}(K)\) takes the 3-cycle to an element
\(\alpha\) nontrivial on the Frattini quotient. Otherwise the split
preimage of \(C_3\) is \(K\times C_3\) (the automorphism kernel on the top
is a 2-group), so its characteristic Sylow 3-subgroup is normal in \(G\).
Conjugacy therefore leaves at most \(A_d=|\mathrm{GL}_d(2)|_3\) choices
of \(\alpha\), and \(d\ge2\).

For fixed \(\alpha\), the image of a transposition inverts \(\alpha\).
It suffices to count possible involutions in one Sylow 2-subgroup of
\(N_{\mathrm{Out}(K)}(\langle\alpha\rangle)\). To see why this works
even with \(\alpha\) **fixed**, conjugate the involution into that Sylow;
if the conjugator inverts \(\alpha\), multiply it on the left by the
conjugated involution. The composite fixes \(\alpha\) and gives the same
conjugated involution. On the top the module is a fixed \(u\)-space plus
\(\mathbf F_4^r\), \(u=d-2r,\ r\ge1\). The centralizer has order
\(|\mathrm{GL}_u(2)||\mathrm{GL}_r(4)|\); the normalizer has at most
twice that order. In the kernel there are at most \(2^{d(9-d)}\) choices,
by choosing the images of \(d\) generators within their Frattini cosets.
Passing to outer automorphisms cannot enlarge this kernel.

For fixed outer action, extensions, if any, form a torsor for
\(H^2(S_3,Z(K))\) with the indicated action. Restriction to a subgroup
of order two is injective by restriction-corestriction (index three).
Cyclic cohomology bounds the number of choices by \(|Z(K)|\le512\).
Thus the cost per kernel is at most

\[
 M_d=512\, A_d\,2^{d(9-d)}
 \max_{1\le r\le d/2}2^{1+\binom{d-2r}{2}+r(r-1)}.
\]

The maximum over \(2\le d\le9\) is 2087354105856 at \(d=8\).
No estimate of the number of groups of order 2048 is needed:

\[
\begin{split}
 g(3072)&\le 49487367289(1024+729)+10494213(2087354105856)\\
 &=21905225344632268945\\
 &<1057757010876089922270=E(12)\le b(12).
\end{split}
\]

This proves the pointwise comparison through \(k=12\), including all
smaller orders at that endpoint. It does **not** calculate \(g(3072)\).

## Every odd prime power

Let \(p\ge3\) be prime. For a \(d\)-generator \(p\)-group, peel central
lines inside its Frattini subgroup down to the rank-\(d\) elementary
abelian quotient. Such a line exists in any nontrivial normal subgroup
of a \(p\)-group. At depth \(i\) above that quotient,
\(\dim H^2(P,\mathbf F_p)\le D(d)+di\). Indeed the starting dimension
is \(D(d)\); in the spectral sequence for a central Frattini line, inflation
loses one dimension by transgression, and the other total-degree-two
terms contribute at most \(d\) and 1. Hence each step increases the cap by
at most \(d\) and does not change rank. Counting all central-extension
classes therefore bounds \(g(p^b)\) by
\(\sum_{d=1}^b p^{bd(b-d)/2}\le b\,p^{b^3/8}\).

One can tighten the first step at odd \(p\): its class is an alternating
form and a linear form on \(\mathbf F_p^d\). There are at most
\(1+\lfloor d/2\rfloor\) alternating ranks and \(p^d\) linear forms
after fixing the alternating representative. Replace the initial
\(p^{D(d)}\) by \((1+\lfloor d/2\rfloor)p^d\) when \(d<b\); the
elementary abelian case contributes one. Later steps are unchanged.

At the least endpoint \(b\le2k/3\), since \(3^2>2^3\). Thus
\(\log_2 g(p^b)\le\log_2 b+k^3/18\). For \(k\ge27\),
\(Q(k)-k^3/18=k^2(k-24)/54\ge k\ge\log_2 b\).
For \(k\le26\) the two oracles cover every odd \(p^b<2^{26}\) with
\(b\ge2\) (1165 pairs, \(p<8192,\ b\le16\)). They use the exact table
through 2047 and the smaller of the two extension bounds thereafter.
For \(b=1\) there is only the cyclic group.

## Every other odd order

Here is an independent way to close the finite gap in the odd-order
result. It uses the odd-order theorem and a coarse chief-series count;
it does **not** use the difficult 2-group orbit estimates in Heugh.
The Sylow-module counting idea is also used in his Appendix C.

Let \(n=\prod p_i^{a_i}\) be odd, \(s=\sum a_i\), \(t=\#\{p_i\}\).
All groups of this order are solvable. Build one from the trivial group
by adding irreducible elementary abelian chief factors. Encode their prime
atoms as an ordered word, marking the cuts between consecutive layers.
There are at most \(W=2^{s-t}s!/\prod a_i!\) choices: changes of prime
are mandatory cuts and there are at least \(t-1\) of them.

Suppose a layer of dimension \(e\) in characteristic \(p\) is added to
\(H\). For each earlier prime \(r\ne p\) not dividing
\(|\mathrm{GL}_e(p)|\), factor out the normal closure of its Sylow subgroup:
every candidate representation kills that subgroup. In the resulting
quotient every candidate irreducible is a quotient of the permutation
module on Sylow \(p\)-cosets. Indeed its restriction to the Sylow subgroup
has a nonzero fixed vector; its translates span the irreducible module.
Hence there are at most the coset index divided by \(e\) distinct types,
by counting composition factors. Each earlier retained \(r\)-atom costs at
most a factor \(r\le\min(r,p)^e\), since \(r\mid p^j-1\) for some \(j\le e\).
Assign this cost to its \(e\) pairs with the current atoms. No unlike
pair is used twice.

At a stage where \(|H|_p=p^v\), write \(P\) for its Sylow \(p\)-subgroup.
The extension class injects under restriction from \(H^2(H,M)\) into
\(H^2(P,M)\), since the index is invertible on the coefficients.
The module \(M\) has a \(P\)-flag with \(e\) trivial one-dimensional
factors, so the dimension is at most \(eD(v)\). Here
\(\dim H^2(P,\mathbf F_p)\le D(v)\) follows by induction using a central
line: the three spectral-sequence terms contribute at most
\(D(v-1),v-1,1\). Charge the new atoms \(D(v),\ldots,D(v+e-1)\);
this can only overpay. Summation over a prime of multiplicity \(a\) gives
\(\sum_{h=0}^{a-1}D(h)=(a^3-a)/6\). These estimates apply at every
choice of the preceding group, so multiplying and summing over words gives

\[
 g(n)\le W\prod_i p_i^{(a_i^3-a_i)/6}
                 \prod_{i<j}\min(p_i,p_j)^{a_i a_j}. \tag{1}
\]

**Infinite tail.** Put \(z_i=a_i\log_2 p_i,\ Z=\sum z_i\), and
\(c=24/361\). Since \(3^{12}>2^{19}\), the logarithm of the single-prime
product is at most \(c\sum z_i^3\). Label occurrences of each prime in order;
one comparison bit per unlike atom pair determines the word. The pair
charge in (1), including this bit, is at most
\((10/9)\sum_{i<j}z_i z_j\), since every prime log exceeds \(3/2\).
Cuts cost at most \(s\). Now
\(Z^3-\sum z_i^3\ge2Z\sum_{i<j}z_i z_j\); if \(Z\ge9\),
\(2cZ\ge10/9\). Therefore \(\log_2 g(n)\le c Z^3+s\).
At the least endpoint \(k\ge61\) this is at most \(ck^3+2k/3\le Q(k)\).
The last inequality reduces to \(74k^2\ge4332k+6498\), true at and
above 61 since \(74k\ge4514\) and \(182k\ge6498\).

**Finite gap.** The endpoint check already handles \(k\le12\); suppose
\(13\le k\le60\), \(t\ge2\). There is no reason to enumerate the integers
up to \(2^{60}\). Sort the multiplicities \(a_i\) in decreasing order
and let \(\pi_i=3,5,7,\ldots\). The least odd order of that shape is
\(\prod\pi_i^{a_i}\) by rearrangement. Discard a shape at endpoint \(k\)
only if even this minimum exceeds \(2^k\).

For the others use \(\min(p_i,p_j)\le\sqrt{p_i p_j}\) in (1) and raise
to the sixth power. Set \(C_i=a_i^2-1+3(s-a_i)\), \(C=\max C_i\),
and sort the penalties \(a_i(C-C_i)\) in decreasing order \(w_i\).
Again by rearrangement,
\[
  g(n)^6\le W^6\prod_i p_i^{a_i C_i}
     \le {W^6\,2^{kC}\over\prod_i\pi_i^{w_i}} .
\]
This last denominator is a **lower** bound on the true penalty for
*every* assignment of actual distinct primes; the primes minimizing the
order need not be those minimizing the penalty. The endpoint budget is
\(E(k)^6\) through 26 and \(2^{\lfloor6Q(k)\rfloor}\) thereafter.
The two integer traversals cover **77,574** shape/endpoint pairs. The
smallest floor of the binary log of budget divided by upper bound is
**15** (at \(k=14\), shape \((7,1)\)); no case failed. `odd-bands.json`
records the coverage, minimum slack in bits and a minimizing shape per
endpoint. Together with prime powers and the tail, this covers all odd
orders. The use of Feit-Thompson here matters: applying the same
elementary-abelian chief-layer count to arbitrary even orders would be false.

## Verification boundary and reproduction

Run `bash replay.sh` in this directory. Oracle A uses product formulas,
the OEIS table plus Horn above it, and a recursively pruned shape tree.
Oracle B uses Gaussian Pascal recurrence, a factored Sylow valuation,
Horn's solvable/nonsolvable fields throughout, and unrestricted integer
partitions filtered by size. The two implementations import no code from
each other or from Heugh. They share the mathematical specification and
some external catalogue data, **not** independent classifications of the
groups. The mixed-odd stage reads the frozen endpoint data checked by both
first stages.

`certificate.json` records the block maxima, exceptional bound, per-rank
costs, requested cofactors, endpoint supplies and prime-power comparisons.
Its SHA-256 is `e18167f2db3a6f72cf2e0822d492ff3877e0e11be6166320a19896b6a82cea72`;
the odd-band digest is `37cb8f48dfb7b0e17093ef31fc89ed336b99cf167d72d6cd4dd0b7d2ace62a4d`.
Both outputs agree byte for byte under isolated plain Python, `-O`, and
`-W error`, all with `-B`. All 32 in-memory algorithm mutations are
detected; these are tests of the local counting software, not tests of
32 mathematical conjectures. `parity.log` records the run. Local core
code uses integer arithmetic, no true division, no floats and no bare
assertions. The unmodified external ZIP is **not** that code: it uses
Python assertions, and an optimized run of it is not a proof check.
The local replay runs in a read-only PID namespace with `--die-with-parent`
and `timeout -k 5` watchdogs.

The exact deposit is preserved as `heugh.pdf` and `supplement.zip` (both
match the publisher checksums in `zenodo.json`); `heugh.txt` is searchable.
Source tables: `A000001.txt` and `horn.json`, SHA-256 beginning
`54358f9bf587` and `cd157b854259` respectively. OEIS data and Horn's
[raw JSON](https://groups.quendi.de/gap/grps.json) are documentary inputs;
the exhaustive comparisons do not regenerate multiplication tables.

**External replay.** I ran all ten unmodified arithmetic checks individually,
with assertions enabled, in networkless PID namespaces. All ten exited zero
and their outputs match the author's recorded sections line for line after
normalizing line endings (`certificate_run_logs/replay_comparison.log`).
I also ran the unmodified `catalogue.g`, using SmallGrp 1.7.0 and a
checksum-verified, temporarily extracted Arch GAP 4.16.1-1 package (runtime
banner `4.16dev`). It returned zero and reported **all Small Groups Library
and simple-group inputs match**, including the small quotient inventories;
see `certificate_run_logs/catalogue.log`. These are replays of the
author's checks, not additional independent oracles. All helpers finished;
the temporary extraction trees were removed, with no child processes or
Python caches left behind.

**Lean.** `Finite.lean` checks with Lean 4.37.1, without `sorry`.
`exceptional_budget` proves the numerical comparison at 3072; `next_block`
proves the dyadic extension step given its count hypotheses; `odd_tail`
proves the cleared-denominator inequality for every \(k\ge61\).
It does not formalize the group-extension bounds, the correctness of the
catalogue, or the main theorem. The upstream declaration with `sorry` is
kept separately as evidence, not counted as a checked proof.

The local proof still lacks a uniform argument for even non-dyadic
orders with least endpoint \(k\ge13\). In that range the exact universal
conclusion is attributed to the prior preprint; neither asymptotic
theorem, nor a green certificate replay, nor the local Lean lemmas are
substitutes for checking its structural group theory.
