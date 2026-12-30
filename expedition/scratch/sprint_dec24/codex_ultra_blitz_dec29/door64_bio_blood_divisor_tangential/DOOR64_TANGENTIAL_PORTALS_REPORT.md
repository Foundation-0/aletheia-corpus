# Door 64 · Tangential portals

**Main finding — N1 / OBSTRUCTION.** For the divisor question in Remark 4.3, the best factor **uniform over prime powers** is exactly **1**, even for arbitrarily high dimension, a single rational pole, full field generation and degree divided by genus tending to zero. At fixed $q=16$, any universally valid field-specific factor is below $17/15$, improving the repository's obstruction of 12. A separate finite bound below has equality under a specified principal-divisor hypothesis.

N0 denotes a source finding or reproduction. N1 denotes an independently derived result or implemented certificate, with no literature-priority claim. OBSTRUCTION marks a failed hypothesis or transfer. UNREACHABLE describes unavailable material. No bioRxiv response established a challenge, so BLOCKED_ANTIBOT would be inaccurate.

## A · Function fields and Boolean circuits

**N0.** Both primary PDFs returned HTTP 200. [Ben-Aroya and Ta-Shma](https://theoryofcomputing.org/articles/v009a005/v009a005.pdf) matched the repository digest. The [pinned target](https://github.com/kolinhuang0427/open-math-results/tree/a33debc2ff7e6f86ec239e41ce8499b16edfd7e2/targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound) reports a disproof, with no external peer review claimed. Among 1,854 target records only this one names v009a005. Its two same-volume siblings concern group-action uniformity and distribution clusterability. See `receipts/math.json:1-39` and the three recorded `TARGET.md` files at lines 27–44, 19–44 and 49–56 respectively.

**OBSTRUCTION.** The map is a space of sections → evaluation at rational places → a linear code. Neither counting integer factors nor choosing a prime cutoff represents that operator. The argument uses pole degrees, Frobenius and linear dimension. See `sources/toc.txt:430-459,692-724,943-948`.

### Sharp factor and finite equality

Write $N$ for the rational point count and $K=\dim L(G)$. The paper asks whether $K>\ell$ can force $N\le(q+1)\deg(G)/f(\ell)$ with $f\to\infty$.

**N1.** Start with $z_0=x$ over $\mathbb F_q(x)$ and adjoin $z_i^q-z_i=(x^q-x)z_{i-1}$. All finite rational fibers split and infinity is totally ramified. At level $i$ use the unique pole $P$ and $G=dP$. Distinct pole residues give
$$d=1+q+\cdots+q^i,\qquad K=i+2,\qquad N=q^{i+1}+1=(q-1)d+2,\qquad 2g=i q^{i+1}-d+1.$$
The basis $1,x,z_1,\ldots,z_i$ generates the field. Thus $d/g\to0$ at fixed $q$, while $(q+1)d/N<(q+1)/(q-1)$. Taking $q$ arbitrarily large proves uniform sharpness using Lemma 4.2. Even $\varepsilon\sqrt q\to0$ is possible with $\varepsilon=d/(N-1)$ and $q=4^i$. **Open Problem 4.7 remains unresolved**. The construction does not supply dimension of order $\sqrt q$ at degree of order $q$.

**N1.** When the other $y=N-1$ rational places are precisely the simple zeros of $h$ with only pole $yP$, the linear map $f\mapsto(f^q-f)/h$ loses at most one dimension per step. Iteration gives $y(1+\cdots+q^{K-2})\le q^{K-1}d$. This tower attains it. For $q=16,i=2$ the witness has $(d,K,g)=(273,4,3960)$.

| Bound for that witness | Maximum permitted $N$ |
|---|---:|
| N0 · Lemma 4.2 | 4641 |
| N0 · Inverted Griesmer inequality | 4369 |
| N1 · Principal divisor of the affine points | **4097**, attained |

See [proof and quantifiers](DIVISOR_PROOFS.md) lines 5–44 and `verify_divisor_kannan_exact.py:34-158,320-482`. There were 346 parameter checks, with independent residue enumeration in 77 cases. Shifting the final equation by 1 preserves its pole order and changes each tested affine fiber from 16 points to zero. No general fixed-field optimum is inferred from the extra principal-divisor condition.

**N0 / N1.** The repository arithmetic was replayed independently, including both genus parities, two presentations of the field of order 16, the split-fiber tests and small-bias examples. Using every guaranteed split place lowers 12 to $34/3$ within its construction. Its second theorem's closure-preserving multiplier drops from 3 to 2. The [coding supplement](TOC_BOUNDS.md) lines 5–43 covers the published construction, comparison bounds and the shifted Castelnuovo estimate. It derives a $1/64$ constant multiplying Theorem 4.1's minimum for $K\ge2$, binary extension fields and $0<\varepsilon\le1/2$. **OBSTRUCTION.** With $K=1$ the literal designed-parameter statement fails on a Hermitian family. The census of 4,095 nonzero linear forms certifies Griesmer equality for $[65,3,60]_{16}$. A matched coordinate permutation increases the maximum zero count from five to seven. See `verify_divisor_kannan_exact.py:485-659`.

### The scaled Kannan sketch

**N0.** The [December 2026 sketch](https://math.hawaii.edu/~bjoern/scaled-kannan.pdf) counts circuits → finds the first missing truth table by extendible prefixes → evaluates its bit. Put $a=\lceil\log_2 n\rceil$, $s=2^{a^2}$. Under **P = NP** it gives a language in deterministic $n^{O(\log n)}$ time with slice complexity exceeding $s$ for every $n\ge256$. The two uses of the assumption are Hard in coNP and then Ext in NP. **OBSTRUCTION.** The paper contains no lattice basis, packing, covering-radius or shortest-vector operator.

**N1.** The original $2a^2$ input bits fit continuously from 98. Counting minimal circuits modulo internal gate labels gives $\log_2 F(m,s)<s(\log_2 s+3/2)$ for $s\ge2049$, $1\le m\le s/128$. The shorter table fits continuously from **42**, with failure at 41 for this count. This changes the construction's starting slices. It neither establishes P = NP nor computes the large missing tables. Two independent two-input enumerations find the first missing table 0110 at three gates and none at four. See `sources/scaled-kannan.txt:17-129`, [counting proof and conditional E consequence](SCALED_AUDIT.md) lines 47–118 and `verify_divisor_kannan_exact.py:161-317`.

## B · Blood and the rational verifier

**N0.** [Blood dev at 84fd4b0](https://github.com/anomalyco/blood/tree/84fd4b063bcdd97e1305e833da76d99f8473705e) checks typed BIR, integer range facts, proof obligations and ownership. Its arithmetic `Aff` has one root. Service providers and failure rows motivate declared operations. See `sources/blood/compiler/prove/verify_bir.blood:6-23`, `kernel.blood:339-355` in the same directory and [source audit](BLOOD_AUDIT.md) lines 9–29. Git advertised 466 heads. Four additional branch tips were inspected, including two pinned open PRs. **UNREACHABLE.** GitHub returned 200, 200, then 403 on open-PR pagination. The inventory stops at 200 PRs.

**N1.** The independent straight-line Python IR maps instructions → shared rational affine forms, linear maps, effects and input origins → checked output contracts. It enforces permissions, live loans, single-use mutable versions and one-shot Reader resumptions. Interval Newton checks zero exclusion and root retention. Finite rational semantics exclude NaN and infinity. IEEE rounding and arbitrary handlers are outside the model.

| Certificate or limit | Evidence in `tensor_continuum_absint.py` |
|---|---|
| N0 · Box adjunction, order, widening, narrowing and correlated products | 31–198, 709–774. Includes 6,561 explicit product witnesses |
| N1 · Reflection preserves mass and energy. Periodic upwind preserves positivity and mass, with squared gain $1/3$ on centered data | 236–418. A row rearrangement breaks mass |
| N1 · Damped Cayley spin step preserves $S^2$ and has gain at most $2/3$ for $z\ge999/1000$. Quaternion Cayley on $S^3$ has gain 1 | 421–508. OBSTRUCTION · fixed poles forbid global strict contraction |
| N1 · Harmonic BAOAB with shared noise has weighted gains 1 and at most $943/1000$ over one and two steps | 511–603. The two-step test fails at $942/1000$. Energy has a thermostat balance |
| N1 · Two isolated metric roots. On $[15/8,4]$, $f\in[1/225,33/64]$ and curvature $K\ge1351/131072$. Transport flux lies in $[1,2]$ | 606–706. A shifted interval crosses the outer root |

[Soundness arguments and model assumptions](ABSINT_PROOFS.md) lines 5–51 distinguish proofs from finite controls. **N0 · uncompiled_source.** `RationalAbsIntSoundness.lean:12-105,148-289,294-515` gives pure Init statements and proofs for the lattice, rational arithmetic, conditional Newton retention and affine transfer. The 53 theorems have had textual inspection only. No Lean compiler or kernel checker ran. The source does not formalize the Python implementation or real-analysis premises.

## C · Metadata only

**UNREACHABLE.** The single [v2 PDF](https://www.biorxiv.org/content/10.64898/2026.05.12.724527v2.full.pdf) GET ended after 45,001 ms with curl 28, zero bytes and **no HTTP status**. No retries. **N0.** The [official API](https://api.biorxiv.org/details/biorxiv/10.64898/2026.05.12.724527) returned 200 for *Explainable universal approximation through networks of manifolds*, v2 dated 2026-12-24. Its JATS link returned an ordinary 301 then 200 with only front matter and a matching abstract. No challenge was bypassed. See `receipts/biorxiv.json:5-75` and `verify_biorxiv_audit.py:41-129`.

**N1 · Synthetic test only.** The abstract conditions approximation on prediction-sufficient adjacency and delays. For finite histories → projected keys → scalar lookup, the optimal uniform error is half the largest within-key target range. Holding key and target frequencies fixed, swapping one lag changes this error from 0 to $1/3$. Exchanging the target lag reverses the outcome. This tests a necessary information condition. It verifies no paper-level theorem, state-count comparison or biological mechanism. See `verify_biorxiv_audit.py:132-203`.

## N0 · Reproduction

Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py`, then `sha256sum -c SHA256SUMS`. The runner writes `R4.txt`. All nine child runs passed with byte-identical outputs across the requested modes for each verifier. The runner itself produced identical logs in all three modes. There are zero bare assertions and 102 rejected mutations per complete suite including seven harness controls. See `R4.txt:1-38`. The manifest includes authored code, notes, receipts and the log. Raw source trees and the pre-existing workspace log are excluded.
