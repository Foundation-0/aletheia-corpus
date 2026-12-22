**VERDICT: `PASS_WITH_SCOPE_TIGHTENING`**

No fatal mathematical gap found in the stated main theorems. The package establishes neither \(c_3>0\) nor \(c_3=2-\sqrt2\), as correctly acknowledged.

### Sharp Hub Lemma & `l = 2` Limit Rigor Check

- **Theorem 12 passes.** The Rayleigh quotient, residual estimate, compression comparison, fractional Ky Fan bound and scalar optimization are correct for \(D\ge1,\ 1\le k\le n-1,\ a>\nu_k\), including disconnected graphs.
- The \(O(D^{-2})\) conclusion requires bounded \(\kappa\) and uniform positive spectral separation. Remark 12d correctly demonstrates genuine \(\Theta(D^{-1})\) loss without separation.
- Corollary 12a correctly guards \(D\ge m+2\). For \(D\le m+1\), its simplified denominator is unusable. The reported thresholds \(20,28,38\) check out.
- **Theorem 10 passes.** The covering-clique characterization, minimal-support classification, isolated-vertex reduction, exceptional quotient polynomials, interlacing and four peeling arguments are sound.
- Reproduced all 14 exceptional triples and 3,230 surviving tuples, with respective certified minima \(47/64\) and \(29/32\). Every surviving tuple passed the omitted-eigenvalue comparison.
- Corollaries 10a–10b follow correctly, including the \(c_3=c_2<2-\sqrt2\) cone-attainment case.
- **Round 1 passes.** The identities, cograph induction, \(c_1=1\), witness rate, universal bound, compactness subsequence argument and \(\ell\le1\) classification withstand review. No unjustified limit interchange found.
- **Peer 1 passes.** The projection argument gives \(-k^{3/2}\), the fourth-degree cutoff is \(<39\), and \(<19\) remains conditional. The regular-graph bound and \(C_5\) exception are correct.
- The tree bound and use of \(\mathrm{gap}_2\ge0\) agree with [HMT (2010)](https://www.sciencedirect.com/science/article/pii/S0024379509001712).
- **Theorem 13 passes.** Zero extension, deletion averaging, normalized monotonicity and padded-spectrum descent are justified.

### Exact Lean Scope

Both Lean 4.36.0 and 4.37.1 compiled successfully. All 41 axiom reports contain only subsets of `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, custom axioms, `native_decide`, or materially vacuous hypotheses found.

- **R1:** Five gap bookkeeping identities, cubic expansions/evaluations and rational positivity, abstract integer `Profile` induction, integer-gap and sharpness arithmetic, two star identities.
- **P1:** SOS identity and specialized integer inequalities, square nonnegativity, peeling quadratic, regular identity and three comparisons, pentagon identity, three limit-polynomial evaluations.
- **R2:** `sharp_hub_shift`, `sharp_hub_error`, `hub_scalar`, `star_rayleigh`, `descent_step`.
- No graph or matrix formalization, spectral inequalities, ordered-root proofs, compactness theorem, or finite enumeration certificates. `gap_is_least_root` proves only an integer identity under an assumed sum.

### Concrete Issues / Tightening Required

- **P0 — None found.**
- **P1 — Reproducibility.** Section 8's external C++ program and log are absent. `--cert-file` validates summaries and counts without independently certifying the larger spectral computations. My separate in-memory enumeration confirmed the reported bounds through \(n=10\), including 65,979 split-graph minimal-support cases.
- **P1 — Overclaim.** Python line 749 omits the non-split-blow-up hypothesis. For \(H=K_3,\Delta=0\), \(\Phi_2=0\). Theorem 10 itself states the necessary hypothesis.
- **P2 — Verification count.** This snapshot produces **329,910**, not 315,638, checks. All three execution modes gave byte-identical output. No silent floating-point arithmetic or optimization-sensitive assertions found.
- **P2 — Limit terminology.** Theorem 6b is one-sided. For one hub, \(H=K_2,\Delta=(1,1),\ell=2\), the blow-ups have gap \(3\), while \(\Phi=4\). Compactness remains valid.
- **P2 — Cone equality.** Section 12 line 413 should distinguish the tied case \(a=\nu_k\), where the displayed fraction can be \(0/0\). The cone identity independently supplies equality.
- **P2 — Evidence scope.** The 579 hub comparisons certify only 481 cases. The 1,472 peeling tests establish non-violation only. Exact descent covers \(N=7,\ k=2,3\), despite the broader skip message. The larger Section 13 runs remain floating-point evidence only.

No files were modified.
