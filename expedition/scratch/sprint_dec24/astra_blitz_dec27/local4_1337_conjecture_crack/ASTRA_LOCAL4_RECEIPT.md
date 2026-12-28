# Exact thresholds for restricted addition

**N1.** For every $m\ge0$, a positive integer basis of least ordinary order $5+m$ has least distinct order $K_m$, where $b_0=26$, $K_0=35$, $b_{m+1}=b_m(b_m+1)/2$ and $K_{m+1}=K_m+b_{m+1}$. Every finite change among positive integers preserves both minima.

All smaller distinct orders together miss arbitrarily long intervals. Each order from $K_m$ onward covers every sufficiently large integer. At ordinary orders 5 through 8 the thresholds are **35, 386, 62,162 and 1,908,230,138**.

## Lineage and prior work

The read-only snapshot of 1337isnot1337/solved-conjectures at `5b4563d39` includes the Hegyvári–Hennecart–Plagne block proof in `results/hhp-restricted-sumset-gaps` and its formalisation at `1d21a93ff`. Cinna Davis and collaborators combined growing blocks with Leo Gao’s mixed radix construction. The inventory covers 343 ranked entries and all 564 result directories.

The [comparison](deliverable/REPORT.md) distinguishes the bounded gap problem from restricted order in Erdős 338. The new bound $K_m\ge2\cdot13^{2^m}$ strictly improves the snapshot’s $2^{2^m+m}+1$. The exact maximum over all bases and worldwide priority remain unestablished.

## Why peel (procedure 27)

Repeated sums reuse large terms. A distinct sum can use each only once, displacing a small term. Charging only the excess gives the exact threshold. A digit of radix $r$ sends surplus $b$ to $rb-r(r-1)/2$. The choice $r=b+1$ maximises both surplus and threshold through every depth from this seed. [Proof](deliverable/FINDINGS.md)

## Verification

- Single-threaded C++ at `-O3` and two independent [exact checks](deliverable/evidence/finite.txt) agree on the unique optimum among 178,365 seeds. All six Python runs returned 0 in the three requested modes.

- The [Lean 4.37.1 log](deliverable/evidence/lean.txt) matches the sealed source hash. Only `Init` is imported. Both `lake build --wfail` and fresh kernel replay returned 0. All 11 axiom reports use only standard axioms. No proof holes or custom axioms.

- The build and replay ran under a 470 MiB cgroup limit. An earlier unscoped checker help query started an unintended replay above 500 MiB and was stopped. The sealing run reused the successful scoped logs.

- [Prose checks](deliverable/evidence/prose.txt) passed for all three documents with zero failures and warnings. Both cache directories are absent. [Checksums](deliverable/SHA256SUMS) passed 25 of 25.

Manifest SHA-256 is `0a0f2f02ce0be257f7008222e63e480f95ef3613069ddd862d220a8483c4fb86`.
