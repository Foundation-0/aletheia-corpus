# Odd-girth bipartization, positive-difference and Brouwer k=3 status (PRs 307 to 310)

Erdos Problem 23 (k=2) stays open. Nothing below settles it.


- PR 307: exact small-n positive-difference certificates with zero-import Lean 4 bounds. Open for review. Lean bounds are kernel-checked by the PR's own CI. Certificates are exact computation.

- PR 308: non-split Brouwer k=3 stability and exact descent study. Open for review. Lean file plus an exact verifier. The PR README states the scope.

- PR 309 (commit 1b0c483d36901ba8de97d1b3a0913701347383f0): Lean 4 kernel-checked odd girth at least 7 gives D_2 <= N^2/49, sharpness on C_7 blow-ups, and the N^5/60000 pentagon bound. Includes verify_erdos23.py, which holds the order-6 obstruction (exact computation, implemented row family only).

- PR 310 (commit 3d77f612e5812e7621a3790a53234f0ef7e55f75): self-contained exact verifier probe_erdos23_neighbors.py (sha256 57a2a324...26cb) and ERDOS23_NEIGHBORS_CERT.json (sha256 d7747cd7...7ed1). Exact rational certificates: odd girth at least 9 gives N^2/81, plus the N^5/50500 pentagon threshold, the 2/5 trade-off slope and the stability constants 650 and 2942.

Honest status:

- Kernel-checked: k=3 bound and C_7 sharpness, N^5/60000 pentagon bound (PR 309).

- Exact rational certificate, not kernel-checked: k=4 bound, N^5/50500, slope 2/5, stability solves, 19-graph screening (PR 310). Verifier passes in three execution modes and rejects 56 of 56 tampered variants.

- Written proof from certified bounds: equality classification and edit distance O(eps^(1/3) N^2).

- Open: k=2, k>=5, the linear edit-distance rate and the optimal exponent.

A standalone preprint draft with these attributions and exact verification receipts is staged for review.
