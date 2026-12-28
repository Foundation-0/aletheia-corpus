# Paper 7 square arrangement | Sealed

For counts $n_i$ the least side is $\lceil\sum_i\lceil2\sqrt{n_i}\rceil/2\rceil$. The sharp guarantee on an existing square is $\sum_i\sqrt{P_i}\le\sqrt3/2$. Counts $(3,5)$ fail on side four despite strict room in the root sum. One pair of ignored binary digits gives $(12,20)$ on side eight and succeeds.

The [report](deliverable/REPORT.md) identifies the source at lines 3908–3942, records its SHA-256 and gives the padding equivalence. The [findings](deliverable/FINDINGS.md) separate the source construction and elementary deductions from the N2 candidate. Priority remains unverified.

| Check | Evidence |
| --- | --- |
| Lean 4.37.1, only `Init` | [Saved build and fresh replay](lean-next.log) passed with `lake build --wfail`, 84/84 named theorems axiom-free and `leanchecker --fresh` exit 0. The saved names match the unchanged proof. |
| Independent exact checks | [Six runs](oracles.log) matched byte for byte on 4,845 profiles and 82,365 decisions. No floating literals or bare assertions. |
| Public prose | [Strict checks](prose.log) passed for all three documents with zero failures and zero warnings. |
| Inventory | [13/13 hashes](seal.log) passed. No build or bytecode caches remain in the package. |

The successful Lean check ran under a 480 MiB memory limit with two CPUs and a measured scope peak of 175,280,128 bytes. An earlier exploratory checker run exceeded 500 MiB in process RSS, which includes mapped files. The scope figure measures memory charged to the capped run.

[Replay](deliverable/replay.sh) · [Proof](deliverable/lean/BlockSquare.lean) · [Manifest](deliverable/SHA256SUMS)

Manifest SHA-256 `574943934dc7f874e6bd06112f53e724fadff5a4fb1c88c192282efb4e68604b`
