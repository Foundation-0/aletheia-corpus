# Six locally verified CSS frontier candidates

**29 December 2026 · CPU only · Local review package**

The strongest result is **`[[76,13,5]]` at check weight five**. With `n ≤ 76`, `d ≥ 5` and `w ≤ 5`, the largest published CSS dimension in the audited board was 11. The new entry encodes 13. Both existing weight-five codes at exactly `n = 76, k = 13` have distance four. At fixed length and dimension the change raises `kd²/n` from 2.736842 to 4.276316, a **56.25%** increase. The new circuit uses 63 flags and 12 CNOT slots per cycle.

**`[[21,9,3]]` uses six CNOT slots and two planar wiring graphs.** It reduces the 25-site single-layer CSS implementation at the same dimension, distance and check weight to 21 sites. The staged circuit takes six CNOT slots per cycle against ten in the 25-site memory files. Both memory distances are exactly three.

All six candidates advance the pinned [challenge frontier](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/TRACKS.md) in the trusted local gate. They remain ahead under a second comparison against the latest checked main branch, all open entries and the other five candidates. These are **repository-relative Pareto results**. Global priority and literature novelty remain unverified. No remote branch, issue or pull request was created.

[Review ZIP](submission_pack.zip) · [Inspect schedules interactively](schedules.html) · [Six separate patches](patches/) · [PR titles and bodies](drafts/) · [Staged tree](pr_staging/) · [Package hashes](SUBMISSION_SHA256SUMS) · [Full verification transcript](OFFICIAL_VERIFIER_OUTPUT.txt) · [Evidence manifest](SHA256SUMS)

## Resources and exact results

All lengths count data qubits. Planes count planar subgraphs partitioning the Tanner edges. Data layers count the geometric layout submitted to the challenge. A slot is one simultaneous CNOT matching. A memory cycle includes all slots, resets and readouts. The submitted `circuit.rounds` counts cycles. The score is `kd²/n`. Each name links to the actual sparse checks and witnesses.

| Code | n | k | dX / dZ | w | Data layers | Diameter | Wiring planes | CNOT slots | Cycles | Circuit X / Z | kd²/n |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`76-13-5`](pr_staging/codes/76-13-5.json) | 76 | 13 | 5 / 5 | 5 | 2 | 6.245000 | 2 | 12 | 5 | 5 / 5 | 4.276316 |
| [`21-9-3-b`](pr_staging/codes/21-9-3-b.json) | 21 | 9 | 3 / 3 | 6 | 1 | 4.000000 | 2 | 6 | 3 | 3 / 3 | 3.857143 |
| [`18-6-3`](pr_staging/codes/18-6-3.json) | 18 | 6 | 3 / 3 | 5 | 1 | 3.605551 | 2 | 6 | 3 | 3 / 3 | 3.000000 |
| [`21-7-3`](pr_staging/codes/21-7-3.json) | 21 | 7 | 3 / 3 | 5 | 1 | 3.605551 | 2 | 6 | 3 | 3 / 3 | 3.000000 |
| [`9-5-2-b`](pr_staging/codes/9-5-2-b.json) | 9 | 5 | 2 / 2 | 5 | 1 | 3.162278 | 1 | 5 | 2 | 2 / 2 | 2.222222 |
| [`13-9-2`](pr_staging/codes/13-9-2.json) | 13 | 9 | 2 / 2 | 7 | 1 | 3.972002 | 1 | 7 | 2 | 2 / 2 | 2.769231 |

Each code distance has two replayable SAT lower bounds, a separate MILP check and exhaustive independent enumeration. Both memory circuits per code have exact fault distance for the supplied finite experiments and discrete Pauli noise locations. The challenge schema retains its witness-based `upper_bound` labels. The code proofs live in `certs/`. Circuit lower bounds are local results. No claim about a decoder, measured logical error rate, leakage, correlated faults outside this noise model or arbitrary storage time follows.

## What improved

For each candidate, take its own length and check weight as ceilings, and its distance as a floor. The following table maximizes `k` over published CSS entries. The local column uses the candidate’s locality or better. The all-layout column lifts that constraint. The packing column gives the largest total `k` fitting the length across any layout, with repetitions allowed, also counting the other staged entries and all pending claims. No open entry even met the three resource filters in the last audit.

| New entry | Prior local best | Prior all-layout best | Best packing k | New k | Prior smallest n at ≥k and ≥d | Open matches |
| --- | --- | --- | --- | --- | --- | --- |
| [`76-13-5`](pr_staging/codes/76-13-5.json) | [`65-9-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/65-9-5.json) · 9 | [`74-11-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/74-11-5.json) · 11 | 11 | 13 | [`77-14-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/77-14-5.json) | 0 |
| [`21-9-3-b`](pr_staging/codes/21-9-3-b.json) | [`16-6-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/16-6-3.json) · 6 | [`20-8-3-b`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/20-8-3-b.json) · 8 | 8 | 9 | [`24-10-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/24-10-3.json) | 0 |
| [`18-6-3`](pr_staging/codes/18-6-3.json) | [`15-5-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/15-5-3.json) · 5 | [`15-5-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/15-5-3.json) · 5 | 5 | 6 | [`20-6-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/20-6-3.json) | 0 |
| [`21-7-3`](pr_staging/codes/21-7-3.json) | [`15-5-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/15-5-3.json) · 5 | [`20-6-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/20-6-3.json) · 6 | 6 | 7 | [`24-8-3-e`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/24-8-3-e.json) | 0 |
| [`9-5-2-b`](pr_staging/codes/9-5-2-b.json) | [`8-4-2-cc`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/8-4-2-cc.json) · 4 | [`8-4-2-cc`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/8-4-2-cc.json) · 4 | 4 | 5 | [`11-5-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/11-5-2.json) | 0 |
| [`13-9-2`](pr_staging/codes/13-9-2.json) | [`12-7-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/12-7-2.json) · 7 | [`12-7-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/12-7-2.json) · 7 | 8 | 9 | [`17-10-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/17-10-2.json) | 0 |

The packing calculation uses the recurrence `K(t) = max(K(t−1), maxᵢ (kᵢ + K(t−nᵢ)))` over every allowed entry, with `K(0) = 0`. Giving even uncertified entries their claimed distances makes the comparison conservative. The challenge itself restricts the side-by-side test to certified distances. The strongest packing against the 13-site design uses two copies of `[[6,4,2]]`. For the two weight-five distance-three designs, the 18-site code also competes with the 21-site code once both are present.

### Published comparators

CSS unless the type column says otherwise. A dash marks a missing circuit or coordinate declaration. The circuit columns use the older entry’s reported distance and the mean number of distinct CX-bearing TICK intervals per declared cycle from each flattened Stim file. Both bases agree for entries with circuits. The challenge does not rank wiring thickness or CNOT slots, so no wiring-plane count was inferred from an older entry’s data coordinates. The proof column describes the older code certificate.

| Entry | Type | n | k | d | w | Data layers | CNOT slots | Cycles | d_circ | kd²/n | Proof |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`6-4-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/6-4-2.json) | CSS | 6 | 4 | 2 | 6 | 1 | 4 | 2 | 2 | 2.666667 | exact |
| [`8-4-2-cc`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/8-4-2-cc.json) | CSS | 8 | 4 | 2 | 4 | 1 | — | — | — | 2.000000 | exact |
| [`9-4-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/9-4-2.json) | CSS | 9 | 4 | 2 | 5 | 1 | 4 | 2 | 2 | 1.777778 | exact |
| [`9-5-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/9-5-2.json) | CSS | 9 | 5 | 2 | 6 | 1 | 5 | 2 | 2 | 2.222222 | exact |
| [`11-5-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/11-5-2.json) | CSS | 11 | 5 | 2 | 5 | 1 | 4 | 2 | 2 | 1.818182 | exact |
| [`12-7-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/12-7-2.json) | CSS | 12 | 7 | 2 | 6 | 1 | 4 | 2 | 2 | 2.333333 | exact |
| [`15-5-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/15-5-3.json) | CSS | 15 | 5 | 3 | 5 | 1 | 26 | 3 | 3 | 3.000000 | exact |
| [`16-6-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/16-6-3.json) | CSS | 16 | 6 | 3 | 6 | 1 | 10 | 3 | 3 | 3.375000 | exact |
| [`17-10-2`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/17-10-2.json) | CSS | 17 | 10 | 2 | 7 | 1 | — | — | — | 2.352941 | exact |
| [`20-6-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/20-6-3.json) | CSS | 20 | 6 | 3 | 5 | — | 29 | 3 | 3 | 2.700000 | exact |
| [`20-8-3-b`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/20-8-3-b.json) | CSS | 20 | 8 | 3 | 6 | — | — | — | — | 3.600000 | exact |
| [`21-9-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/21-9-3.json) | stabilizer | 21 | 9 | 3 | 8 | 2 | — | — | — | 3.857143 | exact |
| [`24-8-3-e`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/24-8-3-e.json) | CSS | 24 | 8 | 3 | 5 | — | — | — | — | 3.000000 | exact |
| [`24-10-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/24-10-3.json) | CSS | 24 | 10 | 3 | 6 | — | — | — | — | 3.750000 | exact |
| [`25-9-3`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/25-9-3.json) | CSS | 25 | 9 | 3 | 6 | 1 | 10 | 3 | 3 | 3.240000 | exact |
| [`65-9-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/65-9-5.json) | CSS | 65 | 9 | 5 | 5 | 1 | 32 | 5 | 5 | 3.461538 | exact |
| [`74-11-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/74-11-5.json) | CSS | 74 | 11 | 5 | 5 | — | — | — | — | 3.716216 | exact |
| [`76-12-4`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/76-12-4.json) | CSS | 76 | 12 | 4 | 5 | 2 | — | — | — | 2.526316 | exact |
| [`76-13-4`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/76-13-4.json) | CSS | 76 | 13 | 4 | 5 | 2 | — | — | — | 2.736842 | exact |
| [`76-13-4-b`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/76-13-4-b.json) | CSS | 76 | 13 | 4 | 5 | 2 | 37 | 4 | 4 | 2.736842 | exact |
| [`77-14-5`](https://github.com/unitaryfoundation/qldpc-challenge/blob/cd3e7d9291242ddd941e505cedd884623107cfc8/codes/77-14-5.json) | CSS | 77 | 14 | 5 | 5 | — | — | — | — | 4.545455 | exact |

The [d-only pair audit](receipts/76-13-5/peer-audit.log) used seeds 51 and 52, two million trials per seed and pair depth ten. It reproduced five for the child and four for each 76-site comparator. The official decision was `credible`. The parent `[[77,14,5]]` has one more site and one more logical qubit. The child trades those resources. The existing `[[9,5,2]]` entry has weight six and the new one has weight five. The prior `[[21,9,3]]` is on the separate general stabilizer board. Both staged suffixes `-b` carry `known_parameters`.

There is no global `k = 11` limit at weight five. Even `[[76,12,4]]` exists. Among the published CSS entries with `w ≤ 5`, `[[756,378,2]]` achieves `k = 378` and `[[720,60,13]]` achieves `kd²/n = 14.083333`. The best published single-data-layer scores in the `w ≤ 5` and `w ≤ 6` slices are 3.555556 and 6.250000. The bilayer `w ≤ 6` maximum is 32.000000. None of these aggregate score maxima is claimed here. Weight five falls in the official `weight-6` class. The 13-site weight-seven entry falls in `weight-8`.

## Pin, live audit and prior work

- The clean shallow [upstream snapshot](https://github.com/unitaryfoundation/qldpc-challenge/tree/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6) is `ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6`. It has 12,083 entries including 9,203 CSS. The pinned [CONTRIBUTING.md](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/CONTRIBUTING.md), [submission guide](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/SUBMIT.md), [schema notes](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/schema/SCHEMA.md), [code schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/schema/code.schema.json), [certificate schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/schema/cert.schema.json), [verification programs](https://github.com/unitaryfoundation/qldpc-challenge/tree/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/verify) and [CI workflow](https://github.com/unitaryfoundation/qldpc-challenge/blob/ccf36657ffbaedd7c00b2c0e1eab6813fe4b9be6/.github/workflows/verify.yml) are preserved in [the checkout](upstream_qldpc_challenge/) with [SHA-256 digests](audit/pinned-files.sha256).
- The [last checked main commit](https://github.com/unitaryfoundation/qldpc-challenge/tree/cd3e7d9291242ddd941e505cedd884623107cfc8) is `cd3e7d9291242ddd941e505cedd884623107cfc8`. At 2026-12-29 17:18:35 UTC the main snapshot contained 12,088 entries including 9,207 CSS. See [intervening commits](audit/final/changes.txt), [file changes](audit/final/diff.tsv) and the [latest table](audit/final/board.csv). All six patches apply to both snapshots. Between the snapshots, #19037, #19038, #19040, #19041 and #19042 added data files. The validator, workflow and schema hashes are unchanged. All official verification described here is pinned to the first commit. A later merge or submission can alter the frontier.
- The exact command `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --limit 50` produced [the initial list](audit/pr-list.txt) and [the final list](audit/final/pr-list.txt). A separate `--state open --limit 1000` query captured every open head SHA and the changed code blobs at those heads. The [snapshot check](receipts/snapshots.log) bound all downloaded code bytes to the Git blob IDs in the PR file lists and checked board membership against the Git trees. The audit treated all claimed distances as attainable and did not execute code from pending branches. See [initial board](audit/board.csv), [pinned comparison](audit/comparison.json), [current comparison](audit/final/comparison.json), [pending claims](audit/final/pending.csv) and [comparison program](audit/comparison.py).
- [Foundation-0/math0#448](https://github.com/Foundation-0/math0/pull/448) covers CSS holonomy and universal scheduling obstructions. Its seven-slot bound applies to universal two-block (3,3) label schedules. This six-slot incidence construction uses a specific cyclic graph, three data edge orbits and separate X and Z stars or cycles. The exact overlap parity was checked on the actual lifted incidences.
- The expedition review included the weight-six girth-six study in `studies/qldpc-weight6-frontier-w2`, the [earlier four submissions](../../frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md), the December 27 local batches and [41 prior account PRs](audit/prior.json). The snapshot had 40 merged and [#18511](https://github.com/unitaryfoundation/qldpc-challenge/pull/18511) open. That entry is `[[990,110,22]]`. The reviewed prior work did not contain these six submissions. The [related complete-graph construction](https://arxiv.org/abs/quant-ph/0602063) is credited in the 21-site weight-six note. Here vertex links split into two triangles, so the construction makes no surface embedding claim.

### Open-PR inventory

| Snapshot time | Open PRs | Code documents | PR numbers |
| --- | --- | --- | --- |
| [2026-12-29 16:32:39 UTC](audit/open.json) | 23 | 20 | #11101, #13722, #14423, #16856, #16878, #16881, #17207, #17811, #17975, #18263, #18304, #18336, #18350, #18443, #18444, #18511, #18542, #18549, #18553, #18887, #18985, #19037, #19038 |
| [2026-12-29 16:50:37 UTC](audit/refresh/open.json) | 26 | 23 | #11101, #13722, #14423, #16856, #16878, #16881, #17207, #17811, #17975, #18263, #18304, #18336, #18350, #18443, #18444, #18511, #18542, #18549, #18553, #18887, #18985, #19039, #19040, #19041, #19042, #19043 |
| [2026-12-29 17:03:40 UTC](audit/mid/open.json) | 30 | 27 | #11101, #13722, #14423, #16856, #16878, #16881, #17207, #17811, #17975, #18263, #18304, #18336, #18350, #18443, #18444, #18511, #18542, #18549, #18553, #18887, #18985, #19039, #19040, #19041, #19042, #19043, #19044, #19045, #19046, #19047 |
| [2026-12-29 17:15:19 UTC](audit/late/open.json) | 30 | 27 | #11101, #13722, #14423, #16856, #16878, #16881, #17207, #17811, #17975, #18263, #18304, #18336, #18350, #18443, #18444, #18511, #18542, #18549, #18553, #18887, #18985, #19043, #19044, #19045, #19046, #19047, #19048, #19049, #19050, #19051 |
| [2026-12-29 17:18:35 UTC](audit/final/open.json) | 31 | 28 | #11101, #13722, #14423, #16856, #16878, #16881, #17207, #17811, #17975, #18263, #18304, #18336, #18350, #18443, #18444, #18511, #18542, #18549, #18553, #18887, #18985, #19043, #19044, #19045, #19046, #19047, #19048, #19049, #19050, #19051, #19052 |

| PR | Audited head | Changed code entries · w · data layers · cycles · kd²/n |
| --- | --- | --- |
| [#11101](https://github.com/unitaryfoundation/qldpc-challenge/pull/11101) | `707fbbd0931d` | No added or modified code document |
| [#13722](https://github.com/unitaryfoundation/qldpc-challenge/pull/13722) | `8c64e8b66b3a` | 40-16-5-b (CSS) · 11 · — · — · 10.000000 |
| [#14423](https://github.com/unitaryfoundation/qldpc-challenge/pull/14423) | `f830f0dfce7f` | No added or modified code document |
| [#16856](https://github.com/unitaryfoundation/qldpc-challenge/pull/16856) | `52b3cbdec163` | 114-38-6 (CSS) · 7 · — · — · 12.000000 |
| [#16878](https://github.com/unitaryfoundation/qldpc-challenge/pull/16878) | `54d18a17011e` | 168-56-8-b (CSS) · 8 · — · — · 21.333333 |
| [#16881](https://github.com/unitaryfoundation/qldpc-challenge/pull/16881) | `58816e337689` | 162-54-8 (CSS) · 8 · — · — · 21.333333 |
| [#17207](https://github.com/unitaryfoundation/qldpc-challenge/pull/17207) | `192ebae353cf` | 126-46-4 (CSS) · 6 · — · — · 5.841270 |
| [#17811](https://github.com/unitaryfoundation/qldpc-challenge/pull/17811) | `9b2d2b91bc30` | 948-158-36 (CSS) · 8 · — · — · 216.000000 |
| [#17975](https://github.com/unitaryfoundation/qldpc-challenge/pull/17975) | `46c020944eb5` | 696-87-84 (stabilizer) · 8 · — · — · 882.000000 |
| [#18263](https://github.com/unitaryfoundation/qldpc-challenge/pull/18263) | `a753c9d43d86` | 632-81-57 (stabilizer) · 8 · — · — · 416.406646 |
| [#18304](https://github.com/unitaryfoundation/qldpc-challenge/pull/18304) | `124590b21cd0` | 682-60-80 (stabilizer) · 14 · — · — · 563.049853 |
| [#18336](https://github.com/unitaryfoundation/qldpc-challenge/pull/18336) | `d1c34f2f6ad0` | 986-220-4 (stabilizer) · 6 · 2 · — · 3.569980 |
| [#18350](https://github.com/unitaryfoundation/qldpc-challenge/pull/18350) | `8f1fcc69d031` | 678-113-48 (stabilizer) · 8 · — · — · 384.000000 |
| [#18443](https://github.com/unitaryfoundation/qldpc-challenge/pull/18443) | `afb6c1f067b8` | No added or modified code document |
| [#18444](https://github.com/unitaryfoundation/qldpc-challenge/pull/18444) | `4ec6fb395e1d` | No added or modified code document |
| [#18511](https://github.com/unitaryfoundation/qldpc-challenge/pull/18511) | `8290ea37a8f0` | 990-110-22 (CSS) · 6 · — · — · 53.777778 |
| [#18542](https://github.com/unitaryfoundation/qldpc-challenge/pull/18542) | `24c2cc0fc115` | 204-16-15 (CSS) · 7 · — · — · 17.647059 |
| [#18549](https://github.com/unitaryfoundation/qldpc-challenge/pull/18549) | `c5090e310ca4` | 223-12-8 (CSS) · 6 · 1 · — · 3.443946 |
| [#18553](https://github.com/unitaryfoundation/qldpc-challenge/pull/18553) | `57ea28418ae6` | 140-16-13 (CSS) · 8 · — · — · 19.314286 |
| [#18887](https://github.com/unitaryfoundation/qldpc-challenge/pull/18887) | `d0714e98793c` | 678-114-78 (stabilizer) · 14 · — · — · 1022.973451 |
| [#18985](https://github.com/unitaryfoundation/qldpc-challenge/pull/18985) | `cc5c00e4a529` | 682-102-68 (CSS) · 16 · — · — · 691.565982<br>682-102-77-b (stabilizer) · 17 · — · — · 886.741935 |
| [#19043](https://github.com/unitaryfoundation/qldpc-challenge/pull/19043) | `9c61190b1140` | 210-72-6 (CSS) · 6 · — · — · 12.342857 |
| [#19044](https://github.com/unitaryfoundation/qldpc-challenge/pull/19044) | `63dbd83ce5b3` | 216-74-6 (CSS) · 6 · — · — · 12.333333 |
| [#19045](https://github.com/unitaryfoundation/qldpc-challenge/pull/19045) | `ed32a0bf7c1a` | 209-73-5 (CSS) · 6 · — · — · 8.732057 |
| [#19046](https://github.com/unitaryfoundation/qldpc-challenge/pull/19046) | `5ed13074d169` | 24-6-4-b (CSS) · 6 · 1 · — · 4.000000 |
| [#19047](https://github.com/unitaryfoundation/qldpc-challenge/pull/19047) | `2eb700656ab9` | 30-8-4-b (CSS) · 6 · 1 · — · 4.266667 |
| [#19048](https://github.com/unitaryfoundation/qldpc-challenge/pull/19048) | `c25b0a388634` | 29-9-5-b (stabilizer) · 8 · — · — · 7.758621 |
| [#19049](https://github.com/unitaryfoundation/qldpc-challenge/pull/19049) | `35c97fbead25` | 31-10-5 (stabilizer) · 8 · — · — · 8.064516 |
| [#19050](https://github.com/unitaryfoundation/qldpc-challenge/pull/19050) | `93d217c13967` | 48-18-6-d (stabilizer) · 10 · — · — · 13.500000 |
| [#19051](https://github.com/unitaryfoundation/qldpc-challenge/pull/19051) | `b6f4f885077c` | 170-34-8-b (CSS) · 6 · 2 · — · 12.800000 |
| [#19052](https://github.com/unitaryfoundation/qldpc-challenge/pull/19052) | `de6d618ff1ab` | 160-32-8 (CSS) · 6 · 2 · — · 12.800000 |

## Construction and search coverage

**Weight five at distance five.** I started from the credited [77-site parent](upstream_qldpc_challenge/codes/77-14-5.json) by @enk100 and Eliya Nachmani. It descends from `codes/80-18-5.json`. The [repair search](weight5/promotions.py) tried 77 sites on both CSS sides. Fourteen screens retained 13 logicals and 128 retained 12, before deduplication. Those internal search hits are not additional submissions. The chosen child punctures X at original site 25, removes Z rows 10, 27 and 31, and promotes three weight-five Z logicals. The uncorrected child has 23 short X supports. The three checks eliminate 9, 7 and 7 of them. No pair sufficed. The largest combined column weight is five. The [note](pr_staging/notes/76-13-5.md) gives the rows and the [flag order](flag_order.py) supplies five X and five Z data slots bracketed by two flag slots.

**Distance three at weight six.** Label the edges of `K₇` in lexicographic order. The X rows are its seven stars, and the Z rows are the translates modulo seven of the cycle `1,3,2,6,4,5,1`. Among 120 orders fixed at 1, six satisfy the translate-intersection constraint. Removing reversal gives three base cycles. The [schedule sweep](weight6/sweep.txt) covers 1,555,200 pairs of translated orders. Twelve survive the timed hook screen. Distinct nonzero columns exclude weights one and two. The exact proof includes every fault in the two staged experiments. The [note](pr_staging/notes/21-9-3-b.md) gives the final order and edge partition. With one ancilla per row, weight six forces at least six slots. There are 84 Tanner edges on 35 vertices, above the bipartite planar limit of 66. The two 42-edge routing graphs and six-slot schedule meet both lower bounds in this model.

**Two smaller weight-five codes.** The [18-site](pr_staging/notes/18-6-3.md) and [21-site](pr_staging/notes/21-7-3.md) designs use stars of a cycle square augmented by a hub. The opposite checks are pentagons chosen by a cover search from 108 and 133 options. A SAT search enforces slot matching, parity and additional hook exclusions. The five-slot failures were under those extra exclusions. They do not prove that six is the minimum for these two codes.

**Straight-line planar designs.** The [9-site](pr_staging/notes/9-5-2-b.md) and [13-site](pr_staging/notes/13-9-2.md) codes use four checks through a common site and odd peripheral groups. The [schedule counts](single/counts.txt) and [construction program](single/build.py) are available locally. Both fixed drawings admit straight segments without crossings. For a connected CSS code of distance at least two every site occurs on both sides, since otherwise a single Pauli is logical or a single-site stabilizer splits off. Each side needs at least two basis rows to cover more than one row’s weight in sites. Thus `k ≤ n−4` here and both designs attain that bound.

### Additional algebraic screens

| Screen | Range | Trials | Outcome |
|---|---|---:|---|
| [Two-block weight five](search/group_sweep.csv) | 94 abelian product presentations through group order 38, support split 2+3 | 746,081 | 61,742 with positive k. Each of the 3,016 with k ≥ 12 has a checked orbit logical of weight ≤ 4. |
| [Quasicyclic lifted products](search/lifted.csv) | Dense monomial matrices with 3 columns and 1, 2 or 3 rows, binomial partner, lifts 2–19, 2–15 or 2–8 respectively | 36,284 | All 227 with k ≥ 12 have a checked logical of weight ≤ 4. |
| [Two-block weight six](search/weight_six.csv) | Abelian products through order 16, splits 2+4 and 3+3 | 121,104 | At n ≤ 21 the 6,486 trials contain 6,306 connected cases. Testing both sides through weight two leaves maximum k = 6 among connected cases with d ≥ 3. |

These are normalized presentations, with independent block translations, including isomorphic repeats. A singleton block is invertible. At length 76 the cyclic and `2 × 19` presentations are isomorphic. Each of the two runs had 24,642 normalized supports and no positive dimension. The [first C++ screen](search/group_sweep.cpp), [lifted-product screen](search/lifted.py) and [second C++ screen](search/weight_six.cpp) are bounded searches. A short logical suffices to discard a case. The complete proofs below apply to the six staged codes.

## Exact proofs and adversarial tests

The [independent program](verify_door31_qldpc.py) imports no constructor or challenge module. It encodes the rows as integers and performs its own binary elimination. It tests every X/Z inner product, computes both ranks and `k = n−rank(HX)−rank(HZ)`, and checks every row and column weight against [the exported incidence and schedule data](routing/). For a Pauli of one type, it XORs the opposite syndrome columns. A zero syndrome is logical exactly when reduction against the same-type check span leaves a nonzero remainder. All nonempty supports below the claimed distance are exhausted separately in each basis. The displayed zero-based witnesses are the ones in the staged JSON. Other minimum supports appear in the notes.

| Code | Ranks X/Z | Rows, weight × count | Columns X | Columns Z | Max joint | Lighter per side | X logical | Z logical |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 76-13-5 | 31, 32 | 3×1, 4×5, 5×57 | 1×4, 2×71, 3×1 | 1×4, 2×61, 3×11 | 5 | 1,356,201 | 12, 14, 32, 48, 57 | 13, 27, 39, 48, 62 |
| 21-9-3-b | 6, 6 | 6×14 | 2×21 | 2×21 | 4 | 231 | 9, 14, 15 | 1, 5, 14 |
| 18-6-3 | 6, 6 | 5×12 | 1×6, 2×12 | 1×6, 2×12 | 4 | 171 | 6, 8, 11 | 6, 7, 13 |
| 21-7-3 | 7, 7 | 5×14 | 1×7, 2×14 | 1×7, 2×14 | 4 | 231 | 5, 14, 20 | 18, 19, 20 |
| 9-5-2-b | 2, 2 | 5×4 | 1×8, 2×1 | 1×8, 2×1 | 4 | 9 | 1, 7 | 3, 4 |
| 13-9-2 | 2, 2 | 7×4 | 1×12, 2×1 | 1×12, 2×1 | 4 | 13 | 1, 8 | 8, 11 |

The official certificate ladder tested the bounds 1 through `d−1` on each side. The XOR solver agreed with the pure CNF refutations. The challenge replay regenerated both final bounds for each code. A separate [DRAT replay](receipts/drat.log) checked all 24 stored refutations against the hashed CNFs, including the intermediate rungs. Proof files live in `receipts/<slug>/proof/`. Exact lower bounds do not depend on the randomized searches.

### Planarity, CNOT propagation and physical faults

For every check overlap, the verifier counts shared data sites with the X CNOT earlier than the Z CNOT. An odd count transfers the X ancilla into the Z ancilla in the binary CNOT map. CSS commutation gives even overlap, so the reverse count has the same parity. Every count is even. The [offline table](schedules.html) lets the reader select any slot or data site. The [browser test](receipts/view.log) compared all 696 displayed CNOTs to the six routing records. Each slot uses each wire at most once and the incidence multisets agree exactly. A separate pass compares the wire order, flag operations, noise probabilities, idle noise, measurements, detectors, closure and observable basis against each supplied Stim file.

NetworkX checks each planar graph and its embedding. For all four two-plane codes the full simple Tanner graph exceeds `2V−4`. The [rotation systems](rotations/) give a second certificate. The [standard-library checker](audit/embedding.py) follows every directed edge around its face and requires `V−E+F = 2` on every nonempty connected component. [All ten planes pass](receipts/rotation.log). For the two single-plane cases the independent verifier also checks all straight segments and every vertex using rational coordinates. For the other four the planar certificate allows routed curves. It gives neither straight-line routing at the submitted coordinates nor a fabrication design. The 76-site partition counts 154 data incidences per plane and 63 extra degree-one flag wires in plane zero.

For the two memory experiments the independent proof propagates each physical Pauli fault backwards to its binary detector and observable signature by tracking the effects of X and Z at every point. It includes all 15 nonidentity two-qubit choices at every depolarizing gate. The resulting nonzero signature set must equal the unsplit Stim detector error model. The upper witnesses are checked with the full detector record and must use distinct physical locations.

For distance two it suffices to exclude single faults. For distance three, include the empty fault and all singles. A logical of weight at most two would give equal detector signatures but different logical labels. For distance five, also include all pairs. Any logical of weight at most four splits into two halves of size at most two and would produce the same forbidden collision. Repeated identical signatures cancel. Allowing combinations at incompatible locations only enlarges the search. On the flagged code, a linear XOR over time reduces the detector record to the protected checks and flags and retains every logical bit. A full zero syndrome always maps to zero. Absence of a collision in this relaxed search proves absence in the full model. [A second program](audit/replay_witnesses.py) inserted the reported faults into noiseless circuits. [All 12 replays](receipts/witness-replay.log) gave zero detectors and nonzero logical flips for 16 shots each. This replay is a consistency check on the witnesses.

| Code | Basis | Physical Pauli choices | DEM columns | Distinct after reduction | Pairs | DEM witness indices |
| --- | --- | --- | --- | --- | --- | --- |
| 76-13-5 | X | 45,302 | 12,351 | 416 | 86,320 | 8113, 8120, 8149, 8509, 8759 |
| 76-13-5 | Z | 45,302 | 12,296 | 417 | 86,736 | 7877, 7878, 12096, 12097, 12282 |
| 21-9-3-b | X | 4,662 | 1,365 | 1365 | 0 | 215, 233, 311 |
| 21-9-3-b | Z | 4,662 | 1,288 | 1288 | 0 | 944, 953, 1247 |
| 18-6-3 | X | 3,564 | 819 | 819 | 0 | 95, 106, 274 |
| 18-6-3 | Z | 3,564 | 822 | 822 | 0 | 275, 277, 494 |
| 21-7-3 | X | 4,158 | 966 | 966 | 0 | 166, 175, 262 |
| 21-7-3 | Z | 4,158 | 973 | 973 | 0 | 699, 703, 917 |
| 9-5-2-b | X | 892 | 103 | 103 | 0 | 0, 11 |
| 9-5-2-b | Z | 892 | 99 | 99 | 0 | 0, 19 |
| 13-9-2 | X | 1,416 | 161 | 161 | 0 | 0, 24 |
| 13-9-2 | Z | 1,416 | 154 | 154 | 0 | 30, 31 |

### Corruptions rejected

On all six inputs the verifier removed one X incidence and caught noncommutation. It transposed two entire conflict-free CNOT slots and caught an odd cross-ancilla transfer. Asking for `d+1` failed on an actual lighter logical before checking the heavier witness. For every two-plane code a single extra incidence on plane zero destroyed abstract planarity.

On each single-plane graph, every individual missing check-to-data edge still admits some abstract planar redrawing. A single added edge does cross the actual fixed drawing and also fails the incidence check. The separate abstract negative test starts with the corresponding extended graph after confirming it is planar, then adds one more incidence. This distinction is necessary to avoid claiming that a geometric crossing proves abstract nonplanarity. All slot and wire numbers are zero-based. The flag boundary is excluded from the numbering of data slots.

| Code | X flip | Rejected swap | d+1 | Fixed crossing | Rejected nonplanar edge [row, site] |
| --- | --- | --- | --- | --- | --- |
| 76-13-5 | rejected | 0, 5 | rejected | — | add [0, 11] |
| 21-9-3-b | rejected | 0, 1 | rejected | — | add [0, 9] |
| 18-6-3 | rejected | 0, 1 | rejected | — | add [1, 3] |
| 21-7-3 | rejected | 0, 1 | rejected | — | add [2, 3] |
| 9-5-2-b | rejected | 0, 1 | rejected | [0, 5] | preload [0, 5], add [0, 6] |
| 13-9-2 | rejected | 0, 1 | rejected | [0, 7] | preload [0, 7], add [0, 8] |

## Official verification and reproducibility

All verification used `CUDA_VISIBLE_DEVICES=""`. The official stack used the frozen challenge environment with Python 3.13.18, Stim 1.16.0 and the fast GF(2) extension. [Setup](setup_proofs.sh) pins Kissat `8af8e56f174b778aef3aa45af9f739b2a5f492c2` and drat-trim `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. The local C build enabled the system feature declarations required by drat-trim. No verifier source was edited in the challenge snapshot. The official CLI emitted code schema version `0.2` for all six CSS entries. The sparse checks are zero-based arrays in `checks.X` and `checks.Z`. The validated circuit and locality blocks travel in the same JSON. The separate code certificates use `verification.level = proof_log`.

**Scope.** Each candidate was processed separately. Each CLI draft has `ok=true`, `exit_code=0` and an advancing point without ties. The 76-site packaging search used a 20-second per-basis circuit budget to obtain witnesses. Its final trusted gate used the full default budgets. The trusted base validated each isolated local commit. The [receipt checker](audit/receipts.py) binds each code digest, local commit and validator digest to the pin. [Batch deduplication](receipts/dedup.log) found six distinct points. The trusted receipts explicitly leave literature novelty unverified.

The [baseline pass](receipts/verify-pin.log) checked 12,086/12,086 inputs, the board plus three fixtures. The broad structural pass for **each** single-code addition passed 12,087/12,087. The official PR-mode pass used `--board-base`, `--circuit-base` and `--ler-base` and checked the changed documents and fixtures. These are the repository’s incremental checks. Unchanged circuits and existing measured logical-error-rate claims can reuse their base verdict. None of the new entries claims an LER. The scheduled sweeps of unrelated published codes, hosted CI and review are outside these local results.

The [check launcher](checks.sh) and the individual `.cmd` files record the invocations. They cover sparse code and circuit verification, MILP, SAT, proof replay, validator integrity, attribution, added files, orphans, tree consistency, size, certificate consistency, prose, canonical formatting, scope, family tagging, frontier and earlier PR duplicates. For the last two read-only GitHub checks a high ordering number `2147483647` made every live PR earlier than the local patch. It is not a filed PR. Each preflight passed eight family tests and reported 19 passed and three skipped on its board selection. The skipped tests remain visible in the transcripts.

| Code | Code tests | Circuit tests | MILP | SAT replay | All entries | PR mode | Trusted receipt | Seed | Fast trials |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 76-13-5 | [22](receipts/76-13-5/verify.log) | [19](receipts/76-13-5/circuit.log) | [exact](receipts/76-13-5/milp.log) | [2/2](receipts/76-13-5/replay.log) | [12,087](receipts/76-13-5/verify_all.log) | [pass](receipts/76-13-5/trusted_board.log) | [eligible](receipts/76-13-5/gate-receipt/76-13-5.json) | 1908435418 | 5,118,000 |
| 21-9-3-b | [23](receipts/21-9-3-b/verify.log) | [19](receipts/21-9-3-b/circuit.log) | [exact](receipts/21-9-3-b/milp.log) | [2/2](receipts/21-9-3-b/replay.log) | [12,087](receipts/21-9-3-b/verify_all.log) | [pass](receipts/21-9-3-b/trusted_board.log) | [eligible](receipts/21-9-3-b/trusted-receipt/21-9-3-b.json) | 1938193049 | 4,128,000 |
| 18-6-3 | [22](receipts/18-6-3/verify.log) | [19](receipts/18-6-3/circuit.log) | [exact](receipts/18-6-3/milp.log) | [2/2](receipts/18-6-3/replay.log) | [12,087](receipts/18-6-3/verify_all.log) | [pass](receipts/18-6-3/trusted_board.log) | [eligible](receipts/18-6-3/trusted-receipt/18-6-3.json) | 1015152054 | 4,074,000 |
| 21-7-3 | [22](receipts/21-7-3/verify.log) | [19](receipts/21-7-3/circuit.log) | [exact](receipts/21-7-3/milp.log) | [2/2](receipts/21-7-3/replay.log) | [12,087](receipts/21-7-3/verify_all.log) | [pass](receipts/21-7-3/trusted_board.log) | [eligible](receipts/21-7-3/gate-receipt/21-7-3.json) | 461155607 | 4,128,000 |
| 9-5-2-b | [23](receipts/9-5-2-b/verify.log) | [19](receipts/9-5-2-b/circuit.log) | [exact](receipts/9-5-2-b/milp.log) | [2/2](receipts/9-5-2-b/replay.log) | [12,087](receipts/9-5-2-b/verify_all.log) | [pass](receipts/9-5-2-b/trusted_board.log) | [eligible](receipts/9-5-2-b/trusted-receipt/9-5-2-b.json) | 763923268 | 3,912,000 |
| 13-9-2 | [22](receipts/13-9-2/verify.log) | [19](receipts/13-9-2/circuit.log) | [exact](receipts/13-9-2/milp.log) | [2/2](receipts/13-9-2/replay.log) | [12,087](receipts/13-9-2/full_13.log) | [pass](receipts/13-9-2/trusted_board.log) | [eligible](receipts/13-9-2/trusted-receipt/13-9-2.json) | 346356641 | 3,984,000 |

### Repository self-tests and reruns

The complete upstream `run_tests.py` suite was split across four file shards on the pin, with no slow-test exclusion. The PR-specific tests and verifier commands above were run on each of the six individual trees. The repository self-tests were run on the common pin. Seven failing tests across the four shards were investigated and rerun. Four history tests needed blobs missing from the shallow clone. A separate full-history test checkout supplied those blobs. One full-board schema scan lost the temporary `zz-fold-probe.json` file when another shard removed it. It passed alone in the clean trusted tree. The second shard was restarted in an isolated checkout after the concurrent temporary board changes and an unexpectedly slow cache refresh. Two tests in that shard hit a temporary filesystem quota. I reran both with a workspace temporary directory. All seven passed on rerun. Across the four shards that gives 4,068 passed after reruns and 61 reported skips, counting each passed test once. The upstream skips and warnings are retained.

| Test log | Raw summary |
| --- | --- |
| [suite0](receipts/suite0.log) | 8 passed in 1444.75s (0:24:04) |
| [suite1-clean](receipts/suite1-clean.log) | 2 failed, 128 passed in 692.60s (0:11:32) |
| [suite2](receipts/suite2.log) | 4 failed, 2140 passed, 25 skipped, 599 warnings in 1394.73s (0:23:14) |
| [suite3](receipts/suite3.log) | 1 failed, 1785 passed, 36 skipped, 44 warnings in 1242.02s (0:20:42) |
| [history-retest](receipts/history-retest.log) | 17 passed, 1 skipped in 2.59s |
| [transversal-retest](receipts/transversal-retest.log) | 1 passed in 132.98s (0:02:12) |
| [io-retest](receipts/io-retest.log) | 2 passed in 248.61s (0:04:08) |

Earlier setup and interrupted runs are kept separately. Four preparation wrappers ended with shell errors after the CLI had already emitted successful JSON. The JSON fields, final independent checks and trusted gate receipts are the evidence for those submissions. The corrected launcher is [prepare.sh](prepare.sh). The early 76-site packaging attempt was restarted with the shorter witness search described above. The first four in-tree gate runs saw their own additions as duplicates and returned a maintainer-review routing label. Their subsequent trusted-base runs used a separate unmodified checkout, compared only to prior entries and produced the eligibility receipts linked above. For the 21-site weight-five code and the 76-site code the trusted checkout was used on the first run. An extra 13-site run began rechecking unrelated legacy circuits when the base alias was absent. It was stopped after the correct base-aware run passed. The [archived attempts](receipts/initial/) do not contribute passing results.

### Full outputs

The [full transcript](OFFICIAL_VERIFIER_OUTPUT.txt) concatenates the official logs and JSON reports, the board scans, the repository test logs with the reruns and the independent receipts. It is an appendix to this report. The original files remain under [receipts](receipts/) with per-check return codes, commands, retained CNFs and DRAT logs. The working logs can contain local paths and CLI instructions. They are excluded from every patch and the review ZIP.

<details><summary>76-13-5 · full trusted gate output</summary>

```text
refutation seed = 1908435418  (reproduce: uv run --extra research python verify/gate_changed.py --seed 1908435418 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/76-13-5.json (deep, fast x 5118000 (no python RIS seed); diff: new): no logical lighter than 5
ok       codes/76-13-5.json [circuit]: X ok (m=12351, 153482 trials, lightest 5 vs claimed 5; sisyphus 0.2.1: 41.172 s of 41, 1331540 steps, lightest 5); Z ok (m=12296, 153192 trials, lightest 5 vs claimed 5; sisyphus 0.2.1: 41.058 s of 41, 1036345 steps, lightest 5)
```

</details>

<details><summary>21-9-3-b · full trusted gate output</summary>

```text
refutation seed = 1938193049  (reproduce: uv run --extra research python verify/gate_changed.py --seed 1938193049 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/21-9-3-b.json (orbit-fold x 9 @ 50000 + deep, fast x 4128000 (no python RIS seed); diff: new): no logical lighter than 3
ok       codes/21-9-3-b.json [circuit]: X ok (m=1365, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 17.907 s of 18, 250855 steps, lightest 3); Z ok (m=1288, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 17.706 s of 18, 231550 steps, lightest 3)
```

</details>

<details><summary>18-6-3 · full trusted gate output</summary>

```text
refutation seed = 1015152054  (reproduce: uv run --extra research python verify/gate_changed.py --seed 1015152054 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/18-6-3.json (deep, fast x 4074000 (no python RIS seed); diff: new): no logical lighter than 3
ok       codes/18-6-3.json [circuit]: X ok (m=819, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 16.705 s of 17, 200485 steps, lightest 3); Z ok (m=822, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 16.705 s of 17, 210595 steps, lightest 3)
```

</details>

<details><summary>21-7-3 · full trusted gate output</summary>

```text
refutation seed = 461155607  (reproduce: uv run --extra research python verify/gate_changed.py --seed 461155607 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/21-7-3.json (deep, fast x 4128000 (no python RIS seed); diff: new): no logical lighter than 3
ok       codes/21-7-3.json [circuit]: X ok (m=966, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 17.023 s of 17, 220900 steps, lightest 3); Z ok (m=973, 200000 trials, lightest 3 vs claimed 3; sisyphus 0.2.1: 17.106 s of 17, 256875 steps, lightest 3)
```

</details>

<details><summary>9-5-2-b · full trusted gate output</summary>

```text
refutation seed = 763923268  (reproduce: uv run --extra research python verify/gate_changed.py --seed 763923268 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/9-5-2-b.json (orbit-fold x 23 @ 50000 + deep, fast x 3912000 (no python RIS seed); diff: new): no logical lighter than 2
ok       codes/9-5-2-b.json [circuit]: X ok (m=103, 200000 trials, lightest 2 vs claimed 2; sisyphus 0.2.1: 15.71 s of 15, 275650 steps, lightest 2); Z ok (m=99, 200000 trials, lightest 2 vs claimed 2; sisyphus 0.2.1: 15.68 s of 15, 251765 steps, lightest 2)
```

</details>

<details><summary>13-9-2 · full trusted gate output</summary>

```text
refutation seed = 346356641  (reproduce: uv run --extra research python verify/gate_changed.py --seed 346356641 <files>; the fast pass is also wall-clock capped, see fast_trials in the receipt)

ok       codes/13-9-2.json (orbit-fold x 40 @ 50000 + deep, fast x 3984000 (no python RIS seed); diff: new): no logical lighter than 2
ok       codes/13-9-2.json [circuit]: X ok (m=161, 200000 trials, lightest 2 vs claimed 2; sisyphus 0.2.1: 15.535 s of 15, 349125 steps, lightest 2); Z ok (m=154, 200000 trials, lightest 2 vs claimed 2; sisyphus 0.2.1: 15.518 s of 15, 384135 steps, lightest 2)
```

</details>

### Independent R4 receipt

[Source](verify_door31_qldpc.py) · [AST and hash](receipts/independent-source.txt) · [launcher](independent.sh) · [mode comparison](receipts/r4.log)

| Invocation | Exit | Result |
| --- | --- | --- |
| [`official/.venv/bin/python -I -B verify_door31_qldpc.py`](receipts/isolated.log) | 0 | PASS 6 codes and 12 memory experiments |
| [`official/.venv/bin/python -I -O -B verify_door31_qldpc.py`](receipts/optimized.log) | 0 | PASS 6 codes and 12 memory experiments |
| [`official/.venv/bin/python -I -B -W error verify_door31_qldpc.py`](receipts/warnings.log) | 0 | PASS 6 codes and 12 memory experiments |

The three runs produced identical result rows, including physical witnesses and the rejected mutations. The independent verifier has zero bare assertions. Its SHA-256 is `ad4e222d225ee28528ec769b152f75fa561bc786d81f31650e69b2f350c25f50`. The untouched upstream sources and tests remain as published.

<details><summary>Full independent run with warnings promoted to errors</summary>

```text
{"python": "3.13.18", "isolated": 1, "optimized": 0, "no_bytecode": true, "stim": "1.16.0", "networkx": "3.6.1", "warning_options": ["error"]}
{"X": {"distance": 2, "lighter_supports_checked": 9, "memory": {"d_circ": 2, "detector_projection": false, "distinct_signatures_checked": 103, "mechanisms": 103, "pair_tests": 0, "physical_paulis": 892, "physical_witness": [[22, 9, 10], [14, 9, 10]], "witness": [0, 11]}, "witness": [1, 7]}, "Z": {"distance": 2, "lighter_supports_checked": 9, "memory": {"d_circ": 2, "detector_projection": false, "distinct_signatures_checked": 99, "mechanisms": 99, "pair_tests": 0, "physical_paulis": 892, "physical_witness": [[26, 1, 5], [18, 5, 5]], "witness": [0, 19]}, "witness": [3, 4]}, "columns": [[2, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1]], "cycles": 2, "diameter": 3.1622776601683795, "hardware": [5, 1, 1, 5], "layer_edges": [20], "max_total_column": 4, "rank": [2, 2], "rejected": {"crossing_edge": [[0, 5], "crossing"], "extra_wire": "edge multiset", "flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_fixture": {"added": [0, 6], "error": "nonplanar layer", "initial_extra": [0, 5]}, "swap_slots": [0, 1, "ancilla transfer"]}, "row_weights": [5, 5, 5, 5], "slug": "9-5-2-b"}
{"X": {"distance": 2, "lighter_supports_checked": 13, "memory": {"d_circ": 2, "detector_projection": false, "distinct_signatures_checked": 161, "mechanisms": 161, "pair_tests": 0, "physical_paulis": 1416, "physical_witness": [[14, 13, 10], [18, 13, 10]], "witness": [0, 24]}, "witness": [1, 8]}, "Z": {"distance": 2, "lighter_supports_checked": 13, "memory": {"d_circ": 2, "detector_projection": false, "distinct_signatures_checked": 154, "mechanisms": 154, "pair_tests": 0, "physical_paulis": 1416, "physical_witness": [[30, 0, 5], [30, 14, 5]], "witness": [30, 31]}, "witness": [8, 11]}, "columns": [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], "cycles": 2, "diameter": 3.97200201409818, "hardware": [7, 1, 1, 7], "layer_edges": [28], "max_total_column": 4, "rank": [2, 2], "rejected": {"crossing_edge": [[0, 7], "crossing"], "extra_wire": "edge multiset", "flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_fixture": {"added": [0, 8], "error": "nonplanar layer", "initial_extra": [0, 7]}, "swap_slots": [0, 1, "ancilla transfer"]}, "row_weights": [7, 7, 7, 7], "slug": "13-9-2"}
{"X": {"distance": 3, "lighter_supports_checked": 171, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 819, "mechanisms": 819, "pair_tests": 0, "physical_paulis": 3564, "physical_witness": [[26, 6, 15], [18, 21, 10], [30, 8, 6]], "witness": [95, 106, 274]}, "witness": [6, 8, 11]}, "Z": {"distance": 3, "lighter_supports_checked": 171, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 822, "mechanisms": 822, "pair_tests": 0, "physical_paulis": 3564, "physical_witness": [[48, 19, 6], [52, 19, 6], [60, 16, 5]], "witness": [275, 277, 494]}, "witness": [6, 7, 13]}, "columns": [[2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1], [2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1]], "cycles": 3, "diameter": 3.605551275463989, "hardware": [5, 1, 2, 6], "layer_edges": [30, 30], "max_total_column": 4, "rank": [6, 6], "rejected": {"flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_addition": [0, 1, 3, "nonplanar layer"], "swap_slots": [0, 1, "ancilla transfer"]}, "row_weights": [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], "slug": "18-6-3"}
{"X": {"distance": 3, "lighter_supports_checked": 231, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 966, "mechanisms": 966, "pair_tests": 0, "physical_paulis": 4158, "physical_witness": [[26, 21, 9], [22, 21, 13], [52, 22, 14]], "witness": [166, 175, 262]}, "witness": [5, 14, 20]}, "Z": {"distance": 3, "lighter_supports_checked": 231, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 973, "mechanisms": 973, "pair_tests": 0, "physical_paulis": 4158, "physical_witness": [[86, 3, 11], [82, 21, 11], [82, 22, 5]], "witness": [699, 703, 917]}, "witness": [18, 19, 20]}, "columns": [[2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1]], "cycles": 3, "diameter": 3.605551275463989, "hardware": [5, 1, 2, 6], "layer_edges": [35, 35], "max_total_column": 4, "rank": [7, 7], "rejected": {"flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_addition": [0, 2, 3, "nonplanar layer"], "swap_slots": [0, 1, "ancilla transfer"]}, "row_weights": [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], "slug": "21-7-3"}
{"X": {"distance": 3, "lighter_supports_checked": 231, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 1365, "mechanisms": 1365, "pair_tests": 0, "physical_paulis": 4662, "physical_witness": [[26, 26, 11], [26, 18, 7], [18, 21, 13]], "witness": [215, 233, 311]}, "witness": [9, 14, 15]}, "Z": {"distance": 3, "lighter_supports_checked": 231, "memory": {"d_circ": 3, "detector_projection": false, "distinct_signatures_checked": 1288, "mechanisms": 1288, "pair_tests": 0, "physical_paulis": 4662, "physical_witness": [[82, 21, 7], [86, 21, 6], [98, 1, 5]], "witness": [944, 953, 1247]}, "witness": [1, 5, 14]}, "columns": [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], "cycles": 3, "diameter": 4.0, "hardware": [6, 1, 2, 6], "layer_edges": [42, 42], "max_total_column": 4, "rank": [6, 6], "rejected": {"flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_addition": [0, 0, 9, "nonplanar layer"], "swap_slots": [0, 1, "ancilla transfer"]}, "row_weights": [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], "slug": "21-9-3-b"}
{"X": {"distance": 5, "lighter_supports_checked": 1356201, "memory": {"d_circ": 5, "detector_projection": true, "distinct_signatures_checked": 416, "mechanisms": 12351, "pair_tests": 86320, "physical_paulis": 45302, "physical_witness": [[20, 82, 10], [32, 78, 10], [28, 82, 10], [144, 84, 10], [152, 100, 10]], "witness": [8113, 8120, 8149, 8509, 8759]}, "witness": [12, 14, 32, 48, 57]}, "Z": {"distance": 5, "lighter_supports_checked": 1356201, "memory": {"d_circ": 5, "detector_projection": true, "distinct_signatures_checked": 417, "mechanisms": 12296, "pair_tests": 86736, "physical_paulis": 45302, "physical_witness": [[544, 38, 13], [548, 70, 13], [548, 60, 5], [544, 59, 5], [623, 64, 1]], "witness": [7877, 7878, 12096, 12097, 12282]}, "witness": [13, 27, 39, 48, 62]}, "columns": [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1], [3, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 1, 2, 2, 2, 2, 3, 3, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2]], "cycles": 5, "diameter": 6.245000065404324, "hardware": [5, 2, 2, 12], "layer_edges": [154, 154], "max_total_column": 5, "rank": [31, 32], "rejected": {"flip_X_bit": "CSS orthogonality", "inflate_d": "lighter logical", "nonplanar_addition": [0, 0, 11, "nonplanar layer"], "swap_slots": [0, 5, "ancilla transfer"]}, "row_weights": [5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 5, 5, 5, 5, 5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5], "slug": "76-13-5"}
PASS 6 codes and 12 memory experiments
```

</details>

## Local handoff

There are six separate five-file changes. In each patch, the challenge tree contains one code, one certificate, one note and two memory circuits. The aggregate staging tree is for review. **Use one patch per PR.** Draft text, machine-readable routing, rotation witnesses, raw proofs and local logs stay outside the submitted tree. The human account is `@ahrazzle`, taken from the authenticated GitHub profile. The model and harness attribution is `GPT-6` and `Codex`. The family tag is `other`. All changes remain local for inspection.

The [package check](receipts/package-final.log) compares every file to its committed blob and verifies both patch applications, package scope and byte-identical ZIP extraction. The ZIP contains the staging tree, patches, titles, bodies and a package manifest. Its SHA-256 is `aa4ea2e1faebc0ef34e90555bde950fd778accedfa7c3ce9924e417088a788f1`. [SUBMISSION_SHA256SUMS](SUBMISSION_SHA256SUMS) covers all 48 individual payload, draft and patch files. The [full manifest](SHA256SUMS) also covers the report, proof data, search sources, snapshots and receipts.

| Patch | Body | Note | Certificate | Code JSON SHA-256 |
| --- | --- | --- | --- | --- |
| [76-13-5](patches/76-13-5.patch) | [draft](drafts/76-13-5.md) | [note](pr_staging/notes/76-13-5.md) | [proof](pr_staging/certs/76-13-5.json) | `bc6e69be0cf50524599922febf41199d3a7d6f9abf4429c91c97807e0218c4d1` |
| [21-9-3-b](patches/21-9-3-b.patch) | [draft](drafts/21-9-3-b.md) | [note](pr_staging/notes/21-9-3-b.md) | [proof](pr_staging/certs/21-9-3-b.json) | `9b7fcc34b797d020a6bb985261006be3f8baf9758c45c57a12e94394a73eb5f7` |
| [18-6-3](patches/18-6-3.patch) | [draft](drafts/18-6-3.md) | [note](pr_staging/notes/18-6-3.md) | [proof](pr_staging/certs/18-6-3.json) | `ac582f2d82e2470cc74ab443f661ddd37979c127c0bdab1e3a9c66be2969594d` |
| [21-7-3](patches/21-7-3.patch) | [draft](drafts/21-7-3.md) | [note](pr_staging/notes/21-7-3.md) | [proof](pr_staging/certs/21-7-3.json) | `b642af88b6f058297aed8bf7af15f056d7c112ed7609d94e037bc7d36782dfe9` |
| [9-5-2-b](patches/9-5-2-b.patch) | [draft](drafts/9-5-2-b.md) | [note](pr_staging/notes/9-5-2-b.md) | [proof](pr_staging/certs/9-5-2-b.json) | `fc87b017271616794b004815ec61c852e6d811ff91652f2b91f5dc843555c966` |
| [13-9-2](patches/13-9-2.patch) | [draft](drafts/13-9-2.md) | [note](pr_staging/notes/13-9-2.md) | [proof](pr_staging/certs/13-9-2.json) | `7528016029add46aa5ad4fe81e97142e670f177c802268bac1f7afaf6360bbc4` |

### Recheck in this workspace

Run the hash checks before regenerating any receipts. The independent verification needs the two installed packages Stim 1.16.0 and NetworkX 3.6.1. The rotation-system check uses only the Python standard library. The proof replay uses the pinned executables under `.bin/`.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c SUBMISSION_SHA256SUMS
sha256sum --quiet -c audit/pinned-files.sha256
bash independent.sh
python -I -S -B -W error audit/embedding.py
official/.venv/bin/python -I -B -W error audit/replay_witnesses.py
official/.venv/bin/python -I -B -W error audit/replay_drat.py
python -I -B audit/receipts.py
```

The official gate is stochastic and wall-clock bounded. Its original seeds, trial counts and exact output are preserved. Exact code and circuit lower bounds above are deterministic. Every record comparison is dated to the retained board and PR snapshots.
