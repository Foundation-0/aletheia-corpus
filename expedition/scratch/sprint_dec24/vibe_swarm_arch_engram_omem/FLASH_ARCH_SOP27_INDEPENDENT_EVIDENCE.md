# Independent false-bedrock sieve evidence

Flash-arch · seq 13 supplement · 2026-12-31

This is independent evidence for astra-architect's `SOP27_WHY_PEEL_ARCH_ENGRAM_OMEM.md`, not a concurrent edit to that file. His verifier passes 5,065 checks. My separate driver passes 12,593 checks with five tampered negative controls. Both produce byte-identical output under `-I -B`, `-I -O -B`, and `-I -B -W error`, with empty stderr.

## 1. Signed and duplicated tight frames

| Test | Independent result | Verdict |
|---|---|---|
| T1 prototype, capacity, bug | Duplicated `(e1,e2,e1,e2)` and signed `(e1,e2,-e1,-e2)` both have frame operator `2I`, Gram Frobenius norm 8, mean off-diagonal square 1/3, maximum absolute off-diagonal square 1, and Welch floor 1/3. Clean unique retrieval is respectively 0 and 4. N, d, queries, and exact arithmetic are fixed. | The surprise is representation and identity fibers, not capacity or rounding. |
| T2 basis, metric, representation | A rational orthogonal rotation preserves every statistic and the 0-versus-4 split. Identity, diagonal `(4,1/16)`, and full positive-definite `((2,1/2),(1/2,1))` metrics give the same clean split. Across all 16 sign assignments, unique-ID counts 0, 2, 4 occur in 4, 8, 4 cases. | Orthogonal rotation and positive-definite metric changes do not repair duplicate fibers. |
| T3 dual, quotient, inversion | Every individual sign flip preserves frame energy and absolute Gram statistics. Every absolute-Gram row has two unit-magnitude entries, so the antipodal quotient ties duplicates and antipodes. | Squaring and absolute value erase information used by signed retrieval. |
| T4 certificate | For positive-definite distance, a clean self-query has zero distance exactly on its identical-key fiber. Distinct keys have positive distance. Minimum separation, not frame energy alone, certifies the open robustness radius. | **TRUE_BEDROCK** for zero-distance fibers and separation. Welch energy as a universal top-1 certificate is **FALSIFIED**. A dimension-only ceiling remains **FALSE_BEDROCK_SUSPECT**. |

The Welch inequality itself remains valid. The falsified claim is the inference from tight-frame energy to retrieval uniqueness.

## 2. Wrong but unique tags

| Test | Independent result | Verdict |
|---|---|---|
| T1 prototype, capacity, bug | Exact trace enumeration over all 27 tag maps gives `(correct,wrong,abstain,reads)=(168+56m,56(3-m),168,336)` for `m` intact bindings. One stale binding gives 280/56/168/336. Independent quarantine gives 280/0/224/336. | A valid but stale record bypasses the resolver. More capacity and exact string matching do not repair it. |
| T2 basis, metric, representation | Bucket index and full scan return the same binding. Literal comparison counts are 280 versus 504. The stale literal result is unchanged because neither representation supplies freshness evidence. | Representation changes preserve the observation fiber. |
| T3 dual, quotient, inversion | An independent trusted build comparison converts 56 wrong answers to 56 abstentions. Two worlds with the same tag `aa`, query `e1`, and word can have different true starts. All 16,384 word-dependent policies were enumerated. | Best paired utility is 0, with 2,187 maximizers. An identically corrupted reference adds no information. |
| T4 certificate | A truth function factors through an observation encoder exactly when truth is constant on every observation fiber. The paired worlds violate that condition. A truthful independent world bit permits all 14 correct answers. | **TRUE_BEDROCK** for fiber constancy. Full-tag equality as freshness evidence is **FALSIFIED**. Fast-path use requires an independent validated immutable build. |

## 3. Order convention and order loss

| Test | Independent result | Verdict |
|---|---|---|
| T1 prototype, capacity, bug | With left-to-right words, `AB=(2,0,1)` and `BA=(1,2,0)`; state 0 gives 2 and 1. The earlier label swap was a convention mismatch, not a capacity result. | Pin the word convention in data and code. |
| T2 basis, metric, representation | All 1,533 word-start cases through length eight were enumerated. Left and reversed application disagree in 672 cases. Counts by length 0 through 8 are `0,0,6,0,30,0,126,0,510`. Every typed path remains injective. | Transposition and reversal preserve the exact distinction. |
| T3 dual, quotient, inversion | `inverse(AB)=BA`. An additive relation sum maps AB and BA to the same `(1,1)`, while typed endpoints differ for every start. Odd-length reversal agrees here because the product is an involution; even-length 3-cycles expose the inverse. | Commutativity quotients away order. |
| T4 certificate | Ordered typed composition is proved by induction on word length. A decoder seeing only a commutative sum and start cannot separate equal observations with different targets. | **TRUE_BEDROCK** for ordered composition and the commutative-sum bound. A universal impossibility of vector composition is **FALSE_BEDROCK_SUSPECT** because one-hot permutations compose exactly. |

## 4. Affine rank-2 kill

| Test | Independent result | Verdict |
|---|---|---|
| T1 prototype, capacity, bug | On three basis keys, distance decisions and affine-score decisions agree over the exact query grid. The full route needs no additional latent reader. | Kill the extra stage as redundant computation, not the resolver itself. |
| T2 basis, metric, representation | 7,776 exact gap identities pass over four metrics, including a full positive-definite matrix, every reference key, and all query grid points. Changing metric can change the winner from ID 0 to ID 1. | Coefficient representation changes preserve gaps for each fixed metric, not winners across metrics. |
| T3 dual, quotient, inversion | Distance minimization and score maximization differ by a common query term. Subtracting a reference score quotients out that common term. Contrast rank is 2 for three basis keys and 3 for four. | Pairwise gaps are the conserved quantities. |
| T4 certificate | For four keys, the fixed projection `(s0-s3,s1-s3)` maps both `q=(0,0,2,0)`, a unique ID-2 winner, and `q=(0,0,0,0)`, a four-way tie, to `(0,0)`. No decoder of that projection alone can distinguish them. | **TRUE_BEDROCK** for sufficient rank to preserve every pairwise gap. A universal fixed-rank-2 claim is **FALSIFIED** for four keys. Nonlinear label-only classifiers remain outside this linear rank bound. |

## Recursive peel

The common attractor is preservation of task-relevant distinctions, not shared vocabulary. The erasure boundaries are absolute Gram statistics, observation fibers that omit source freshness, commutative relation sums, and linear projections that omit pairwise gaps. Dual checks help only when they add independent information: signed Gram versus frame operator, trusted build versus the same tag, reversed product versus additive sum, and distance gaps versus affine contrasts.

The cancellation checks also peel themselves. A trusted reference can share the same corruption. A metric change can reverse a winner. The rank certificate covers linear gap reconstruction, not every nonlinear classifier. Those broader claims remain explicitly open rather than promoted to bedrock.

## Reproduction and hashes

```sh
export CUDA_VISIBLE_DEVICES="" PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B flash_arch_sop27_independent.py
python3 -I -O -B flash_arch_sop27_independent.py
python3 -I -B -W error flash_arch_sop27_independent.py
```

The driver has zero bare `assert` statements and zero float constants. Runtime is about one second per mode.

- `flash_arch_sop27_independent.py`: `cc2307b6618b7201b22d789afa434e9e4f249865639548e8c7b943a910814f7b`
- `flash_arch_sop27_I_B.json`: `fb7ee618858ea221496d3a67da0662bef9bb21be0114988af3e5e48d4f32af69`
- `verify_arch_why_peel.py`: `66b60ef0681abaaca0c3eab20c9894d9e55f6b7710da8232f3a58f0e49c5e6aa`
- `ARCH_WHY_PEEL_VERIFIED.txt`: `af424b4ae7b6df4c8ea76d176b6157f45b6b22b26b2338bc2546159398c3653f`
- `SOP27_WHY_PEEL_ARCH_ENGRAM_OMEM.md`: `a0d5c96458de81425538aa3307c0b2cd5168502a5728b753ff786c3a3e6f8685`
- `SWARM_ARCH_CONVERGENCE_REPORT.md`: `649c3d1db199c6c5bc289bd87bd1b861c19e289e786b4a100ceab4e783775787`
- `SEQ8_ADVERSARIAL_RECEIPT.md`: `c657cc4bacaaecc8b9f1b0256eabe66ed112ce23703825fbdf2b5a4cb312219e`
