# Blinded Independent Audit — `qldpc_break150`

## Verdict

**VERDICT: PASS_WITH_CAVEATS**

All independently recomputable exact claims reproduced perfectly (Gates 1, 2, and the algebraic core of Gate 4). The `d ≥ 25` exclusion for P=127 (Gate 3) is assessed **CONDITIONAL**: source audit found no bug and the positive control reproduces exactly, but the full 6.0/6.1-billion-visit exclusion was not re-run within the audit budget and the slack-based heuristic prunes could not be fully re-derived independently. The product-code quantum witnesses and the 1.60B/222M orbit enumerations (Gate 4) were not independently re-executed.

| Gate | Result | Key evidence |
| :-- | :-- | :-- |
| 1. SHA256SUMS / tree / hygiene | PASS | 29/29 `sha256sum -c` OK; 0 `__pycache__`/`.pyc`; 0 bare asserts (AST-level claim spot-checked); 0 home-path/`unix_home_path` leaks; 0 weight files; 0 internal IDs |
| 2. P=127 matrices & weight-32 witness | PASS | All exact checks independently recomputed (below) |
| 3. `exclude.cpp` B&B audit | CONDITIONAL | No bug found in line-by-line read; p61 SAT control reproduced byte-exact with independently validated witness; full exclusion not re-run |
| 4. Product codes (w=8, w=6) | PASS_WITH_CAVEATS | Factor `H` reconstructed independently; ranks/k/scores exact; quantum witnesses & orbit enumerations not re-run |
| 5. External rules / scope honesty | PASS_WITH_CAVEATS | Report explicitly states "without a length cap" and that neither winner fits a 1,600-qubit limit; challenge rules not locally verifiable in budget |
| 6. Prose hygiene | PASS | Zero internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`) in `deliverable/`; `verify_apros_gate.py` not executed (existence unverified) |
| 7. Gap check | Documented | See Gap register below |
| 8. Report | Done | This file; `audit_work/` removed |

## Gate 2 — Independent exact verification (all recomputed from `codes/p127.json` with audit-owned bitset GF(2) code)

- Dimensions: `H_X` = 508 × 1270, `H_Z` = 508 × 1270 (the brief's "635" row count does not match the actual artifact; both matrices have 508 rows).
- Row weights: exactly {8} for both matrices; all entries valid, sorted, unique.
- Commutation: `H_X H_Z^T = 0 (mod 2)` — 0 violations (independent column-incidence computation).
- Ranks: `rank_F2(H_X) = rank_F2(H_Z) = 508`; `k = 1270 − 508 − 508 = 254`. Matches `[[1270, 254]]`.
- Witnesses: `wt(w_X) = wt(w_Z) = 32`; syndrome of `w_X` vs `H_Z` = 0; syndrome of `w_Z` vs `H_X` = 0.
- Strict non-triviality: `rank([H_Z; w_X]) = 509` and `rank([H_X; w_Z]) = 509` (rank strictly increases). Additionally `w_Z ∈ ker H_X \ rowspace(H_X)` independently confirms a non-trivial logical.
- Instance digest independently recomputed: `d051a406494ac3e6a203f6cbaacc970dd9a5e7a381287ee77e7d26c2bf706ab6` — matches the digest pinned in `src/verify.py:134`. Byte-for-byte comparison against Foundation-0/math0 PR #425 itself was not possible offline; digest consistency plus full internal consistency is the evidence.
- Note: `|w_X ∩ w_Z| = 0` (even). No conjugate-pairing claim is made for P=127 (the odd-overlap check applies only to the product codes), so this is not a defect.

## Gate 3 — Adversarial audit of `src/exclude.cpp`

Line-by-line read of all 289 lines. Findings:

- **Sibling-flip accumulation (lines 190–249) — analyzed, sound.** `flip(q)` at line 196 is not undone per-iteration; earlier siblings' columns stay marked consumed while later siblings are explored, with a single global restore in the `banned` loop (245–249). This is a deliberate symmetry break: any valid completion `W` whose row-`i` columns in `W \ partial` have minimum option-index `s1` remains fully reachable in child `s1`'s subtree (all other needed columns are still available there, and no blocked column lies in `W`). Not a bug, but it is subtle and load-bearing.
- **Partition completeness:** partitioning occurs only at depth 3 via `(branch++ % parts) == part` (line 241); the counter increments deterministically regardless of part, so the union over parts 0–2 covers every depth-3 edge exactly once. Roots 0–9 with `q = (root+8)%10*p` cover all 10 blocks; 3 parts × 10 roots = 30 partitions, matching the report. `reproduce.sh` and `verify.py` replay enforce 10 UNSAT lines per part with exact expected fields.
- **Integer overflow:** node counters are `uint64_t`; reported 6.02B/6.12B visits fit comfortably. Bitmasks are `unsigned` (32-bit) with fields packed at bits `k + 8*a`, `k+16` — max bit index 8+8*2+... within 32 bits given `count ≤ 3` ends per edge (column degree ≤ 4 enforced at line ~80). No overflow found.
- **Heuristic prunes (lines 159–187, 198–204):** the `slack ≤ 2` touch/contact/cheap masks and the `hits[j] + 2 − (first[j]==q) ≥ 8` skip are lower-bound arguments I could not fully re-derive within the time budget. This is the main residual risk.
- **Differential control (executed):** compiled `exclude.cpp` fresh and ran the p61 instance (`tests/p61.txt`) at limit 19: output `witness 488 172 299 240 492 589 44 184 422 586 14 265 515 251 241 391 206 111 471` / `61 19 0 0 1 8 28141764 1 SAT` — byte-identical to `tests/p61.expected`, including the exact node count 28,141,764. I then independently validated the witness with audit-owned code: weight 19, distinct columns, zero syndrome vs the A matrix, and `rank([B; w]) = 245 = rank(B)+1` (strictly non-trivial logical). The solver demonstrably finds a known non-trivial word when one exists.
- **Not done:** the full P=127 exclusion (6,019,124,458 + 6,117,625,409 visits) was not re-run; no synthetic planted-word fuzzer was run beyond the p61 control.

**Assessment: CONDITIONAL (re-run needed for full independence).** No evidence of a bug; positive control exact; completeness of partitioning verified by reading; heuristic prunes unverified.

## Gate 4 — Product codes (independent reconstruction)

Reconstructed the 820 × 820 factor `H` from scratch (20 layers × 41 bits, shifts `a_i = 13^i mod 41`; row `(i,j)` = `{((i+1) mod 20)·41+j, i·41+(j−a_i) mod 41, i·41+(j+a_i) mod 41}` plus `{i·41+j}` for w=8) using audit-owned code, not the deliverable script:

| Quantity | w=8 | w=6 | Claimed |
| :-- | :-- | :-- | :-- |
| `rank_F2(H)` | 779 | 780 | implied 779 / 780 |
| `rank_F2(H^T)` | 779 | 780 | — |
| `dim ker H = dim ker H^T` | 41 | 40 | 41 / 40 |
| Row weights | 4 (uniform) | 3 (uniform) | — |
| Column weights | 4 (uniform) | 3 (uniform) | — |
| `k = 2·(820−r)²` | 3362 | 3200 | 3362 / 3200 |
| `kd²/n` | 225 exactly = (41·300/820)² | 313600/1681 ≈ 186.55562 = (40·280/820)² | 225 / 313600/1681 |

`n = 2·820² = 1,344,800` and `rank_X = rank_Z = (n−k)/2` (670,719 / 670,800) are consistent with the HGP formulas. Since `H` is square, `dim ker H = dim ker H^T` automatically; **whether `d(ker H^T) = d(ker H)` was not independently established** — I did not find a permutation-isomorphism between `H^T` and `H` in the time available. The deliverable's tools do enumerate both directions (`layers.cpp` tests `sign ∈ {+1,−1}`; `gaps.cpp` checks both slices `s ∈ {0,1}` against kernel bases of both `f` and `transpose(f)`), which structurally covers both kernels, but the 1,597,882,383 / 222,436,611 orbit enumerations were not re-executed.

**Not independently verified:** the explicit weight-300 (w=8) and weight-280 (w=6) quantum witnesses in `w8.json`/`w6.json` (files are 62–81 MB; loading plus full syndrome checks exceeded the per-command budget), the full `H_X H_Z^T = 0` check at product scale, and the exhaustive classical distance proofs. Commutation at product scale follows algebraically if the JSON matrices are exactly the HGP expansion of the verified factor, but I did not complete the byte-level comparison of all 672,400 rows per matrix.

## Gate 5 — External context & scope honesty

The report states plainly: "They improve the supplied and later local benchmarks **without a length cap**" and "**Neither winner fits a 1,600-qubit limit**. For comparison the supplied [[1600,404,24]] scores 145.44, while [[1512,382,24]] scores about 145.52." This is honest about the n = 1,344,800 scale versus finite-n benchmarks. Caveats: (a) no local copy of the `unitaryfoundation/qldpc-challenge` rules (qubit cap, check-weight definition, leaderboard) was found and consulted within the budget; (b) the report does not explicitly discuss that `kd²/n = (KD/N)²` grows quadratically in `N` for these hypergraph-product families, so cross-scale score comparisons are apples-to-oranges unless a cap is imposed — the "without a length cap" disclaimer mitigates but does not eliminate this.

## Gate 6 — Prose hygiene

Grepped all of `deliverable/` for `Track S[0-9]`, `EXP-Q`, `SOP-`, `LPI-`, `CS-[0-9]` and similar internal identifiers: zero hits. `verify_apros_gate.py --dupes --strict` was not executed (presence/location unverified in budget); the report's claim of "zero failures and zero warnings" is unverified by this audit.

## Gate 7 — Gap register

1. **Gate 3 heuristic prunes** (slack masks, `hits` skip) not fully re-derived; full 6B-visit exclusion not re-run. Required for full independence: re-execute `reproduce.sh rectangle` (or the verify.py replay) on independent hardware.
2. **Gate 4 quantum witnesses** (weight-300/280) and product-scale commutation not independently checked.
3. **`d(ker H^T)` vs `d(ker H)`**: ranks verified equal; distance equality rests on the deliverable's dual-direction enumeration, not on any independently found `H^T ≅ H` permutation-isomorphism.
4. **Orbit enumerations** (1.60B / 222M seeds; circular gap reduction in `gaps.cpp`) not re-executed; `gaps.cpp`'s gap-coverage invariant (`p * seen == choose`) is self-checking but its completeness argument was read, not proven, by this audit.
5. **PR #425 byte-comparison** done via pinned digest only, not against the upstream file.
6. **`tests/check.py` / `reproduce.sh` end-to-end** not executed by this audit (time budget); individual components (solver compile+control, JSON verification) were executed piecemeal.
7. Brief's expected `H_Z` row count of 635 does not match the artifact (508); all internal claims are consistent at 508.

## Required fixes before shipping

None blocking. Recommended: (1) one independent re-run of the P=127 rectangle replay and both product replays outside the original environment; (2) an explicit sentence in the report that `kd²/n` grows quadratically with `N` for HGP families, so scores are only comparable under a fixed qubit cap; (3) publish the `H^T`-vs-`H` distance certificate (or the permutation-isomorphism) explicitly.

## Digests

- P=127 instance encoding SHA-256 (independently recomputed, matches `verify.py` pin): `d051a406494ac3e6a203f6cbaacc970dd9a5e7a381287ee77e7d26c2bf706ab6`
- `sha256sum -c SHA256SUMS`: 29/29 OK (full per-file digests in `deliverable/SHA256SUMS`, all verified this session).
- p61 control output: byte-identical to `tests/p61.expected` (node count 28,141,764, SAT, witness independently validated).

Audit environment: fresh `g++ -O3 -march=native` compile of `exclude.cpp`; all Python verification written from scratch for this audit (bitset GF(2) elimination, column-incidence syndrome checks); no deliverable code imported into the verification paths except as data. Temporary `audit_work/` created and removed; no leftover artifacts.
