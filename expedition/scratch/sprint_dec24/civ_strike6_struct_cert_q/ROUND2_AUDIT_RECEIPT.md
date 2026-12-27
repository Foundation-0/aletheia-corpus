# StructCert-Q independent audit receipt

**Ready for local PR staging** in `[REDACTED_SECRET:private_org_ref]` at `studies/struct-cert-q/`. The sealed payload is the contents of `deliverable/`. This receipt stays outside it. No branch, push or PR was created.

## Measured results

Python 3.14.8, standard library only. The baseline was replayed in a separate copy before edits. Both builds reproduced their own four certificate files byte for byte.

| Check | Before | Sealed |
|---|---|---|
| Independent acceptance | 4/4 | 4/4 |
| Continuous steps | 1,201 | 1,205 |
| Mutation kills | 50/50 | 132/132 |
| False accepts / crashes in each suite | 0 / 0 | 0 / 0 |
| Additional arithmetic controls | None | 826/826 |
| Separate replay without hashes | None | 4/4, 347 matrices, 1,860 positive leading minors |
| Explicit float calls / math module calls / floating literals | 24 / 6 / 24 | 0 / 0 / 0 |
| Manifest entries verified | 10/10 | 11/11 |

The original suite missed five reproduced accepts. With pins disabled it accepted a weaker acceleration, a nonlinear target below twice collapse, a larger clearance and a weaker decay rate. It also accepted a halved linear tail matrix under normal verification. The new suite rejects all five. A separate CLI regression covers two paths with the same basename.

## Repairs and proof checks

* **Claim binding and parser.** Production checks both digests. Direct field comparison after mathematical replay rejects even valid substitutions for the published problem. The 132 cases run twice. The second pass skips hashing for 131 cases and keeps the self-digest check for the digest-only swap. The second pass returned 70 math, 57 schema and 5 binding rejections.

* **Input limits.** The original canonical rational grammar, duplicate detection and non-finite token filters held. Added explicit integer and nesting limits, ASCII parity, rejection of negative integer zero, booleans and null, and tests for escaped duplicate keys, exponent tokens, oversized strings, underscores and spaces. CLI results now preserve every path. The suite requires all four expected names.

* **Arithmetic.** Replaced truncated trigonometric terms and an implicit rounding allowance with exact consecutive partial sums. The checker uses decimal intervals independently of the engine's dyadic balls. Reviewed Picard existence, Taylor remainders, signed products, positive division, convolutions, interval ordering, pulse extrema and switch alignment. The proofs use whole-step boxes.

* **Engine.** Removed floating proposals and diagnostics. Survival reuses a fixed rational seed. Other matrix proposals use exact solves. The engine rechecks the rounded tail forms against exported endpoints. Instrumented rebuild and replay found rational operands in all 87,633 engine and 11,452 checker divisions. Static scans found no bare assertions. The checker imports no engine code.

* **Seismic.** The dissipation sign, strict displacement bounds and all 16 corners held. The same matrix raises the acceleration bound from 0.700 to 0.756 m/s². It fails at 0.757. Corrected strictness at the origin. Both tails now satisfy the reported whole-time peaks of 0.098725 and 0.110313 m, closing the gap to the earlier 0.120 m tail test. The nonlinear target must reach twice collapse.

* **Vertical.** Replaced a global monotonicity claim with signed comparisons. The old cosine argument stopped at 0.100 rad while the report quoted a larger tilt. A 0.110 rad comparison cap, strict impact test and integrated hold bounds now cover the entire aligned rectangle. Its lower corner moves from 0.198 s and 0.310 m to 0.186 s and 0.292 m. The original point remains included.

* **Bridge.** The 11 bare and 21 damped cells, 256 matrix corners, initial vertices and both Chetaev endpoints passed. A heave energy bound forces rate escape at 40 m/s by 32,768 s for the specified start. Corrected the 70 m/s witness time from 33.6 to 33.625 s. Independent determinant expansion and Lagrange interpolation confirmed the quartic crossing and negative derivative bound.

The bare local threshold narrowed from (38,40] to (39.231934,39.231935) m/s. The damped gain over it improves from at least 18.75% to above 21.074833%. The full-box ceilings remain 38 and 47.5 m/s. The vertical gap remains unclassified. All results apply to the illustrative models only.

## R4 and seal

The three invocations of `check_struct_certificate.py --all --json` exited 0 with empty stderr. Direct byte comparison passed for all 2,055 output bytes.

| Interpreter flags | SHA-256 |
|---|---|
| `-I -B` | `0db96d12df580519d0201668b127c41c92d40c293ffad4c5eddfb463909ee84a` |
| `-I -O -B` | `0db96d12df580519d0201668b127c41c92d40c293ffad4c5eddfb463909ee84a` |
| `-I -B -W error` | `0db96d12df580519d0201668b127c41c92d40c293ffad4c5eddfb463909ee84a` |

Baseline three-mode SHA-256 was `5efff54a1aea808e431156cc93ab9c944d3dc0c5cb2f03ea15bd19f61c8f2b30`. Survival and vertical statements changed. The modal and bridge certificates retained their original bytes.

The manifest covers every payload file except itself. Both ordinary and strict checksum checks passed. SHA-256 of `SHA256SUMS` is `0e69709d902fe040ff883a6fde222a998ed0b437a287c3bba7d28bb88a0e4772`.

No bytecode caches were present. All three public documents had zero home paths, em dashes or internal identifiers. The requested README gate with `--dupes --strict` passed with zero failures and zero warnings. Both companion documents passed the same gate.
