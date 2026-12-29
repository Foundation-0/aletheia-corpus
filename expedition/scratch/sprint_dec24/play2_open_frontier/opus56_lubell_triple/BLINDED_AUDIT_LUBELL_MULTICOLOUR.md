# VERDICT: FAIL

The positive-colour Lean results passed fresh kernel verification and the independent exact checks. The delivered directory contains 120 unlisted build files. Of those, 29 disclose build-host paths and internal directory names.

| Gate | Result | Receipt |
|---|---|---|
| 1. Manifest and base files | FAIL | 22/22 hashes matched. One pre-existing `.lake/` tree held all 120 unlisted files. The eight base files matched the local earlier deliverable byte for byte. The cited Git commit was unavailable locally. |
| 2. Build, kernel and axioms | PASS | Guarded clean build, fresh checker with module path, and both axiom audits returned 0. Build warnings 0. |
| 3. Statements and non-vacuity | FAIL | All advertised positive-colour bounds and attainment statements are substantive and correctly encoded. `Splits` differs from the empty union at `k = 0`, which the prose does not exclude. |
| 4. Independent rational oracle | PASS | All legal subsets and colourable unions for `n = 4, 5` accounted for. Exact maxima for `k = 1,…,5`, all requested witnesses and both gaps verified. |
| 5. Python mode parity | PASS | One script, RCs 0/0/0, byte-identical stdout, 0 stderr bytes, 0 AST `assert` nodes and 0 bytecode artifacts. |
| 6. Claims, scope and prior art | FAIL | All eight theorem references and stated source counts matched. The search scope, zero-colour wording, equality scope and leak receipt have defects below. |
| 7. Release hygiene | FAIL | `apros --dupes --strict` 0/0, RC 0. Directory scan found 450 host-token hits and 420 internal-token hits on 135 lines. Final manifest 22/22. |

Paths below are relative to `deliverable/`, except **Report** = `OPUS56_LUBELL_TRIPLE_REPORT.md`.

## Integrity and Lean receipts

- Manifest SHA-256 `202a34a8c76fdc7d2aaebc4c73deba8e55abdfdc6a88181486530fbc0d9d12d4`. The manifest itself is excluded from the stray count. At intake and exit there were 143 regular files, 0 symlinks, 0 `__pycache__` and 0 `.pyc`. All 143 file hashes matched across both inventory snapshots.
- `lakefile.toml:1–13` defines two local libraries and `lake-manifest.json:3` has `packages: []`. `lean-toolchain:1` pins `leanprover/lean4:v4.37.1`. The import graph ends at implicit `Init` in `LubellRigidity/Arith.lean`. No Mathlib.
- Shortcut scan across the multicolour modules and umbrella found 0 comment hits and 0 code hits. Across the base there were 0 code hits, one banned-word comment hit (`LubellRigidity/Arith.lean:2`, “axiom”) and two additional `Classical.choice` mentions in comments (`Arith.lean:4`, `LubellRigidity/Main.lean:6`).
- Staged sources excluded the observed cache. Every Lean command ran through `host_resource_guard.py --exec --pool lean --wait-seconds 900 --timeout-seconds 600`. Lean reported version 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. `lake build --wfail` returned 0 with 34 jobs and 0 warnings.
- The bare fresh checker returned 1 in the initial shell with “Could not find any oleans for: LubellMulticolour”. With staged `.lake/build/lib/lean` on `LEAN_PATH`, the direct `$HOME/.local/bin/leanchecker --fresh LubellMulticolour` returned 0. The README’s `lake env leanchecker --fresh LubellMulticolour < /dev/null` also returned 0.
- `lake env lean AxiomAudit.lean` returned 0. Output matched `axiom_audit.txt` byte for byte (SHA-256 `3f62c9d9a8bf4b32ff5fe49cf018d24976670deedce819b62871ae01d4b64826`). It covers 85 named new theorems and three named base theorems. Across the 88 rows the frequencies for `[]`, `[propext]`, `[Quot.sound]`, and `[propext, Quot.sound]` are 5, 8, 3, 72.
- A separate Lean environment walk audited all 94 multicolour theorem constants, including eight generated `Two` projections and one generated `sixTone` proof. RC 0. Frequencies in the same order were 13, 9, 3, 69. No `Classical.choice`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

## Theorem and encoding inspection

- `LubellRigidity/Sets.lean:148,156,159,173` gives Boolean subsets of `Fin n`, the two inclusion relations and cardinality. `LubellRigidity/Layers.lean:14–28` excludes both endpoints and requires all four non-inclusions for the isolated member. `Good` adds duplicate exclusion.
- `LubellRigidity/Main.lean:14–31,98–104` uses cross-multiplied fractions and sums `1 / C(n,|X|)`. `Arith.lean:55–58` is Pascal’s recurrence. `LYM.lean:140–153` gives factorial-scaled `wt` with exact conversion to Lubell weight. `LubellMulticolour/Upper.lean:83–94` encodes `k + a/C(n,2)` with positive denominator on the stated domain.
- `LubellMulticolour/Upper.lean:17–28` filters a total `Sub n → Fin k` into disjoint classes and requires every class legal. For positive `k`, overlapping covers can be made disjoint by assigning each member to one covering class, and a colouring of the family extends to the whole lattice using a default colour.
- **Zero-colour defect** at `LubellMulticolour/Upper.lean:28`, `README.md:3,27` and **Report:3,9**. The union of zero families is empty. Lean’s `Splits 0 []` is false because `Sub n` contains `empty n` and `Fin 0` has no element. A staged Lean counterexample check returned 0. All headline value theorems in the stated table stay in the positive domain.

| Source | Verified statement |
|---|---|
| `LubellRigidity/Main.lean:294,298` | `strong_lubell` for `n ≥ 4` gives a legal, duplicate-free witness and a universal upper bound at `1 + 1/C(n,2)`. |
| `LubellMulticolour/Values.lean:178` | `main_value` assumes `n ≥ 4, k ≥ 2, k = 2 ∨ k + 3 ≤ n`. Attainment and universal upper bound both use `k + 2/C(n,2)`. |
| `LubellMulticolour/Values.lean:170` | `near_value` assumes `n ≥ 5, n ≠ 6, k + 2 = n`. Both clauses use `k + 1/C(n,2)`. |
| `LubellMulticolour/Values.lean:288,301` | `six_value` gives both clauses at `n = 6, k = 4, 41/10`. `full_value` gives both at `n − 1` for `n ≥ 2, n ≤ k + 1`. |
| `LubellMulticolour/Upper.lean:44,134` | For any point, a heavy class has its singleton or co-singleton colour. Equality forces two distinct classes equal to `F_M` and `F_(Mᶜ)`, with `|M| = 2` or `n−2`. The family definition is at `LubellRigidity/Rigidity.lean:14`. All other class weights equal 1. |
| `LubellMulticolour/Gap.lean:309`, `Middle.lean:161` | `anti_gap` requires a present minimum-rank set and a missing set of that rank. `pair_gap` requires a legal family in ranks `[2,n−2]` and a present and missing pair or co-pair. The loss in each case is the indicated reciprocal binomial coefficient. |

## Exact oracle and Python receipts

The fresh Python oracle used only the standard library. It generated all proper-set triples with exactly one comparable pair, then enumerated legal subsets by excluding those triples. For colourings it generated unions of legal classes and took their downward closure. A legal cover can always be disjointified, and all weights are positive, so containment pruning preserves all feasible unions and the maximum. A bitset downward closure counted each distinct feasible union once. Counts below are by union, independent of how many colour assignments realize it.

| `n` | Legal families | Exact maxima for `k = 1,2,3,4,5` | Distinct colourable unions in the same order |
|---|---:|---|---|
| 4 | 374 | `7/6, 7/3, 3, 3, 3` | `374, 10064, 16384, 16384, 16384` |
| 5 | 11479 | `11/10, 11/5, 31/10, 4, 4` | `11479, 10858116, 571832375, 1073741824, 1073741824` |

- Forbidden triples counted 192 and 1,980. Maximising unions numbered `6,3,1,1,1` and `20,10,20,1,1` respectively. The rank partition covers the whole proper lattice for `k ≥ n−1`. Empty classes allow further colours.
- `anti_gap` checked 918 and 128,760 ordered `(F,P,M)` instances. Endpoint antichains cannot satisfy the missing-same-rank hypothesis. `pair_gap` checked 480 and 93,600 instances per direction for `n = 4` and `5` respectively. For `n = 4` the two directions coincide.
- For `six_value`, use the classes with bitmasks `{1,4,16,21,31,55,61}` and `{2,8,32,42,47,59,62}`, and the full ranks 2 and 4. Bit `i` denotes point `i+1`. Class sizes `7,7,15,15`, weights `21/20,21/20,1,1`, union size 44, union weight `41/10`. All class pairs are disjoint. Every class has 0 endpoints and 0 forbidden triples.
- `main_value` witnesses at `n = 4,5,6,7,8` gave the respective weight lists `[7/3]`, `[11/5]`, `[32/15,47/15]`, `[44/21,65/21,86/21]`, and `[29/14,43/14,57/14,71/14]` in increasing permitted `k` order. `near_value` at `n = 5,7,8` gave `31/10,106/21,169/28`. `full_value` at `n = 4,5,6` gave `3,4,5` for each of `k = n−1,n,n+1`. Class legality, disjointness and exact weight all passed.
- Oracle RC 0. Script SHA-256 `d02ab157a0fadf27f2d420bb90fa3e0bc23549160de2b4544bf20b7a7f20156e`. Stdout SHA-256 `0dbc6794b310d1b06c55f585b1bea4b9b7e259ba8aaa12cf89b3ba9f4cebc079`.
- `verify/check_multicolour.py` ran under Python 3.14.8 with `PYTHONDONTWRITEBYTECODE=1` in the modes `-I -B`, `-I -O -B` and `-I -B -W error`. Common stdout SHA-256 `3a5ea1d80a9884ce78167518e4ab867052a35c5697b748682870b1716a9bc7b8`. It checked 35 attainment witnesses, the two exhaustive gap values `5/6,9/10`, and two negative controls.

## Documentation and provenance defects

- **`README.md:81`, Report:31, `verify/check_multicolour.py:4–5,75–98,139–145`.** The exhaustive loop runs only through `k = n−1`. For higher colours the full-lattice value follows by containment and padding. The script checks witnesses there but prints no exhaustive higher-`k` results.
- **`README.md:101`, Report:36.** Weight-one classes are explicitly unclassified. The README implies the unresolved `k = n−2` equality scope but omits the specific limitation. The report’s blanket wording overlooks the classified `n = 4, k = 2` case. The unclassified near-diagonal cases have `n ≥ 5`.
- **`README.md:29–35,49,65`, Report:20–22.** The README identifies `pair_gap` as a proof step without stating its standalone scope for both pairs and co-pairs. Its prior-art status is left implicit in both documents. Both prior-art lists also omit LyLyTM’s earlier finite computations and use of `F_M`, recorded in the local earlier README at line 60. That record credits finite computations, with a general proof credited separately.
- **Report:5–6.** The “verbatim” quotation is an ASCII paraphrase. In particular the local paper source at lines 310–316 maximizes over legal families `F ⊊ 2^[n]`. The paper’s authorship, date, exclusion conditions, weak bound, and small maxima match the cached source at lines 71–91, 301–337 and 1825–1849. The 22 December date is in the local abstract snapshot. The local bridge matches the formal-conjectures formulation. The original #12705 head file was unavailable on disk.
- **`README.md:61,65,105`, Report:3,20–24,37.** Local written proof snapshots and the Mathlib source support the earlier single-family attribution. The local base build substantiates the rigidity and Ramsey claims. The source paper states its Ramsey result for `k ≥ 2`. The eight local base files matched the preceding deliverable, but the local Git workspaces lacked `f8dc5e401f850b96ea20ad095d327e1253dafb0a` for an independent PR-head comparison. Online priority, search history, public comment state, and historical posting/review claims remain unverified under the on-disk scope.
- **Report:32.** The manifest count, digest and apros receipt reproduce. Its zero-leak receipt fails on the delivered tree. The 22 hashed payloads themselves have 0 requested leak-token hits.
- The report’s eight theorem signatures, names and source line numbers match. The new modules have 85 explicit theorems and 1,618 lines, or 1,624 with the umbrella. The eight base modules have 168 theorems and 2,348 lines. The README’s file descriptions match the modules.

## Exact release defect locations and closeout

All entries in the following expansion are unlisted. For each stem in the table, the paths are `.lake/build/ir/<stem>.{c,c.hash,setup.json}` and `.lake/build/lib/lean/<stem>.{ilean,ilean.hash,olean,olean.hash,trace}`. Each brace item denotes a separate file. The table gives every line with a host or internal token. Ranges in the setup column include even lines only.

| Stem | `setup.json` lines | `.trace` lines |
|---|---|---|
| `LubellMulticolour` | 8–34 | 10, 40 |
| `LubellMulticolour/Exact` | 8–30 | 10, 26 |
| `LubellMulticolour/Gap` | 8–26 | 10, 26 |
| `LubellMulticolour/Lower` | 8–24 | 10, 26 |
| `LubellMulticolour/Middle` | 8–28 | 10, 25 |
| `LubellMulticolour/Upper` | 8–22 | 10, 25 |
| `LubellMulticolour/Values` | 8–32 | 10, 26 |
| `LubellRigidity/Arith` | 0 hits | 10, 23 |
| `LubellRigidity/Cost` | 8–12 | 10, 25 |
| `LubellRigidity/LYM` | 8–10 | 10, 25 |
| `LubellRigidity/Layers` | 8–14 | 10, 25 |
| `LubellRigidity/Main` | 8–18 | 10, 26 |
| `LubellRigidity/Ramsey` | 8–20 | 10, 25 |
| `LubellRigidity/Rigidity` | 8–16 | 10, 25 |
| `LubellRigidity/Sets` | 8 | 10, 25 |

The scan read all 143 files, including binaries. It counted 225 `/home/`, 225 username, and 210 hits for each of the two internal directory markers. Other requested path and internal-ID markers, secret patterns and broken relative links produced 0 hits. The README’s five external links were assessed only as on-disk references. `audit_work/` was deleted. Final `sha256sum -c SHA256SUMS` returned 0 with 22 OK entries. The pre-existing cache was preserved for this read-only audit.
