# AUDIT VERDICT — LOCAL20 & LOCAL23 (independent blinded verification)

Date: 2026-12-27. Auditor: independent adversarial pass, zero shared code.
Sandbox: `$HOME/.cache/aletheia-snaps/audit_dts12_girth8/` (deleted after audit; sources untouched).
Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`.
## Package A — 12 DTS(n,k) records (local23_combinatorial_designs_records)

| # | Check | Result |
|---|-------|--------|
| 1 | `sha256sum -c SHA256SUMS` pre/post zip extract; junk scan | PASS — 30/30 both; 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Fresh independent verifier (own parser, own constants) | PASS — 121 rulers, 2,940 positive diffs, all strictly distinct; every ruler starts at 0, strictly increasing, k+1 marks, max mark == scope (143,169,194,219,245,271,320 / 316,350,389,460,497) |
| 2b | Submission oracles `-I -B`, `-I -O -B`, `-I -B -W error` + tamper | PASS — `replay.sh` RC=0; direct.py + shifts.py 3/3 modes; bind.py matched 12 Lean literals; tamper.py rejected 156 altered inputs / 1092 tests; C++ replay byte-exact, check.cpp 2940 distances |
| 3 | Lean clean rebuild + fresh kernel | PASS — toolchain `v4.37.1`, only `import Init`, no `sorry`/`axiom`; `lake build --wfail` RC=0; 15/15 `#print axioms` report ZERO axioms; `lake env leanchecker --fresh -v Triangles` RC=0 |
| 4 | Honest scope | PASS — README/FINDINGS state "smallest published upper bound I found", "minimum scopes may be smaller", "no claim of optimality or independent priority" |
| 5 | Prose gate + hygiene | PASS — `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings; 0 hits for `/home/`, `/Users/`, `LOCAL20/23`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets |
| 6 | Teardown | PASS — sandbox deleted; source `sha256sum -c` re-run: 30/30 RC=0, digest unchanged |

**A verdict: 7/7 PASS.** SHA256SUMS digest: `c45bd5cc81f755b18af3678c68a3168e4a64c3168ae22ff09f71b2dd1cc8ed96`

deliverable zip `difference-triangle-sets.zip`: `07875d14ae4fa2fe7b949f868fe2fc9f11f8a0c33e2192c70232fea8f6e27cc9`

## Package B — 8 girth->=5 Turán records + 23 rows (local20_extremal_c4_golomb_records)

| # | Check | Result |
|---|-------|--------|
| 1 | `sha256sum -c SHA256SUMS` pre/post zip extract; junk scan | PASS — 19/19 both; 0 build junk |
| 2 | Fresh independent verifier (own block parser, own triangle/C4 counters) | PASS — 31 graphs, 26,571 edges; 8 primary n=137..144 with m=715,724,733,742,750,759,767,776 exact; plus 23 rows (n=146..171); simple undirected, u<v, no dups, 0 triangles, 0 four-cycles in ALL 31 |
| 2b | Submission oracles 3 modes + tamper + C++ | PASS — `test.py` RC=0 (intersect.py + paths.py 3/3 modes, 124 planted cycles x3 rejected, 60 damaged files rejected); `verify.cpp` (tr A^3 / tr A^4) RC=0; `search.cpp` replay byte-identical to `edges.txt` and `cuts.txt` |
| 3 | Lean clean rebuild + fresh kernel | PASS — toolchain `v4.37.1`, only `import Init`, no `sorry`/`axiom`; `lake build --wfail` RC=0; 63/63 axiom reports list only `propext, Classical.choice, Quot.sound`; `lake env leanchecker --fresh -v Girth` RC=0 |
| 4 | Honest scope | PASS — README: "exact maxima remain open"; FINDINGS separates 8 main records from 23 "further table updates" reachable by deletion/extension from published graphs; deletion maxima (e.g. 740 < 742 at n=140) stated exactly |
| 5 | Prose gate + hygiene | PASS — gate: 0 failures, 0 warnings; 0 hygiene hits |
| 6 | Teardown | PASS — sandbox deleted; source `sha256sum -c` re-run: 19/19 RC=0, digest unchanged |

**B verdict: 7/7 PASS.** SHA256SUMS digest: `2a333235ef324fc73f8136d4fa2bd6d791816a20b5ff846655b0ce0b5f3ebba9`

deliverable zip `girth-five-graphs.zip`: `7b174a3b1b2aa4936661014d90bb7a10795a3165711f6e3bea2c21f93a19b7c6`

## Defects found

None. No checksum mismatches, no repeated distances, no triangles/C4, no hidden axioms or `sorry`, no build junk, no leaked paths/IDs/secrets, no overclaiming in prose. Both packages are cleared for repository publication.
