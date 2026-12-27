## VERDICT: PASS

Blinded independent verification audit of `v13_stochastic_algebraic_coupling/deliverable/`. All work performed in an isolated snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra/pkg/` (since deleted). Source deliverable never modified.

| # | Check | Result | Evidence |
|:--|:--|:--|:--|
| 1 | Pre-audit checksums & cleanliness | PASS | `sha256sum -c SHA256SUMS`: 27/27 OK, 0 failures. Zero `.lake/`/`__pycache__`/`.pyc`/`.html` in source and snapshot. |
| 2 | Static hygiene & leak scan | PASS | AST scan: 0 `ast.Assert` in both `.py` files. Zero `/home/` paths, usernames, em-dashes (U+2014), tracking codes (`LPI-`/`SOP-`/`EXP-Q`/`Track S`/`CS-`/`AUDIT-`/`WHY_PEEL`/`V1..V20`), model/vendor/CLI names across all files. |
| 3 | 3-mode Python parity & cert replay | PASS | `verify_hybrid_algebra.py` exits 0, 0-byte stderr, byte-identical stdout in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`); stored files match. Cert checker: 37 accepted / 70 rejected / 30 distinct tags — matches `receipt.json` counts (37/70/29/30) and FINDINGS.md exactly. |
| 4 | Formal verification (Lean 4 Init-only) | PASS | All imports `HybridAlgebra.*` (Init-only transitive); 0 `Mathlib`/`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`. `bash lean/check.sh` exit 0, no warnings, fresh-kernel replay OK. **Independent axiom audit** (own parser + own `#print axioms` file via `lake env lean`): 425/425 theorems found, 0 missing, 0 `sorryAx`, 0 custom axioms — only `{propext, Classical.choice, Quot.sound}` (tally: 308 all-three, 44 propext, 35 none, 26 choice+propext, 12 Quot+propext). |
| 5 | Independent zero-shared-code math spot-audit | PASS | 55/55 checks in a standalone stdlib script importing nothing from `pkg/`. See numbers below. |
| 6 | External prose gate | PASS | `verify_apros_gate.py --dupes --strict` on FINDINGS.md, README.md, STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md: all 3 PASS, 0 failures, 0 warnings. |
| 7 | Cleanup & post-audit integrity | PASS | Snapshot `rm -rf`'d. Source re-verified: 27/27 `sha256sum` OK, 0 leftover build artifacts. |

### Spot-audit numbers (independently recomputed)

- **Dobrushin**: channel `[[9/10,1/10],[1/10,9/10]]` stochastic; `alpha = (1/2) max ||P_i - P_j||_1 = 4/5`; flip rate `1/10`; `(4/5)^6 = 4096/15625`; independent 6-step TV propagation of `mu=[1,0]` vs `nu=[0,1]` gives exactly `4096/15625`; `mu_trace` matches step-by-step propagation.
- **S3 holonomy** (own left-to-right permutation composition): `frustrated_commutator` walk `a,b,a^-1,b^-1` with `a=[0,2,1]`, `b=[1,0,2]` yields `[2,0,1]` = claimed, equals the commutator `[a,b]`, nontrivial, and `a*b != b*a` (genuinely non-abelian). `frustrated_perms` holonomy `[2,0,1]` confirmed, walk closed. **Abelian Z/2**: `frustrated_triangle` holonomy = 1 (mod 2), walk closed, edge-label sum = 1 (frustrated).
- **K4 (all-odd, Z/2)**: brute-force min over all `2^4=16` labellings = **2** (witness `[0,0,1,1]` violates exactly 2 edges). Fractional packing: 4 triangles x `1/2`, total = **2** = floor, max edge load = 1 <= cost. Max edge-disjoint frustrated cycles = **1** (from 4 frustrated triangles) — disjoint cycles prove only 1, half-weights prove 2, matching FINDINGS.
- **K5 (all-odd, Z/2)**: brute-force min over all `2^5=32` labellings = **4**. Fractional packing: 10 triangles x `1/3`, total = **10/3** = floor, max edge load = 1 <= cost. LP gap `4 < 10/3 + 1` holds; `ceil(10/3) = 4` = minimum.
- **Interface bounds**: independently constructed fooling sets — equality `2^k` (k=2,3,4), disjointness `2^k` (k=2,3,4), connectivity on `k+2` vertices `2^k` (k=2,3) — all satisfy diagonal + cross-open conditions. Certificate pairs (`fooling_equality` size 8=2^3, `fooling_disjointness` size 8, `fooling_connectivity` n=5 size 8=2^3) independently verified against the fooling conditions; `messages < size` in each.
- **Honesty/boundary**: FINDINGS.md contains a Boundaries section, states `alpha=1` is "necessary, not sufficient", disclaims N2 novelty ("No N2 claim"), scopes interface bounds to zero error. Receipt counts 37/70/29/30 match FINDINGS claims verbatim.

### Notes

- The standalone cert checker exits 1 on `certificates.json` by design (the file mixes 37 genuine + 70 tampered certificates; exit 1 = "some rejected"). The parity gate script `verify_hybrid_algebra.py` exits 0 in all 3 modes. Both produce 0-byte stderr and byte-identical output across modes.
- Three initial spot-audit "failures" were bugs in the auditor's own script (trace off-by-one, cycle-DFS pruning, a broken ceil expression) — fixed and re-run to 55/55. No defect in the deliverable was found at any point.

## Pre-ship fixes

None.
