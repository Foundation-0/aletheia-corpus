VERDICT: PASS

Blinded independent verification audit of `deliverable/` (LPI-405 hybrid graph/ML transfer study).
All work performed in an isolated snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi405_hybrid_graph/pkg/`;
the source deliverable was never modified. Auditor scripts share zero code with the package.

| # | Check | Result | Evidence |
|--:|:--|:--|:--|
| 1 | Pre-audit checksums & cleanliness | PASS | `sha256sum -c SHA256SUMS`: 43/43 OK, 0 failures, exit 0; 0 `.lake/`/`__pycache__`/`.pyc`/`.html` in source and snapshot pre-build |
| 2 | Static hygiene & leak scan | PASS | AST scan of 8 `.py` files: total `ast.Assert` = 0; grep across all files: 0 `/home/` paths, 0 usernames, 0 U+2014 em-dashes, 0 tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `WHY_PEEL`, `V1`-`V20`), 0 model/vendor/CLI names (only the required `leanprover/lean4:v4.37.1` toolchain identifier) |
| 3 | 3-mode Python parity & exact replay | PASS | `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json` (`2c8e04b2...44f1`); 9/9 runs (`replay.py`, `check_modes.py`, `verify_exact_oracle.py` x modes `-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with 0 bytes stderr; all 9 CSVs + `oracle_replay.txt` + `mode_checks.json` byte-identical pre/post (sha256 verified); source review of `study.py`, `sequence.py`, `graphs.py`, `interface.py`, `common.py`: paired seeds, symmetric `a-b` differences, disjoint train/test RNG streams, no leakage or budget asymmetry found |
| 4 | Lean 4 formal verification | PASS | All 13 `.lean` files import only project modules rooted at `Init` (0 Mathlib); 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`; `bash lean/check.sh` exit 0, 0 warnings, fresh-kernel `leanchecker --fresh` replay OK, output matches `lean_replay.txt` except build-timing lines; independent auditor-written `#print axioms` script (own theorem parser, 280 theorems found): 280/280 printed, 0 missing, 0 `sorryAx`, axioms used only subset of `{propext, Classical.choice, Quot.sound}` (28 depend on none) |
| 5 | Independent zero-shared-code statistical spot-audit | PASS | Standalone stdlib script (imports nothing from `pkg/`), 60/60 checks PASS: 11/11 sign tests recomputed from `pairs.csv` match `primary.csv` exactly (9 pass Holm at alpha=0.05, 2 tie on all 16 seeds, 0 losses); depth-128 parallel 3072/3072 vs pure/series tied 1051/3072; wrong command wrong at 6144/6144 prefixes; depth-32 rigid/vote/filter 1208/2529/2543 of 3072; clean graphs scorer/audit/greedy tied 1728/1728; LP hits minimum 1591/1728 vs greedy 1551/1728 (means 337/432, 4339/5184, 523/576 verified); noisy recovery 860/3072 answered, 733/860 correct, fallback 4379/9216 (Z2 19/32, S3 1643/4608), BP 2492/3072; interface 0/432 narrow and 144/144 full zero-error for both protocols; stress equality 525/65536 (7-bit) and 63/65536 (10-bit) false matches, 0 missed equal pairs; stress-arm losses 46521/65536 and 38303/65536 confirmed in raw data and disclosed; explicit N0/N1 attribution, zero N2 claims |
| 6 | External prose gate | PASS | `verify_apros_gate.py --dupes --strict` on `FINDINGS.md`, `README.md`, `HYBRID_GRAPH_TRANSFER_REPORT.md`: each `0 failure(s), 0 warning(s)`, exit 0 |
| 7 | Post-audit cleanup & source integrity | PASS | Snapshot directory removed completely; source deliverable re-verified: `sha256sum -c SHA256SUMS` 43/43 OK, untouched |

Defects: none found.

Notes (non-blocking observations):
- `lean/check.sh` output differs from `lean_replay.txt` only in lake build timing lines (e.g. `Built HybridAlgebra.Sum (360ms)` vs `(330ms)`); all substantive lines identical.
- The independent auditor `#print axioms` file happened to be textually identical to `Check.lean` because both derive names by the same namespace-aware parse; it was generated and run independently by the auditor.
- The string `leanprover/lean4:v4.37.1` appears in `lean/lean-toolchain`, `lean/check.sh:13`, `lean_replay.txt:1`; this is the mandatory Lean toolchain identifier, not an authoring-environment leak.

Ship recommendation: PASS — all 7 checklist items verified independently with exact counts; ship the deliverable as-is.
