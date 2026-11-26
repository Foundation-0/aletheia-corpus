# Operational Knowledge-Factory SOP-GAP Recurrence Matrix & Pre-Audit Skill Curator

- **Schema Version:** `aletheia.sop_gap_curator.v1`
- **Built (UTC):** `2026-11-26T15:19:41Z`
- **Corpus Manifest SHA-256 (On-Disk Raw-Byte Binding):** `880a018434bdb5dbdb978616726ff56ebdb9256d047cb8ff14ae31e21b63f3ef`
- **Payload SHA-256:** `0995ab5b5c3b60efad70b9cad5d0c6fc41113003784ec17071a50fc9214177ef`
- **Report SHA-256:** `db52613587d39fba90b9123b8b55cf4b7d9df2660b78714e7d6f3e080fbf30f8`
- **Audit Corpus Scanned:** `317` verification reports (`197` containing blocker/friction signals, `62.14%` = `197/317`) + `363` `AUDIT_LOG.md` entries.
- **Promoted Candidate Skills:** `12` / `12` clusters.

---

## 1. Pure-Q Ranked Audit-Friction Recurrence Matrix

| Rank | Cluster ID | Severity | Reports Hit (`Q` / `%`) | Blocker Reports (`Q` / `%`) | Log Rows | Priority (`Q`) | Status | Candidate Skill |
|---:|---|---|---:|---:|---:|---:|---|---|
| `1` | `SOP-GAP-02` (Duplicate-Key JSON, Raw-Byte Canonicality, CRLF & Open Key Allowlists) | `CRITICAL` | `235` (`235/317`, `74.13%`) | `148` (`148/197`, `75.12%`) | `127` | `295787/312245` | `PROMOTE_TO_SKILL` | `aletheia-strict-json-receipt` |
| `2` | `SOP-GAP-12` (CI Workflow Wiring, Shell Error Traps & 3-Mode Isolated `-I` Parity) | `MEDIUM` | `297` (`297/317`, `93.69%`) | `183` (`183/197`, `92.89%`) | `332` | `291051/312245` | `PROMOTE_TO_SKILL` | `aletheia-3mode-ci-harness` |
| `3` | `SOP-GAP-07` (Mutation Testing, AST BoolOp Survivors & External-Runner Attribution) | `HIGH` | `211` (`211/317`, `66.56%`) | `143` (`143/197`, `72.58%`) | `222` | `500703/624490` | `PROMOTE_TO_SKILL` | `aletheia-r5-mutation-hardener` |
| `4` | `SOP-GAP-05` (Lean 4.36 Lexer Desyncs, Metaprogramming & Axiom / Prose-vs-Kernel Gaps) | `CRITICAL` | `157` (`157/317`, `49.52%`) | `104` (`104/197`, `52.79%`) | `6` | `223211/312245` | `PROMOTE_TO_SKILL` | `aletheia-lean4-pure-init-guard` |
| `5` | `SOP-GAP-03` (Unbound External Digests, Self-Referential Receipts & Stale Manifests) | `CRITICAL` | `128` (`128/317`, `40.37%`) | `101` (`101/197`, `51.26%`) | `14` | `208932/312245` | `PROMOTE_TO_SKILL` | `aletheia-on-disk-manifest-binder` |
| `6` | `SOP-GAP-10` (Public PR Hygiene, Host-Path Leaks, Handle Scrubbing & Merge-Tree) | `HIGH` | `181` (`181/317`, `57.09%`) | `104` (`104/197`, `52.79%`) | `82` | `80577/124898` | `PROMOTE_TO_SKILL` | `aletheia-public-pr-airlock` |
| `7` | `SOP-GAP-06` (Path Traversal, Symlink / TOCTOU, System-Path & Zone-B I/O Safety) | `HIGH` | `149` (`149/317`, `47.00%`) | `100` (`100/197`, `50.76%`) | `127` | `370061/624490` | `PROMOTE_TO_SKILL` | `aletheia-zone-b-safe-io` |
| `8` | `SOP-GAP-01` (Pure-Q / Zero-Float AST Escapes & Bare Assert Leaks) | `CRITICAL` | `108` (`108/317`, `34.06%`) | `76` (`76/197`, `38.57%`) | `248` | `177277/312245` | `PROMOTE_TO_SKILL` | `aletheia-pure-q-ast-gate` |
| `9` | `SOP-GAP-08` (Preregistration vs. Realized Mixing, Scope Overclaim & Control Leakage) | `HIGH` | `124` (`124/317`, `39.11%`) | `84` (`84/197`, `42.63%`) | `123` | `319929/624490` | `PROMOTE_TO_SKILL` | `aletheia-prereg-law4-auditor` |
| `10` | `SOP-GAP-04` (Uncontrolled Telemetry Scope & Normalization Bypass Edge Cases) | `HIGH` | `67` (`67/317`, `21.13%`) | `54` (`54/197`, `27.41%`) | `4` | `217953/624490` | `PROMOTE_TO_SKILL` | `aletheia-telemetry-scope-firewall` |
| `11` | `SOP-GAP-09` (Bare-Metal Kernel Atomic Overflow/Wrap, Spills & NaN-Blind Reductions) | `HIGH` | `51` (`51/317`, `16.08%`) | `34` (`34/197`, `17.25%`) | `0` | `33461/124898` | `PROMOTE_TO_SKILL` | `aletheia-sm86-kernel-auditor` |
| `12` | `SOP-GAP-11` (Type/Domain Validators, Bool-as-Int Leaks, Ragged Rows & Depth Caps) | `MEDIUM` | `56` (`56/317`, `17.66%`) | `43` (`43/197`, `21.82%`) | `33` | `62957/312245` | `PROMOTE_TO_SKILL` | `aletheia-fail-closed-validators` |

---

## 2. Falsifiable Pre-Audit Hardening Checklists

### SOP-GAP-02 — Duplicate-Key JSON, Raw-Byte Canonicality, CRLF & Open Key Allowlists (`CRITICAL`, Priority `295787/312245`)
- [ ] Load JSON receipts from raw bytes (.read_bytes()), failing closed on CRLF (b'\r'), UTF-8 BOM, NaN/Infinity, floats, and duplicate keys via object_pairs_hook.
- [ ] Enforce closed key allowlists on root and every nested dictionary plus iterative depth cap.
- [ ] Verify exact raw-byte canonicality and raw-byte SHA-256 via hmac.compare_digest.

### SOP-GAP-12 — CI Workflow Wiring, Shell Error Traps & 3-Mode Isolated `-I` Parity (`MEDIUM`, Priority `291051/312245`)
- [ ] Verify bit-identical stdout and 100% test pass across all 3 isolated Python modes (-I -B, -I -O -B, -I -B -W error) with PYC=0.
- [ ] Wire new verifiers/tests into CI workflows without breaking existing jobs and avoid shell error-swallowing patterns (|| true, unguarded if grep).
- [ ] Run audit-check --strict-ancestors --safety-scan --strict-unseeded cleanly before handoff.

### SOP-GAP-07 — Mutation Testing, AST BoolOp Survivors & External-Runner Attribution (`HIGH`, Priority `500703/624490`)
- [ ] Run external mutation testing (--max-mutants 0 --timeout 25 --workers 4, default and --guards require_ok) and whole-file AST BoolOp conjunct deletion to 100.0% kill rate.
- [ ] Distinguish in-repo stdlib test suites from external mutation/audit-check runs explicitly in README and PR descriptions.
- [ ] Avoid redundant adjacent guards or equivalent early-exit branches that produce unkillable mutants.

### SOP-GAP-05 — Lean 4.36 Lexer Desyncs, Metaprogramming & Axiom / Prose-vs-Kernel Gaps (`CRITICAL`, Priority `223211/312245`)
- [ ] Compile all Lean 4.36 modules cold in a clean ephemeral directory, verify #print axioms subset of {propext, Quot.sound}, and run leanchecker --fresh (EC=0).
- [ ] Ban bv_decide, native_decide, Classical.choice, sorryAx, custom syntax/infix/#eval in lakefile/proofs, and unconstrained-struct constant stubs.
- [ ] Use char-literal-safe and 3-char doc-comment-safe lexing when statically auditing Lean sources.

### SOP-GAP-03 — Unbound External Digests, Self-Referential Receipts & Stale Manifests (`CRITICAL`, Priority `208932/312245`)
- [ ] Hash every bound file directly on disk (zero format-only 64-hex placeholders or constant fallback SHAs).
- [ ] Validate receipts against live pure-Q recomputation rather than checking only self-signed hash consistency.
- [ ] Recompute exact file SHA-256s and counts programmatically after the final edit.

### SOP-GAP-10 — Public PR Hygiene, Host-Path Leaks, Handle Scrubbing & Merge-Tree (`HIGH`, Priority `80577/124898`)
- [ ] Verify isPrivate == false, DCO Signed-off-by commit, zero host-home or tilde paths, zero collaborator handles, zero internal codenames or external model/CLI tags, and strict license isolation.
- [ ] Run live git merge-tree --write-tree against origin/main AND every open PR branch (100% RC=0).
- [ ] Stage locally with 0 pushes until external verification clears PASS.

### SOP-GAP-06 — Path Traversal, Symlink / TOCTOU, System-Path & Zone-B I/O Safety (`HIGH`, Priority `370061/624490`)
- [ ] Route ALL file reads and writes through _check_safe_path rejecting NUL bytes, '..' parts, root '/', system prefixes (/etc../var), symlink targets, and symlink parents.
- [ ] Open files with os.O_NOFOLLOW and verify stat.S_ISREG(os.fstat(fd).st_mode) before reading or writing.
- [ ] Use flock-guarded atomic temp-file writes (O_EXCL | O_NOFOLLOW + fsync + os.replace) for persistent artifacts.

### SOP-GAP-01 — Pure-Q / Zero-Float AST Escapes & Bare Assert Leaks (`CRITICAL`, Priority `177277/312245`)
- [ ] Enforce AST guard banning ast.Assert, float/complex constants, ast.Div, ast.Pow/pow(), getattr/eval/exec/builtins, __truediv__, sys.modules, relative imports, and 1-arg/str Fraction.
- [ ] Include >= 12 negative AST bypass fixtures covering every banned node and attribute in the R5 test suite.
- [ ] Verify zero float literals and zero bare asserts across all verifier and oracle scripts.

### SOP-GAP-08 — Preregistration vs. Realized Mixing, Scope Overclaim & Control Leakage (`HIGH`, Priority `319929/624490`)
- [ ] Keep pre-registered hypothesis/threshold files strictly immutable and separate from realized experimental outcomes.
- [ ] State exact mathematical scope boundaries (e.g., exact congruence vs. block elimination, standalone replay vs. live recount, honest PARTIAL/FALSIFIED verdicts).
- [ ] Verify matched compute/eval budgets and zero train-test leakage across all comparative baselines.

### SOP-GAP-04 — Uncontrolled Telemetry Scope & Normalization Bypass Edge Cases (`HIGH`, Priority `217953/624490`)
- [ ] Normalize policy-scanned text via NFKC -> NFKD -> strip Cf/Mn -> reject non-ASCII homoglyph letters before regex matching.
- [ ] Maintain full in-repo adversarial + benign control corpora covering key variants, bare units, forward/inverse token ratios, and hardware counter names.
- [ ] Confirm zero uncontrolled mobile hardware energy or wattage claims in docs, JSON receipts, and PR bodies.

### SOP-GAP-09 — Bare-Metal Kernel Atomic Overflow/Wrap, Spills & NaN-Blind Reductions (`HIGH`, Priority `33461/124898`)
- [ ] Use saturating CAS/separate words rather than raw packed u32 atomic adds so multi-CTA/warp storms cannot carry or wrap bits.
- [ ] Compile CUDA/C++ benchmarks with strict warning flags (nvcc --Werror all-warnings), guard reductions with std::isfinite, and eliminate union aliasing.
- [ ] Bind ptxas zero-spill receipts directly to committed .cu source SHA-256 digests.

### SOP-GAP-11 — Type/Domain Validators, Bool-as-Int Leaks, Ragged Rows & Depth Caps (`MEDIUM`, Priority `62957/312245`)
- [ ] Enforce exact type checks (type(x) is int to reject bool), bounded integer/container sizes, ragged-matrix rejection, and iterative depth caps.
- [ ] Guard dict/set lookups against unhashable inputs so malformed payloads raise typed domain errors rather than raw TypeError/KeyError.
- [ ] Catch typed verifier errors at CLI main() and exit cleanly with code 2 and zero raw tracebacks.

---

## 3. Candidate Reusable Skill Specifications

### `aletheia-strict-json-receipt` (Source: `SOP-GAP-02`, Priority `295787/312245`)
- **Trigger:** Whenever designing or auditing JSON certificate/receipt loaders and verifiers.
- **Mandatory Gate:** Load JSON receipts from raw bytes (.read_bytes()), failing closed on CRLF (b'\r'), UTF-8 BOM, NaN/Infinity, floats, and duplicate keys via object_pairs_hook.
- **Mandatory Gate:** Enforce closed key allowlists on root and every nested dictionary plus iterative depth cap.
- **Mandatory Gate:** Verify exact raw-byte canonicality and raw-byte SHA-256 via hmac.compare_digest.

### `aletheia-3mode-ci-harness` (Source: `SOP-GAP-12`, Priority `291051/312245`)
- **Trigger:** When adding CI checks, shell scripts, or finalizing verification bundles.
- **Mandatory Gate:** Verify bit-identical stdout and 100% test pass across all 3 isolated Python modes (-I -B, -I -O -B, -I -B -W error) with PYC=0.
- **Mandatory Gate:** Wire new verifiers/tests into CI workflows without breaking existing jobs and avoid shell error-swallowing patterns (|| true, unguarded if grep).
- **Mandatory Gate:** Run audit-check --strict-ancestors --safety-scan --strict-unseeded cleanly before handoff.

### `aletheia-r5-mutation-hardener` (Source: `SOP-GAP-07`, Priority `500703/624490`)
- **Trigger:** Before declaring any verifier or tool R5-complete.
- **Mandatory Gate:** Run external mutation testing (--max-mutants 0 --timeout 25 --workers 4, default and --guards require_ok) and whole-file AST BoolOp conjunct deletion to 100.0% kill rate.
- **Mandatory Gate:** Distinguish in-repo stdlib test suites from external mutation/audit-check runs explicitly in README and PR descriptions.
- **Mandatory Gate:** Avoid redundant adjacent guards or equivalent early-exit branches that produce unkillable mutants.

### `aletheia-lean4-pure-init-guard` (Source: `SOP-GAP-05`, Priority `223211/312245`)
- **Trigger:** Whenever authoring, auditing, or packaging Lean 4.36 formal proof suites.
- **Mandatory Gate:** Compile all Lean 4.36 modules cold in a clean ephemeral directory, verify #print axioms subset of {propext, Quot.sound}, and run leanchecker --fresh (EC=0).
- **Mandatory Gate:** Ban bv_decide, native_decide, Classical.choice, sorryAx, custom syntax/infix/#eval in lakefile/proofs, and unconstrained-struct constant stubs.
- **Mandatory Gate:** Use char-literal-safe and 3-char doc-comment-safe lexing when statically auditing Lean sources.

### `aletheia-on-disk-manifest-binder` (Source: `SOP-GAP-03`, Priority `208932/312245`)
- **Trigger:** Before committing or opening any PR containing JSON certificates or SHA-256 manifests.
- **Mandatory Gate:** Hash every bound file directly on disk (zero format-only 64-hex placeholders or constant fallback SHAs).
- **Mandatory Gate:** Validate receipts against live pure-Q recomputation rather than checking only self-signed hash consistency.
- **Mandatory Gate:** Recompute exact file SHA-256s and counts programmatically after the final edit.

### `aletheia-public-pr-airlock` (Source: `SOP-GAP-10`, Priority `80577/124898`)
- **Trigger:** Before committing, auditing, or opening any public GitHub PR.
- **Mandatory Gate:** Verify isPrivate == false, DCO Signed-off-by commit, zero host-home or tilde paths, zero collaborator handles, zero internal codenames or external model/CLI tags, and strict license isolation.
- **Mandatory Gate:** Run live git merge-tree --write-tree against origin/main AND every open PR branch (100% RC=0).
- **Mandatory Gate:** Stage locally with 0 pushes until external verification clears PASS.

### `aletheia-zone-b-safe-io` (Source: `SOP-GAP-06`, Priority `370061/624490`)
- **Trigger:** When writing CLI file loaders, state writers, or OS/shell scripts.
- **Mandatory Gate:** Route ALL file reads and writes through _check_safe_path rejecting NUL bytes, '..' parts, root '/', system prefixes (/etc../var), symlink targets, and symlink parents.
- **Mandatory Gate:** Open files with os.O_NOFOLLOW and verify stat.S_ISREG(os.fstat(fd).st_mode) before reading or writing.
- **Mandatory Gate:** Use flock-guarded atomic temp-file writes (O_EXCL | O_NOFOLLOW + fsync + os.replace) for persistent artifacts.

### `aletheia-pure-q-ast-gate` (Source: `SOP-GAP-01`, Priority `177277/312245`)
- **Trigger:** Before finalizing any pure-Z/Q verifier, oracle, or mathematical certificate script.
- **Mandatory Gate:** Enforce AST guard banning ast.Assert, float/complex constants, ast.Div, ast.Pow/pow(), getattr/eval/exec/builtins, __truediv__, sys.modules, relative imports, and 1-arg/str Fraction.
- **Mandatory Gate:** Include >= 12 negative AST bypass fixtures covering every banned node and attribute in the R5 test suite.
- **Mandatory Gate:** Verify zero float literals and zero bare asserts across all verifier and oracle scripts.

### `aletheia-prereg-law4-auditor` (Source: `SOP-GAP-08`, Priority `319929/624490`)
- **Trigger:** When locking experiment preregistrations, writing study reports, or framing novelty claims.
- **Mandatory Gate:** Keep pre-registered hypothesis/threshold files strictly immutable and separate from realized experimental outcomes.
- **Mandatory Gate:** State exact mathematical scope boundaries (e.g., exact congruence vs. block elimination, standalone replay vs. live recount, honest PARTIAL/FALSIFIED verdicts).
- **Mandatory Gate:** Verify matched compute/eval budgets and zero train-test leakage across all comparative baselines.

### `aletheia-telemetry-scope-firewall` (Source: `SOP-GAP-04`, Priority `217953/624490`)
- **Trigger:** When implementing hardware telemetry validators, HUDs, or benchmark receipt checkers.
- **Mandatory Gate:** Normalize policy-scanned text via NFKC -> NFKD -> strip Cf/Mn -> reject non-ASCII homoglyph letters before regex matching.
- **Mandatory Gate:** Maintain full in-repo adversarial + benign control corpora covering key variants, bare units, forward/inverse token ratios, and hardware counter names.
- **Mandatory Gate:** Confirm zero uncontrolled mobile hardware energy or wattage claims in docs, JSON receipts, and PR bodies.

### `aletheia-sm86-kernel-auditor` (Source: `SOP-GAP-09`, Priority `33461/124898`)
- **Trigger:** When writing or auditing CUDA/PTX/Triton/C++ kernels and hardware benchmarks.
- **Mandatory Gate:** Use saturating CAS/separate words rather than raw packed u32 atomic adds so multi-CTA/warp storms cannot carry or wrap bits.
- **Mandatory Gate:** Compile CUDA/C++ benchmarks with strict warning flags (nvcc --Werror all-warnings), guard reductions with std::isfinite, and eliminate union aliasing.
- **Mandatory Gate:** Bind ptxas zero-spill receipts directly to committed .cu source SHA-256 digests.

### `aletheia-fail-closed-validators` (Source: `SOP-GAP-11`, Priority `62957/312245`)
- **Trigger:** When implementing input parsers, matrix/graph validators, or CLI entrypoints.
- **Mandatory Gate:** Enforce exact type checks (type(x) is int to reject bool), bounded integer/container sizes, ragged-matrix rejection, and iterative depth caps.
- **Mandatory Gate:** Guard dict/set lookups against unhashable inputs so malformed payloads raise typed domain errors rather than raw TypeError/KeyError.
- **Mandatory Gate:** Catch typed verifier errors at CLI main() and exit cleanly with code 2 and zero raw tracebacks.

