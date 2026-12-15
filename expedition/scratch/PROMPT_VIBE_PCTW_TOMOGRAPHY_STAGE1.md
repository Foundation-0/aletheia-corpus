Build a clean, self-contained, 100% deterministic pure-Python stdlib **Claim-to-Witness Tomography (`P_CTW`) Engine & Mutant-Kill Verification Suite** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/` (target integration repo: `Foundation-0/aletheia`).

### Strict Requirements
1. Pure Python stdlib ONLY (`ast`, `re`, `json`, `hashlib`, `fractions.Fraction`, `pathlib`, `tempfile`, `shutil`). ZERO third-party imports, ZERO floating-point arithmetic, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
2. Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/PCTW_TOMOGRAPHY_CERT.json` (sorted keys, exact integers/strings, zero timestamps).
3. ZERO AI/vendor/CLI mentions, ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `P6*`, `Track S*`), ZERO `/home/<user>` paths inside generated code or JSON!

### Design & 4 Verification Pillars

#### Pillar 1 — Deterministic Claim-to-Witness (`pctw_engine.py`) Static & Artifact Tomography
Implement a reusable, clean module `pctw_engine.py` providing `audit_claim_bundle(bundle_dir: Path, manifest: dict) -> dict` that takes a structured claim manifest (mapping claimed facts to exact witnesses on disk) and deterministically verifies ALL 6 exact binding invariants without executing untrusted code:
1. **File & SHA-256 Witness Binding**: Every witness file referenced by a claim exists inside `bundle_dir` (no path traversal) and matches its exact declared SHA-256 digest (and `SHA256SUMS` if present).
2. **Exact JSON Value & Rational Equality Binding**: Every quantitative claim (`claim_type="json_exact"` or `"json_fraction"`) resolves a JSON path (`a.b[0].c`) in the witness JSON and verifies exact equality (using exact `int`/`str` or `fractions.Fraction` reduced-ratio comparison, catching `1/3 != 0.3333` or numerator/denominator swaps!).
3. **Lean Source Integrity & Theorem-Count Binding (`lean_witness`)**: Parses `.lean` files deterministically (stripping `--` line comments and nested `/- ... -/` block comments properly!) to verify:
   - Exact count of declared `theorem` / `lemma` declarations matches claimed `theorem_count` (catches both inflation and hidden omits!),
   - Zero `sorry`, `admit`, `axiom `, `opaque `, `unsafe `, `implemented_by`, or `extern` tokens outside comments/strings,
   - Zero `import Mathlib` when `pure_init: true` is declared,
   - Every claimed theorem name is actually present in the stripped AST/token stream.
4. **Python Verifier Hygiene & Determinism Binding (`python_witness`)**: Uses Python's stdlib `ast` module to verify:
   - Valid syntax, zero bare `ast.Assert` nodes (R4 `-O` parity!),
   - Zero non-deterministic calls (`time.time`, `datetime.now`, `uuid.uuid4`, unseeded `random.*`) written into certificate JSON when `deterministic: true`,
   - Zero forbidden third-party imports when `stdlib_only: true` is declared.
5. **Prose-to-Witness Number & Ratio Consistency (`prose_binding`)**: Parses claimed numeric/rational invariants in `README.md` (via explicit backticked witness tags or declared regex/exact substrings) and confirms every declared headline claim matches the corresponding witness JSON field and Lean theorem count (catching stale prose after edits!).
6. **Cleared-Denominator Polynomial/Identity Witness Cross-Check (`rational_identity`)**: Evaluates declared exact `Fraction` linear/bilinear identities over witness JSON entries (e.g., `lhs == rhs` for exact sum rules or determinant bounds) with zero float rounding.

Return a structured deterministic report `{passed: bool, checks_total: int, checks_failed: int, findings: [{code, severity, claim_id, detail}]}` with sorted keys and stable finding codes (`SHA_MISMATCH`, `MISSING_WITNESS`, `PATH_TRAVERSAL`, `JSON_VALUE_MISMATCH`, `THEOREM_COUNT_MISMATCH`, `LEAN_FORBIDDEN_TOKEN`, `LEAN_IMPORT_VIOLATION`, `PY_BARE_ASSERT`, `PY_STDLIB_VIOLATION`, `PY_NONDETERMINISM`, `PROSE_DRIFT`, `RATIONAL_IDENTITY_FAIL`).

#### Pillar 2 — Clean Positive Control Bundles (Exact Pass on Synthetic + Real-Shape Multi-Artifact Bundles)
Construct at least **3 realistic self-contained positive test bundles** inside temporary directories (`tempfile.TemporaryDirectory`) covering:
1. Full Pure-Init Lean + Python + JSON + README + `SHA256SUMS` mathematical proof bundle (with nested `/- sorry -/` comment traps that MUST NOT trigger false positives!),
2. Exact-`Fraction` numerical certification bundle (JSON rational identities + stdlib-only Python + prose consistency),
3. Multi-module Lean bundle verifying cross-file theorem count sum and exact cleared-denominator rational bounds.
Verify `audit_claim_bundle` returns `passed=True, checks_failed=0, findings=[]` on ALL 3 positive controls!

#### Pillar 3 — Adversarial 12-Class Mutant-Kill Benchmark (100% Kill Rate, 0 False Negatives!)
Inject **12 distinct single-fault adversarial mutants** into copies of the clean positive bundle (one fault per isolated temp directory) and confirm `audit_claim_bundle` KILLS **12/12 (`100%`)** with the EXACT expected finding code:
1. `M01`: Stale SHA-256 digest in manifest (`SHA_MISMATCH`),
2. `M02`: Missing witness file (`MISSING_WITNESS`),
3. `M03`: Path-traversal witness `../outside.txt` (`PATH_TRAVERSAL`),
4. `M04`: JSON exact integer/rational mismatch (`JSON_VALUE_MISMATCH`),
5. `M05`: Theorem count inflation (manifest claims `theorem_count + 1`, `THEOREM_COUNT_MISMATCH`),
6. `M06`: Hidden `sorry` injected into Lean proof body (`LEAN_FORBIDDEN_TOKEN`),
7. `M07`: Hidden `axiom cheat : False` injected into Lean file (`LEAN_FORBIDDEN_TOKEN`),
8. `M08`: `import Mathlib` added to a `pure_init: true` Lean module (`LEAN_IMPORT_VIOLATION`),
9. `M09`: Bare `assert x == y` injected into Python verifier (`PY_BARE_ASSERT`),
10. `M10`: `import numpy` injected into `stdlib_only: true` Python verifier (`PY_STDLIB_VIOLATION`),
11. `M11`: `datetime.now()` injected into `deterministic: true` Python cert writer (`PY_NONDETERMINISM`),
12. `M12`: Prose drift in `README.md` (wrong headline ratio/count) AND broken rational identity check (`PROSE_DRIFT` + `RATIONAL_IDENTITY_FAIL`).

#### Pillar 4 — Comment/String Lexer Hardening (Zero False Positives on Tricky Syntax!)
Verify explicitly that the Lean comment/string stripper handles:
- Nested block comments `/- outer /- sorry -/ still comment -/`,
- Line comments `-- axiom foo : False`,
- String literals containing `"sorry"` or `"axiom"`,
- Does NOT confuse identifier substrings like `theorem_helper` or `sorry_count` with actual `theorem` or `sorry` keywords!

### Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/pctw_engine.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/verify_pctw_tomography.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/PCTW_TOMOGRAPHY_CERT.json`
4. Run 3x parity check: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and bit-identical SHA-256 of `PCTW_TOMOGRAPHY_CERT.json` across all 3 runs!
5. Write a concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography_receipt.txt` with `CHECKS_3X`, `CERT_SHA256`, `POSITIVE_BUNDLES_PASS`, `MUTANT_KILL_RATE`, `LEXER_HARDENING_PASS`, and `FINDING_CODES_VERIFIED`.
