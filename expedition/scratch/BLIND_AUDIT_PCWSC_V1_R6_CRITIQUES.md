# Blinded 2-Arch H4 R6 Sign-Off Audit Critiques — `EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`)

- **Audit ID:** `AUDIT-PCWSC-V1-R6-DEC06`
- **Date (UTC):** `2026-12-06T11:12Z`
- **Target:** `$HOME/Projects/expedition/studies/pc-wsc-v1/` (`27` files, `26/26` `SHA256SUMS` `OK` `sha256:f647799d4e5e6e9b9a535b04669a50e04bb092a839b01185dd90e4765fb9090f`, `diff -rq` = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v1_r6_audit/snap/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`prompt.txt`: `6785 B`, `48` lines, `sha256:622d2d4427372fbe96521819c73c4375040f5bec4eaddc4d7cc91dc9240052ca`, `BANNED_HITS: []`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `71.6s`, `6` assistant turns, `31` `file_system.read_file` calls (`0` `file_system.bash`, `0` write calls), raw log `307,834 B` (`sha256:fba9e9e84dc29586612bfb37f1fc91d04ffadf6bec13527648e36d8c3c51f458`), extracted markdown `2,645 B` (`19` lines, `sha256:65fce639c52e2aedc50c9b67521ef0ac32e67b9d5be313c6a25c214237c7522e`), `homing=CONVERGING p_fail=0.13 score=+0.75 (0.6ms)`
- **Raw Verdict:** **`BLINDED_PASS`** (`P0: 0 | P1: 0 | P2: 2`)

````markdown
Audit complete. All evidence gathered read-only from the snapshot.

## Findings

**P0 (Critical / Scientific / Gate Invalidation):** None found.

**P1 (Blocking Defect):** None found. The previously-identified fail-open is verifiably closed:
- `pcwsc_verify.py:1133-1242` — `audit_python_hygiene_and_oracle_ast` now sets `oracle_zero_floats_ast_ok = bool(oracle_audited)` and hard-fails with `ORACLE_MISSING` unless a top-level regular non-symlink `pcwsc_oracle.py` was AST-audited; the walk `lstat`s every entry and rejects symlinks (`HYGIENE_SYMLINK`) and non-regular files (`HYGIENE_NON_REGULAR`), including dangling links and symlinked study roots.
- `pcwsc_verify.py:176-382` — `_open_dir_nofollow` opens segment-by-segment with `O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` and rejects `..`; `_read_regular_file_nofollow` adds `O_NOFOLLOW|O_NONBLOCK` plus pre/post `fstat S_ISREG` with `(dev,ino)` identity check (TOCTOU-hardened); `strict_load_json_file` and the Lean loaders route through it.
- `pcwsc_verify.py:2330-2345` — `build_or_check` additionally compares the *imported* `pcwsc_oracle` module's `(dev,ino)` against the on-disk audited file, closing PYTHONPATH/sys.path shadowing.
- `test_pcwsc.py:919-1030` + `1285-1389` — R5-M29 exercises missing/decoy/dir-oracle/symlinked/FIFO/stray/dangling/symlinked-study-dir cases plus subprocess `--check` runs under `-I -B` and PYTHONPATH shadowing; `EXPECTED_R5_MUTANTS == 29` enforced. No vacuous triggers observed.

**P2 (Non-Blocking Nits):**
- `pcwsc_cert_emitter.py:434` `verify_standalone_lean_cert` uses plain `read_text` on the cert path — mitigated because the verifier pre-reads via `_read_regular_file_nofollow` and enforces re-emission byte parity (`pcwsc_verify.py:2270-2285`); residual TOCTOU window is theoretical only.
- `lean/VerifyAxioms.lean` relies on the live `lake env lean` run to resolve `PCWSCCompositionCert` references; static audit explicitly allowlists that import — consistent, no gap.

**Verified facts:** Oracle AST gate bans floats/`ast.Div`/dunders/hook-shadowing/unpacking (`pcwsc_verify.py:615-1132`); Lean static token bans + live `leanchecker --fresh` with exact theorem-set match; KG-1 re-derived from raw bit fields; rho* diagnostic-vs-executed consistency enforced (`pcwsc_verify.py:1340-1595`); `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (26 files) are mutually consistent, with honest `KG-4=False` / H1-falsified reporting; a-priori certs built strictly from cal-fit/cal-val (`pcwsc_real_model.py:526-626`), with `eval_peeking=False` enforced at `pcwsc_verify.py:1668-1671`.

**Final verdict: BLINDED_PASS** (P0 = 0, P1 = 0).
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `193.4s`, raw log `16,906 B` (`281` lines, `sha256:81d0b3c00eb121f160ad238c13919b93a964ed7b079f7ef9045e3fc1fef2f00c`), `homing=ORBITING p_fail=0.18 score=+0.65 (0.6ms)`
- **Raw Verdict:** **`FIX_REQUIRED`** (`P0: 0 | P1: 1 | P2: 8`)

````text
I have read the full verifier (all 2,451 lines across slices), the test harness (helpers, M01–M29, both e2e tests), the oracle, the emitter, the compiler's a-priori certificate path, the Lean library/VerifyAxioms/emitted cert samples, the C11 kernel, the prereg + amendment, and the emitted report/verdict/hash manifest.

```
FINAL SIGN-OFF AUDIT — EXP-PC-WSC-V1 (V1.1), snapshot "."
Mode: single reviewer, read-only. No execution performed (no shell, no writes),
so every hash/compile/RSS claim below is checked structurally, not re-run.
```

P0 — CRITICAL (scientific or gate invalidation)
```
None found.

Evidence that the scientific reporting is honest, not gamed:
- Overall verdict is PARTIAL_FRAGILE, not VERIFIED, and the losing gates are
  reported as failures: KG-4 False (STAGE1_VERDICT.json / STAGE1_REPORT.md:28),
  H1 = H1_V1_FALSIFIED_ON_TARGET_GAIN (:16), H1_V1_1 = PARTIAL_FRAGILE (:17).
- Verifier re-derives these from raw p-values/thresholds rather than trusting
  artifact booleans: pcwsc_verify.py:1741-1743 (KG-4 from p_one_sided),
  1704-1713 (KG-2), 1719-1731 (KG-3), 1782-1806 (H1 three-axis).
- Arithmetic in the report is internally consistent with the artifact values it
  cites: 179.754->78.437 = 56.36%; 96.976->78.437 = 19.12%; 92.978->77.003 =
  17.18%; 0.5928/0.6327 = 93.69% ("93.7%"). A hand-edited report would not
  reproduce these to the digit.
- A-priori claim is structurally enforced, not flagged: build_apriori_cal_cert
  (pcwsc_compiler.py:893-907) does not accept X_eval at all; the bound is frozen
  from X_cal_fit + X_cal_val only (:932-969); evaluate_cert_against_eval
  (:1049-1078) only reads the frozen bound. Emp numerator rounds UP
  (max(1, ceil(...)), :1060) i.e. conservative for both bound and slack.
```

P1 — BLOCKING

```
P1-1  Trusted-module provenance is enforced for pcwsc_oracle ONLY. The same
      fail-open class that was just closed for the oracle remains open for the
      two other modules whose return values decide the gates.

      (a) stdlib shadow — mode-independent, defeats every SHA-256 binding.
          pcwsc_verify.py:40-41 unconditionally does sys.path.insert(0, _HERE)
          (the study dir) BEFORE any project import. pcwsc_verify.py itself
          never imports hashlib (imports at :22-37), and pcwsc_oracle.py:21
          imports hashlib only afterwards. Therefore an untracked regular file
          study/hashlib.py is imported as "hashlib", and sha256_hex
          (pcwsc_oracle.py:134-135) returns attacker-controlled strings.
          The hygiene walk accepts it: pcwsc_verify.py:1175-1216 checks ELF
          magic, CR bytes, home-path leaks, ast.parse and bare asserts for every
          .py, but applies the pure-Q AST audit only to files named
          pcwsc_oracle.py (:1212-1216). No filename allowlist exists.
          Consequences (all reachable while all 26 SHA256SUMS-listed files stay
          byte-identical):
            - prereg lock bypass: :2324-2328 compares prereg_sha to a constant
              that the fake hashlib can reproduce -> kill-gate thresholds in
              prereg_pcwsc_v1.json could be edited and still "lock".
            - payload binding bypass: :1616-1627 (tier1/tier2a/manifest).
            - verdict byte parity bypass: :2410-2413.
          "-I" does NOT mitigate: the poisoned entry is added inside the script,
          not inherited from the interpreter (this is why the oracle's inode
          check at :2343-2352 was the right shape of fix, but was applied only
          to one module).

      (b) absent-module fallback to PYTHONPATH for the cert emitter.
          pcwsc_verify.py:43 imports emit_lean_cert_from_manifest and
          verify_standalone_lean_cert from pcwsc_cert_emitter, but there is no
          existence test and no __file__/inode check (contrast :2336-2352 for
          the oracle). In the non-isolated invocation that the suite itself
          treats as in-scope (test_pcwsc.py:1317-1325 runs without -I), deleting
          study/pcwsc_cert_emitter.py lets PYTHONPATH supply a stub that
          (i) returns {"all_literal_empty_axioms": True, "leanchecker_*_rc": 0}
          from verify_standalone_lean_cert and (ii) copies the on-disk cert
          bytes from emit_lean_cert_from_manifest, so byte parity passes.
          KG-5/H4 then pass with zero Lean compilation
          (evaluated at pcwsc_verify.py:1754-1765 from those forged fields).
          Mechanism: the gate's trust root is a module whose provenance is never
          verified — exactly the defect class this patch was meant to close.

      (c) Same for the mutant suite: pcwsc_verify.py:2299-2302 imports
          test_pcwsc and trusts its returned r5_mutants_killed. An absent local
          test_pcwsc.py resolves from PYTHONPATH and can return 29/29
          (consumed at :1770-1779), so KG-6 is forgeable the same way.

      Concrete fix: allowlist the exact top-level .py filename set; generalize
      the :2343-2352 (dev,ino)+S_ISREG+not-S_ISLNK identity check to every
      imported project module; and have the verifier read and verify SHA256SUMS
      (no code path in pcwsc_verify.py reads it today — all 2,451 lines read).
      Not present in this snapshot (the 8 expected .py files are all listed in
      SHA256SUMS), so this is unmitigated attack surface, not an observed
      compromise.
```

P2 — NON-BLOCKING / POLISH

```
P2-1  Symlink-following reads in the emitter, after the guarded read.
      pcwsc_cert_emitter.py:327 manifest_path.read_bytes() and :433
      lean_path.read_text() follow symlinks. Both are preceded by a nofollow
      read (pcwsc_verify.py:2307, 2360), leaving a TOCTOU window. Impact is low
      because the swapped content must still byte-match the nofollow-read cert
      (:2314-2318) or reproduce the exact theorem-name set with [] axioms
      (:436-438, :481-482), but the I/O is not the same hardened path as :172-316.

P2-2  Symlink-following write in the emitter.
      pcwsc_cert_emitter.py:405-406 mkdir(parents=True)+write_bytes on the
      output path. The verifier only ever passes a tempdir path (:2311-2312),
      so this is a CLI-only hazard (pcwsc_cert_emitter --out can clobber a
      symlink target). _write_regular_file_atomic (:319-361) is the hardened
      pattern and is correctly used for the verdict/report (:2424-2425).

P2-3  Constant-True fields adjacent to real checks.
      pcwsc_verify.py:1586 "tier1_actuated_all_beat_rejected_on_test": True and
      :1592 "mode_consistency_verified": True; :2020, :2025, :2101, :2106
      cert_*_all_hold: True. Each is *entailed* by the require_ok calls
      immediately above (1446-1455, 1482-1496, 1248-1249), so the values are not
      lies — but they are the same "hardcode a True next to a gate" pattern that
      produced the original defect and will silently desync if the requires are
      ever weakened.

P2-4  "Symlinked study_dir" is tested only via a direct function call.
      test_pcwsc.py:996 passes an unresolved symlink path to
      audit_python_hygiene_and_oracle_ast, which does fail closed
      (HYGIENE_SYMLINK via the ENOTDIR+lstat fallback at :202-207). But
      production resolves first (pcwsc_verify.py:55
      pathlib.Path(__file__).resolve().parent), so a study root reached through
      a symlink is silently canonicalised and that sub-case is never exercised
      through build_or_check. No exploit (the resolved tree is the audited tree),
      but the test overstates end-to-end coverage of the claim.

P2-5  Lean Prop is slightly weaker than the oracle predicate.
      pcwsc_cert_emitter.py:166-167 bitBudgetValid encodes extraBits=0 and
      k*b+scale <= nominal but omits the oracle's positivity/shape premises
      (m_rows>0, k_cols>0, b_bits>0; pcwsc_oracle.py:308-316). The
      effective_bpw<=nominal check is implied. No unsoundness for the 32 emitted
      certs (all literals are 320/960 and 2|3, and rfl proves the concrete
      instance), but the "proposition matches oracle" claim is a near-bijection,
      not a bijection.

P2-6  lakefile.toml is copied but not content-audited.
      pcwsc_verify.py:552-571 copies 5 files into the build tempdir and checks
      only CR and home-path leaks on all but the .lean files. The "0 packages /
      Pure-Init" property rests on lake-manifest.json packages == [] (:544-546)
      rather than on the build file. A malicious [[require]] would fail the
      build (closed), and any smuggled axiom still surfaces in #print axioms.

P2-7  Hygiene reads each .py fully with no size cap (pcwsc_verify.py:1196,
      max_bytes only used for the 4-byte ELF sniff at :1218). Memory DoS only.

P2-8  run_tier0_exact_oracle() executes before the hygiene/oracle identity
      checks (:2334-2335 vs :2335-2352), so a hostile oracle is imported and run
      before being rejected. The verdict still fails closed; this is
      code-execution ordering, not verdict soundness.
```

VERIFIED FACTS (the items the mission asked me to confirm)

```
Oracle fail-open closure — CLOSED for pcwsc_oracle itself:
  - No hardcode remains: oracle_zero_floats_ast_ok = bool(oracle_audited)
    (:1223) with a hard require (:1224-1228); KG-6 consumes it with `is True`
    (:1770-1779). Missing/absent oracle raises ORACLE_MISSING.
  - Top-level only: rel_f == Path("pcwsc_oracle.py") sets the flag (:1212-1214);
    a nested sub/pcwsc_oracle.py is audited but does not satisfy the requirement
    (:1215-1216) — so a decoy cannot stand in.
  - Directory named pcwsc_oracle.py: passes the dir checks (S_ISDIR, not a
    link) then fails as ORACLE_MISSING (test_pcwsc.py:947-949).
  - Symlink/non-regular rejection covers files and directories at every depth
    (:1153-1191), including dangling links and FIFOs (FIFO opens O_NONBLOCK then
    fstat S_ISREG rejects, :276-291).
  - Read path is genuinely hardened: O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC per
    segment (:172-218), O_RDONLY|O_NOFOLLOW|O_NONBLOCK leaf plus pre/post fstat
    identity (:285-313). Write path is O_EXCL|O_NOFOLLOW temp + os.replace
    (:336-353), top-level-only (:325).
  - Import/audit identity is bound: sys.modules["pcwsc_oracle"].__file__ lstat
    (dev,ino) must equal STUDY_DIR/pcwsc_oracle.py, both non-symlink
    (:2336-2352). This closes the PYTHONPATH-shadow escape for the oracle.

R5-M29 is genuine, not a self-throw or vacuous trigger:
  - 9 independent sub-cases (:932-1014): empty dir, helper-only dir, nested
    decoy, dir-named-oracle, symlink->clean oracle, symlink->float-bearing
    oracle, stray file link, dangling link, stray dir link, symlinked study
    root, FIFO, plus symlinked JSON leaf/parent and symlinked Lean
    (:1003-1014). Each asserts a *specific* error code via _expect_oracle_error
    (:121-131), which fails if the mutant survives or the code differs.
  - The e2e test (:1285-1389) runs the real CLI in a subprocess three times with
    a copied tree and asserts RC != 0 *and* the literal code on stderr, e.g.
    "ORACLE_MISSING" under PYTHONPATH shadow (:1315-1325). Not circular.
  - EXPECTED_R5_MUTANTS = 29 (test_pcwsc.py:80); the suite appends exactly
    M01..M29 once each and enforces count and uniqueness (:1018-1023).

Exact-Q oracle:
  - Decimals parse to Fraction with no float anywhere (pcwsc_oracle.py:79-98);
    1e999/1e-999/-0.0 rejected; duplicate keys and NaN/Infinity rejected
    (:70-120, :109-116). canonical_json_bytes uses allow_nan=False (:123-131).
  - AST audit: float and complex literals rejected (:899-903); ast.Div rejected
    (:980-981); AugAssign /= and **= rejected (:982-985); ** only non-negative
    int literal exponents on non-Fraction bases (:986-998); % formatting and
    dynamic f-string float formats rejected (:999-1017); dunder/attr chain bans
    (:1018-1033); json.loads must pass the exact parse_float and a rejecting
    parse_constant with no *args/**kwargs (:787-819, :1107-1112); json.dumps
    must pass allow_nan=False (:822-835); hook shadowing banned for defs, args,
    ExceptHandler, MatchAs/Star/Mapping, TypeAlias and Store-context names
    (which also covers walrus) (:904-963). I found no residual escape in the
    sampled corpus.

Pure-Init Lean:
  - lean/VerifyAxioms.lean: 1 import + exactly 233 #print axioms lines; the set
    includes target_cannibalization_*, dual_gram_*, rho_star_*, pcwsc_layer_cert
    _implies_*, r5_fault_*_rejected. Matches the report's 233/233.
  - Library header imports nothing (Pure-Init, comment-only preamble) and the
    sampled proofs (:1280-1460, :1980-2149) are real term/tactic proofs over
    Nat/Int with no sorry/admit/axiom; the dual-gram and cannibalization
    theorems are substantive (hypotheses hnull/hP/htgt are actually used), not
    vacuous restatements.
  - Emitted cert preamble is byte-identical to _LEAN_PREAMBLE
    (pcwsc_cert_emitter.py:78-289 vs artifacts/smollm2_360m_cert.lean:1-149),
    proving via `layerCertCheck_sound rfl` (kernel reduction). Theorems = 9
    preamble + 32 per-cert + 1 aggregate = 42, matching the report.
  - Lean <=> oracle mapping checked field by field (driftCertified,
    slackNonVacuous, bitBudgetValid, bf16HeadroomValid, bandsAggregateValid,
    bandBoundValid) — algebraically equivalent (only P2-5 noted).
  - Band arithmetic spot-check recomputed exactly: lam 18622, yp=1, yq=16,
    qe=2353 -> upper/16 = 46,872,737.875 -> ceil = 46,872,738 = the emitted
    band_bound_num. Manifest cert: 11056482539/1e9 = 11.056482539,
    emp 771071/1e5 = 7.71071, slack 1.43391 <= 3.0. Consistent.

Empirical / prereg / C11 / report parity:
  - Thresholds in verifier match prereg exactly: KG-2 2.0/1.5, KG-3 2.0 dB / 5%,
    KG-4 p<0.01, KG-5 median slack 3.0, min_lean_theorems 120 (233 present),
    min_r5_mutants 12 (29 present). Amendment lambda_tgt=1.0, extra_stored_bits=0,
    eval_tuning_allowed=false, rss_limit 2560 MiB.
  - KG-1 is recomputed from raw integers only (:1255-1323), including A5's 64
    seed bits and the A8==A8_dual<A5 ordering; no trust in precomputed bools.
  - rho* is executed-mode-consistent: every T1/T2 row's diagnostic is
    re-derived from rho_layer_tail50 vs rho_star and required to match, and
    selected_branch is forbidden on non-actuated rows (:1361-1400, :1520-1575);
    both actuated branches must occur (:1460-1464).
  - C11 constants match the oracle bit-for-bit (HASH_MUL/INV, HASH_INC,
    HASH_AVAL/INV, TWO_BIT/NIBBLE masks, the 16 Had.16.3 masks, 0x43004300,
    max_biased_weight 109, boundary 128->128 / 129->130). Checks precede the
    printf of the *:true fields, so those literals are assertions, not claims.
  - SHA256SUMS has exactly 26 entries and the set is complete for the manifest
    (8 .py, 5 lean, 4 artifacts, 5 root docs, c11, interposition, 2 prereg JSON).
    Every declared hash agrees across SHA256SUMS / STAGE1_VERDICT.artifact_sha
    256s / STAGE1_REPORT / amendment (values cross-checked, not recomputed).
```

UNTESTED HYPOTHESES (explicitly not verified)

```
- No command was executed, so I did not reproduce lake build, leanchecker
  --fresh, the 29 mutants, `--check` byte parity, or the RSS figure. All
  "passes" above are structural: the code path that would enforce them exists
  and is not bypassed by an obvious constant.
- SHA-256 digests were not recomputed (read-only, no hashing tool permitted);
  I verified only that every declared pairing of the same artifact agrees.
- tier1_results.json / tier2a_smollm2_results.json are single-line JSON larger
  than line-based reads expose, so the raw per-seed numbers behind the report
  tables were not re-derived; only the report-to-verdict-to-manifest
  consistency and the a-priori construction path were checked.
- Whether the external gate runner actually uses `-I` is unknown; P1-1(a) is
  mode-independent (in-script sys.path insert), P1-1(b)/(c) are exploitable in
  the non-isolated mode the suite itself exercises.
```

FINAL VERDICT: `FIX_REQUIRED`

```
P0 = 0, P1 = 1 (P1-1, three mechanisms: untracked stdlib shadow, absent
pcwsc_cert_emitter fallback, absent test_pcwsc fallback).

The specific defect that blocked the last round is genuinely closed for
pcwsc_oracle: no hardcoded flag, top-level-only, symlink/FIFO/dir rejection,
nofollow+fstat reads, and a (dev,ino) import-identity check — and R5-M29 plus
the subprocess e2e really exercise it. But the same trust boundary was fixed
for exactly one of the three modules whose return values decide KG-5/KG-6, and
the hygiene walk still accepts arbitrary extra .py files in the study root —
one of which (hashlib.py) silently overrides the hash primitive that every
lock in the study depends on, even under -I. Close that (filename allowlist +
per-module inode identity + actually verify SHA256SUMS) and the gate-integrity
story is coherent.
```

session_id: local-c2cc91fa682d2e473ce479573c47c391fbd79b6d715b5e2020f2141256f1f562

````

---

## Verbatim Blinded Prompt Sent to Both External Reviewers (`6,785 B`, `BANNED_HITS: []`)

````markdown
Read multiple files in parallel batches per turn via read_file ONLY; NEVER invoke bash/shell or write tools.
IMPORTANT EXECUTION CONSTRAINT: Work strictly as a SINGLE reviewer in read-only mode. NEVER invoke shell/bash, file-write, edit, web, or subagent/workflow tools. Read large files in <=500-line slices with explicit start_line/end_line offsets so nothing truncates.

You are conducting an independent adversarial FINAL SIGN-OFF audit of the snapshot in the current working directory (`.`).
Note: A prior audit round passed all empirical Tier-0/Tier-1/Tier-2a, Lean, C11, and JSON AST gates (`0` scientific/empirical defects) except ONE blocking gate-integrity defect: `audit_python_hygiene_and_oracle_ast` skipped symlinks and hardcoded `"oracle_zero_floats_ast_ok": True` even when `pcwsc_oracle.py` was symlinked or missing. A surgical patch was applied ONLY to `pcwsc_verify.py`, `test_pcwsc.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`22/26` other files untouched).

Your mission: Perform a thorough, independent, zero-trust sign-off audit verifying BOTH (1) complete closure of the symlink/non-regular/missing-oracle I/O fail-open without regressions or residual loopholes, AND (2) full end-to-end soundness across the study code, proofs, C11 kernel, preregistration locks, and emitted report.

## Snapshot File Manifest (Relative to `.`)
- Core verifier & tests (updated):
  - `pcwsc_verify.py` (2,451 lines):
    - `L1-175`: imports, constants, `_strict_json_eq`, `_parse_float_strict`, `_no_dup_hook`, `_DIR_OPEN_FLAGS`, `_FILE_OPEN_FLAGS`
    - `L176-382`: `_open_dir_nofollow`, `_read_regular_file_nofollow`, `_write_regular_file_atomic`, `strict_load_json_file`
    - `L383-614`: `_strip_lean_comments_and_strings`, `audit_lean_source_static`, `verify_lean_library_live`
    - `L615-1132`: `audit_pure_q_oracle_ast` + AST/JSON/shadowing/format helpers
    - `L1133-1242`: `audit_python_hygiene_and_oracle_ast`
    - `L1243-1595`: `_reverify_cert_list`, `_reverify_tier1_budgets_raw`, `_reverify_tier2a_budgets_raw`, `_verify_rho_star_mode_consistency`
    - `L1596-2206`: `evaluate_verdict_from_artifacts` (`KG-1..KG-6`, `H1..H4`, `H1_V1_1`, `H2_V1_1`)
    - `L2207-2451`: `render_stage1_report`, `run_in_script_r5_mutants`, `verify_emitted_cert_matches_manifest`, `build_or_check`, `main`
  - `test_pcwsc.py` (1,392 lines): `L1-529` helpers/fixture, `L530-1031` `run_r5_mutant_suite` (`M01..M29`, esp. `L919-1030` `R5-M29`), `L1032-1392` `TestPCWSCV1` (esp. `L1285-1389` e2e `test_r5_m29_symlink_and_absent_oracle_fail_closed`)
- Exact-Q oracle, emitter, compiler, experiments, C11, Lean, prereg & artifacts (untouched since prior round):
  - `pcwsc_oracle.py` (575 lines)
  - `pcwsc_cert_emitter.py` (524 lines)
  - `pcwsc_compiler.py` (1,224 lines: `L1-450`, `L451-900`, `L901-1224`)
  - `pcwsc_lab.py` (720 lines: `L1-400`, `L401-720`)
  - `pcwsc_real_model.py` (1,050 lines: `L1-525`, `L526-1050`)
  - `pcwsc_cli.py` (67 lines), `c11/pcwsc_kernel.c` (310 lines)
  - `lean/PCWSCCompositionCert.lean` (2,700 lines in <=500L slices), `lean/VerifyAxioms.lean` (234 lines), `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`
  - `prereg_pcwsc_v1.json` (289 lines), `PREREG_PCWSC_V1.md` (144 lines), `prereg_amendment_v1_1.json` (75 lines), `PREREG_AMENDMENT_V1_1.md` (63 lines), `ISSUE_PCWSC_V1.md` (49 lines), `interposition_turn0.json` (268 lines)
  - `artifacts/smollm2_360m_cert.lean` (1,082 lines), `artifacts/smollm2_360m_manifest.json`, `artifacts/tier1_results.json`, `artifacts/tier2a_smollm2_results.json`
  - `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` (60 lines), `SHA256SUMS` (26 lines)

## Required Verification Checklist
1. **Symlink / Non-Regular / Absent-Oracle / Path-Escape Hardening (`pcwsc_verify.py` & `test_pcwsc.py`):**
   - Inspect `_open_dir_nofollow`, `_read_regular_file_nofollow`, `_write_regular_file_atomic`, `strict_load_json_file`, `audit_lean_source_static`, `verify_lean_library_live`, `audit_python_hygiene_and_oracle_ast`, `verify_emitted_cert_matches_manifest`, and `build_or_check`.
   - Check for ANY remaining bypasses: e.g., `pcwsc_oracle.py` absent, replaced by directory/FIFO/symlink, shadowed via `PYTHONPATH`/`sys.path`, nested decoy `sub/pcwsc_oracle.py`, symlinked `study_dir` or ancestor directory, stray symlink files/dirs/dangling symlinks anywhere in `study_dir`, `os.lstat` vs `O_NOFOLLOW | O_DIRECTORY` / `O_NOFOLLOW | O_NONBLOCK` + `fstat S_ISREG` race/TOCTOU windows, unguarded `read_text`/`read_bytes`/`write_*`/`shutil.copy*` paths in `pcwsc_verify.py` or `pcwsc_cert_emitter.py` calls (`verify_standalone_lean_cert`, `emit_lean_cert_from_manifest`), or relative-path / `..` / `0o644` / temp-file risks.
   - Verify `R5-M29` (`test_pcwsc.py:919-1030`, `L1285-1389`) actually exercises genuine failure paths without self-throws, vacuous triggers, or skipped assertions (`EXPECTED_R5_MUTANTS == 29`).
2. **Exact-Q Oracle AST & JSON Parser Soundness:**
   - Verify `pcwsc_oracle.py` uses strictly exact integers/Rationals (`0` floats, `0` `ast.Div`).
   - Probe `audit_pure_q_oracle_ast` (`pcwsc_verify.py:615-1132`) for any remaining escape vectors (`json.loads`/`json.dumps`/hooks/shadowing/walrus/`AugAssign`/`AnnAssign`/`TypeAlias`/dunders/string formatting/division/exponentiation/aliasing/nested scopes).
3. **Pure-Init Lean Proofs & Emitted Certificate Alignment:**
   - Verify `lean/PCWSCCompositionCert.lean`, `lean/VerifyAxioms.lean`, and `artifacts/smollm2_360m_cert.lean` contain zero `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `native_decide`, `Classical`, `propext`, `Quot.sound`, `funext`, `decide`, or non-`Init` imports, that `VerifyAxioms.lean` matches the exact library theorem set, and that the Lean propositions match `pcwsc_oracle.py` and `pcwsc_cert_emitter.py`.
4. **Empirical, Preregistration, C11, & Report Parity:**
   - Check zero `X_eval` peeking in a-priori conformal certificates (`pcwsc_compiler.py`, `pcwsc_lab.py`, `pcwsc_real_model.py`), exact bit-budget accounting (`KG-1`), honest `H1` falsification and `V1.1` `A8_dual` reporting, `rho_star` diagnostic vs executed-mode integrity, C11 kernel constants/bounds (`c11/pcwsc_kernel.c`), `STAGE1_VERDICT.json` / `STAGE1_REPORT.md` consistency, and `SHA256SUMS` completeness (`26` files).

## Output Format (Concise & Evidence-Backed)
- Report findings grouped strictly by **`P0` (Critical / Scientific or Gate Invalidation)**, **`P1` (Blocking Defect)**, and **`P2` (Non-Blocking Nit / Polish)** with exact `file:line` citations and concrete failure/attack mechanism. Distinguish clearly between verified facts and any untested hypotheses.
- Conclude with an explicit final verdict: **`BLINDED_PASS`** (only if `P0 = 0` AND `P1 = 0`) or **`FIX_REQUIRED`** (if `P0 > 0` or `P1 > 0`).

````
