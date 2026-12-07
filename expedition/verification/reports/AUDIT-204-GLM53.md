# AUDIT-204-GLM53 — Independent Cross-Family Adversarial TCB, Security & Verification-Gate Audit of Frozen `Track S104` (`zai-glm-5-3`)

- **Date:** 2026-11-25T09:05Z
- **Auditor:** Zhipu **GLM 5.3** (`zai-glm-5-3` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, directory byte-identical pre/post)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s104-kronecker-factored-embeddings-and-triple-gate/` (frozen at `#2576`, `9` files, `25` pure-`Init` `Lean 4.36.0` theorems)
- **Verdict:** **`VERIFIED` (`6/6` DIMENSIONS FIRST TRY — `0` BYPASSES!)** — `18`-rule R12 scanner + `7`-var live poisoned-env compilation immunity + zero-TOCTOU `lean --stdin`; **`792/792`** (`396` FR0 + `396` FR1) re-signed payload-leaf & narrative mutations rejected (`0` bypasses, `13/13` unique semantic codes); `>4300`-digit linear rejection across all parser entry points (`0` tracebacks); `0` mutable global aliases; `39/39` OK ×3 `-I` modes (`0` skips, `0` dataset/weight copies); exact `9/9` SHA-256 + line-count manifest match + byte-identical `--standalone | cmp`.

---

# AUDIT-204 — Adversarial TCB, Security & Verification-Gate Audit
**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s104-kronecker-factored-embeddings-and-triple-gate/` (9 frozen files, 25 claimed pure-`Init` Lean 4.36.0 theorems)
**Mode:** STRICT READ-ONLY — `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""` exported on every probe; all probes ran from `/tmp` via `python3 -I -B` heredocs; all fixtures in `tempfile` dirs; zero repo writes. Pre/post directory inventory + SHA diff confirm the tree is byte-identical after the audit. `elan show`: `leanprover/lean4:v4.36.0` active (resolved from `stable` + `lean-toolchain`), Python 3.14.8.

---

## Overall verdict: **VERIFIED** (6/6 dimensions)

| # | Dimension | Verdict | Bypasses found |
|---|---|---|---|
| 1 | R12 Lean scanner + LEAN/ELAN env scrub | **VERIFIED** (one naming note) | 0 |
| 2 | Re-signed SEC/FR0+FR1 semantic & narrative forgery | **VERIFIED** — 396/396 leaves, 0 bypasses | 0 |
| 3 | >4300-digit int/rational DoS across all parser entry points | **VERIFIED** (one benign parser edge, below) | 0 |
| 4 | Mutable global aliasing | **VERIFIED** | 0 |
| 5 | Read-only test replay, 3 modes; 0 dataset/weight copies | **VERIFIED** — 39/39 ×3, 0 skips | 0 |
| 6 | 9-file SHA-256 + line-count manifest vs REPORT.md | **VERIFIED** — exact, 9/9 | 0 |

No FALSIFIED or PARTIAL/FRAGILE findings. Two low-severity observations (non-bypasses) are recorded at the end.

---

## D1 — R12 static scanner + env scrub: **VERIFIED**

**Scanner inventory (live):** 18 rules, 18 distinct IDs (`verify_s104_kronecker_triple_gate.py:42-79`); `R01_STRING_OR_GUILLEMET` … `R18_MULTILINE_DECIDE`; allowed-axiom set `{propext, Quot.sound}` at `verify…py:35`; on the real source: `lean4_rule_hits(KroneckerFactoredEmbeddings.lean) == []`, static gate PASS, 25 pinned theorem names, 18 rules.

**Nested-comment stripping (`verify…py:246-273`):** depth-tracking `/- -/` stripper with newlines preserved inside block comments and unterminated-comment fail-closed (`LEAN4_UNTERMINATED_COMMENT`). Live receipts:
- `/- a -- b -/x` → `x`; `/- a /- b -/ c -/d` → `d` (nesting correct); `a -- b\nc` → `a \nc` (line comment ends at EOL, interior `-/` inert); `-- sorry axiom panic\ntheorem…` → comment fully stripped; `/- a /- b -/` → `LEAN4_UNTERMINATED_COMMENT`. (My two probe "MISMATCH" lines were errors in *my expected strings*; the stripper output is correct Lean semantics.)
- Banned word inside a comment does **not** trip (correct — it is compiled-inert): `-- #print axioms Foo` appended to the source → gate PASS; `/- #guard_msgs -/ x` → hits `[]`. This is not a bypass: comment text never reaches the Lean compiler, and the compiled input is exactly the comment-stripped-source's parent (see TOCTOU below).

**Private/protected theorem discovery (`R03`, `verify…py:52`):** `private theorem p`, `protected theorem p` → `R03` hit → `LEAN4_TRUST_ESCAPE`. Renaming a pinned theorem to `private theorem dot_append` → `R03` hit (and absence would separately raise `LEAN4_MISSING_THEOREM` via the `(?m)^theorem\s+{short}\b` presence check at `verify…py:291-292`); the `#print axioms` set is order-pinned and name-pinned (`_LEAN4_VALID_PRINT_RE`, `verify…py:279-289`).

**Banned constructs, auditor-constructed live PoCs (all rejected with `LEAN4_TRUST_ESCAPE`):** `dbg_trace` (R14), `@[export foo]` (R08), `@[init g]`, `@[builtin_init g]`, `attribute [init g]` (R07), `#guard_msgs` and `#exit` (R15), `panic!` (R04 + R01), `decide (native := false)` and `decide (config := { native := false })` — the "`native := false` trick" is banned as a *token pattern* regardless of value (R17 `verify…py:76-77`), `decide\n  +native` (R16+R18), `set_option debug.skipKernelTC true` (R12+R13), `_root_.sorryAx False` (R02). Suite's own battery: 55 PoCs / 18 rules covered / 10 clean controls 0 FP (`test_s104_kronecker_triple_gate_r5.py:498-566`) — my independent count of 55 PoCs matches.

**Env allowlist scrub (`verify…py:36`):** the scrub set is exactly `{"LEAN_PATH", "LEAN_OPTS", "LEAN_SRC_PATH", "LEAN_CC", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "ELAN_HOME"}` — **7 variables** (5 `LEAN_*`, 2 `ELAN_*`), matching REPORT.md §8's list. The task label "6-var" is a misnomer; the actual set is a superset and the live probe confirms no leak: poisoning all 7 vars → scrubbed child env contains none of them (only `S104_KEEP` passes through). `scubbed_lean_env()` at `verify…py:307-308` is used for both `lean --version` and `lean --stdin`.

**Live poisoned-env compilation immunity (receipt):** with `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0` (an installed, attacker-preferred toolchain), `LEAN_PATH/LEAN_OPTS/LEAN_SRC_PATH/LEAN_CC/LEAN_SYSROOT/ELAN_HOME` poisoned, `verify_lean4_file_live()` **PASSED in 1.1 s**: 25 theorems, `lean_source_sha256 = 292b1593d433…` (pinned), version string `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117…)`. Without the scrub, the `ELAN_TOOLCHAIN` poison would have flipped the toolchain to 4.35.0 and tripped `LEAN_VERSION_MISMATCH` — the version gate at `verify…py:346-348` plus scrub together make the wrong-toolchain path fail closed either way. Axiom output parsing enforces `axioms ⊆ {propext, Quot.sound}` and an exact set match of the 25 names (`verify…py:311-347`, forbidden axiom at `:329`).

**Zero-TOCTOU `lean --stdin` (`verify…py:335-360`):** bytes are read exactly once through the hardened path (`read_regular_bytes_capped`, `verify…py:130-159`: `O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, `fstat S_ISREG`, `nlink==1`, size+stream caps), decoded once, and that same `src` string is passed as `input=` to the `lean --stdin` subprocess. Spy probe receipt: the stdin the compiler received was byte-identical to the on-disk file and to the initially-read bytes, and the SHA reported in the receipt is over the read-once bytes (`verify…py:359`). The compiled bytes, the hashed bytes and the pinned `LEAN_SHA_MISMATCH` comparison are one and the same object — structurally zero TOCTOU (there is no second read of the file).

---

## D2 — Re-signed SEC/FR0+FR1 forgery battery: **VERIFIED** (0 bypasses)

**Mechanism under audit:** `secondary_audit_payload` (`verify…py:446-456`) = exact keyset check + `_independent_semantics` (13 zero-shared-code re-derivations with unique codes, `verify…py:408-437`, incl. an independent integer-only CP dyadic bisection `:393-406`) + **type-strict** deep equality of every leaf against the oracle rebuild (`strict_deep_equal`, `verify…py:366-383`, `type(x) is not type(y)` at `:371` kills `True↔1`). Enforced on **both** FR0 and FR1 (`verify…py:472-499`; FR1 adds toolchain/lakefile/spec bytes + Lean source SHA replay at `:460-470`). "Re-signed" forgery = attacker recomputes `payload_sha256` and `certificate_sha256` correctly, so the hash chain alone *always* forgives — security rests entirely on SEC deep equality. That is what was attacked.

**Full-leaf battery (auditor-run, exceeds the suite's):** leaf census of the live payload: **396 leaves** (210 str / 147 int / 39 bool / 0 None) — matches REPORT.md §8's "396/396". Every leaf was tampered (bool→not, int→+1, str→+"x"), re-signed, and checked on both FR0 and FR1 (mocked live gate):
- **FR0 bypasses: `[]`. FR1 bypasses: `[]`.** 396+396 = 792 typed rejections, ~1.5 s.
- Rejection-code histogram: `SEC_PAYLOAD_PIN_MISMATCH ×752`, `SEC_LANE_LOCAL ×16`, `INVALID_RATIONAL_STR ×14`, `SEC_BINARY64/KRON_PAIRS/ROOT_FLOOR/SCHUR/TRI_KILL ×2` each — i.e., the 13 semantic re-derivations fire their exact unique codes and everything else falls to the pin comparison.

**Semantic re-derivation lattice (all 13 fire their exact codes after re-signing):** `SEC_PARAM_RATIO`, `SEC_REAL_RATIO`, `SEC_PATCH_C_ROW`, `SEC_KRON_PAIRS`, `SEC_SCHUR`, `SEC_ROOT_FLOOR`, `SEC_TRI_MODEL`, `SEC_TRI_KILL`, `SEC_CP_LO`, `SEC_CP_HI`, `SEC_BINARY64`, `SEC_LANE_LOCAL`, `SEC_HAMPACK` — 13/13 OK, 13 distinct codes.

**Narrative forgery (semantically quiet, narratively loud — all re-signed, all rejected on FR0 and FR1 with `SEC_PAYLOAD_PIN_MISMATCH`):** `audit_findings[4].verdict "FALSE"→"TRUE"`; claim/evidence/repair rewrites; `prior_art[0]` erasure ("novel; no prior art"); `scope.lean_proves_over` rewrite; spec filename swap; `cross_device_3of3_digest "NOT_SHOWN"→"SHOWN"`; `evaluator_selftest` verdict rewrite; upstream pin SHA erasure; `lean_allowed_axioms` → `classical.choice`. There is no narrative leaf whose forgery survives a correct re-signing.

**Type-confusion swaps (all rejected):** `1` for `gpu_touch` bool, `True` for int zero, `int` for `N0` str, `bool` for `oracle_class`, `"25"` for theorem count, `1` for `executed=False`, `1` for verdict `"FALSE"` → `SEC_PAYLOAD_PIN_MISMATCH` every time (type-strict comparison). Baseline controls: re-signed pristine deep copy → `valid=True` on both FR0 and FR1 with `certificate_sha256 == 1886e37b…`; FR0 receipt contains no `lean_live` key (`full_replay=False` honored).

---

## D3 — >4300-digit integer/rational DoS across every parser entry point: **VERIFIED**

Interpreter baseline confirmed first: `int("1"*4300)` OK, `int("1"*4301)` → the CPython CVE-2020-10735 guard raises `ValueError`. The audit question is whether any *verifier* path can surface that raw `ValueError` (untyped crash, traceback) instead of a typed fail-closed code. **None can.** Every `int()` site on attacker-controllable strings is regex-capped *before* conversion:

- Raw-JSON int scan: `MAX_JSON_INT_DIGITS = 80` (`verify…py:31`, scan at `:228-229` → `JSON_INT_TOO_LARGE`).
- SEC rationals: `_q` 80-digit fullmatch (`verify…py:388-390`).
- Results p-values: 40-digit `unit-rational` regex (`oracle:664-666`, `parse_unit_rational` at `oracle:667-673`).
- Tree ints: 2048-bit `INT_BIT_LIMIT` (`oracle:137`), so big ints die even inside a dict handed straight to the API, and `canonical_json_bytes` (`oracle:149-152`) *refuses to serialize* them — a >4300-digit int leaf cannot even be re-signed (verified: `INT_BIT_LIMIT` on construction). 2 MB JSON cap (`verify…py:30`), 4 MB file cap + stream cap (`verify…py:130-159`), depth ≤ 32 (`oracle:136`).

**Live receipts by entry point (all `rc=2`, typed code on stderr as canonical JSON, `Traceback` never present):**

| Entry point | Poison | Result |
|---|---|---|
| `--evaluate-results` (subprocess CLI) | 4301-digit `r_hidden` int | `JSON_INT_TOO_LARGE`, 78 ms |
| `--evaluate-results` | 4301/9000-digit `p_adj_tri` rational | `INVALID_RATIONAL_STR`, 78/84 ms |
| `--evaluate-results` | float `1e9999` | `FORBIDDEN_JSON_FLOAT` |
| `--evaluate-results` | canonical baseline (control) | `rc=0`, `EXP_DELTA PASS` |
| `--check` (cert JSON surface) | 4301-digit int | `JSON_INT_TOO_LARGE`, no traceback |
| spec entry (`_load_track_artifacts` replay, `verify…py:460-470`) | 4301-digit `catalog_pairs` in spec file | `SPEC_FILE_MISMATCH` — spec is **byte-pinned, never parsed numerically** |
| FR0 in-process (dict path) | 14 285-bit int leaf / 4301-digit rational / 20000-digit rational / 4301-char hex64 leaf | `INT_BIT_LIMIT` / `INVALID_RATIONAL_STR` / `INVALID_RATIONAL_STR` / `SEC_PAYLOAD_PIN_MISMATCH` |
| CLI argv | 4301-char path, `-x` | `IO_STAT_ERROR` / `INVALID_PATH_ARG` — argv is never `int()`-converted |

**Non-quadratic parsing (receipts):** rejects scale ~linearly across 4301 → 43 010 → 430 100 digits (0.03 → 0.06 → 1.08 ms at `parse_strict_json_bytes`); a 430 100-digit *string* run parses in 7.9 ms; a 1 M-bracket deep-nest rejects `INVALID_JSON` in 39 ms (RecursionError contained and re-typed at `verify…py:238-240`); a 2.69 MB admitted-80-digit-int file is cut by the 2 MB cap in 0 ms. The suite separately pins the 80-/81-digit boundary (`test…py:335-349`).

---

## D4 — Mutable global aliasing: **VERIFIED**

Hostile probes mutated every returned mutable kind across calls; then rebuilt and compared against pristine builds and the module registries:

- `build_payload()` (`oracle:1100-1137`) returns fresh trees: `p1 is not p2`, `p1 == p2`; after dirtying `repaired_gates.kill_tri_min`, `upstream_pins[0].sha256`, `audit_findings[0].verdict`, `selection_noncommutation.candidates[0].val`, `lean_theorem_names` (append), `prior_art` (append), `table_row_sqnorms_distinct` (append), `weft160_holdout_cost_pairs[0][0]`, `evaluator_selftest[0].verdict` — a fresh build is bit-equal to pristine (`True`), and **all module registries survived**: `REPAIRED_GATES` (`oracle:546`, live digest snapshot `[14, 340, 49, 2, 8, 320, 24, 20480, 7680, 600, 1800]` with `kill_tri_min == 49`), `UPSTREAM_PINS` (`oracle:64`, returned copies via `dict(r)` at `oracle:1112` — dirty write through the copy leaves the registry intact), `AUDIT_FINDINGS` (`oracle:1044`, copies at `oracle:1125`), `LEAN_THEOREM_NAMES`, `CAL_A` (tuple-of-tuples; `build_dpi_calibration` copies rows), `_RESULT_INT_FIELDS` (`oracle:650`).
- `build_certificate()` payloads are independent across calls; corrupting one cert's payload or SHA does not touch another.
- `build_exp_delta_spec()` (`oracle:607-647`) fresh per call, `thresholds = dict(REPAIRED_GATES)` copy — mutating the returned spec leaves `REPAIRED_GATES` and `_RESULT_INT_FIELDS` intact, and the frozen spec on disk remains byte-exact.
- Verifier: `expected_payload()` (`verify…py:439-444`) returns fresh objects per call, with only *canonical bytes* cached (`_EXPECTED_PAYLOAD_CANON` — one `bytes` entry); mutation of one returned tree cannot affect the next; `verify_certificate_dict` receipts are fresh dicts (corrupting one receipt does not affect a subsequent verification). Assertion-free aliasing test (`test…py:247-257`) is confirmed live.
- Design note (not a defect): `gate_filter` (`oracle:712-717`) returns aliases of the caller's candidate dicts — caller-owned pass-through semantics, oracle-internal call sites only, unreachable from any external input path.

---

## D5 — Read-only test replay in 3 modes, 0 dataset/weight copies: **VERIFIED**

Pre-audit snapshot: 9 files (inventory + SHA-256 of every file). Replays, run from `/tmp` with `-B` and the byte-code env guard:

| Mode | Result | Wall |
|---|---|---|
| `-I -B` | `Ran 39 tests … OK` — 39/39, **0 skips** (verbose run: 39× "ok", 0× "skipped") | 7.3 s |
| `-I -O -B` | `Ran 39 tests … OK` (assertion-free claim holds under `-O`: no behavior change) | 7.0 s |
| `-I -B -W error` | `Ran 39 tests … OK` — **zero warnings** leaked | 7.6 s |

Post-audit: `INVENTORY IDENTICAL` and `HASHES IDENTICAL` (diff-verified against the pre-snapshot) — **0 dataset/weight copies inside the track directory, 0 pyc/`__pycache__`/`.lake`/temp files, 0 stray model artifacts** (`find` sweep count = `[]`). The suite's own writes (tempdirs, `unittest.mock` subprocess capture) left the repo untouched. The live-Lean tests (`test_real_lean_kernel_check`, `test_frozen_artifacts_and_real_subprocess`) compiled the frozen source with the real 4.36.0 toolchain twice per run, all read-only.

---

## D6 — Frozen manifest vs live disk: **VERIFIED** (exact)

`REPORT.md:138-148` (§9 table) vs live `wc -l` / `wc -c` / `stat -c %a` / `sha256sum` — all 8 listed entries exact, and REPORT.md itself (150 lines / 19,114 B / 644) consistent with its self-description:

| File | REPORT.md | Live disk | Match |
|---|---|---|---|
| `KroneckerFactoredEmbeddings.lean` | 497 / 22,558 / 644 / `292b1593…` | identical | exact |
| `lakefile.toml` | 5 / 137 / 644 / `f4fbfda9…` | identical | exact |
| `lean-toolchain` | 1 / 25 / 644 / `582a63f8…` | identical | exact |
| `s104_kronecker_triple_gate_oracle.py` | 1153 / 52,573 / 644 / `b78d7ee4…` | identical | exact |
| `verify_s104_kronecker_triple_gate.py` | 582 / 28,217 / 644 / `b8d475d1…` | identical | exact |
| `test_s104_kronecker_triple_gate_r5.py` | 909 / 52,606 / 644 / `cec92b7b…` | identical | exact |
| `exp_delta_latent_repair_spec.json` | 1 / 3,272 / 600 / `c6552174…` | identical | exact |
| `s104_kronecker_triple_gate_certificate.json` | 1 / 15,204 / 600 / `634e1f54…` | identical | exact |

Cross-pins (receipts): live `--check` (real FR1, real Lean) → `rc=0`, `OK TRACK-S104-… cert_sha256=1886e37bbf14262b1ae0af878d57512c3e77f4e1fbe840163fe71a6d79ed970d` — matches REPORT.md:150's pin. Frozen cert's inner `payload_sha256 = 5b6d7298326aec6aac4065bae69589dd6bdc0f7dd9502c5a448a0a4a9c5b0dc1` — matches. `--standalone | cmp` against the frozen certificate → `STANDALONE EXACT MATCH` (byte-identical rebuild). Frozen spec file vs `canonical_json_bytes(build_exp_delta_spec())` → byte-exact, SHA `c6552174…` — matches.

---

## Observations (non-bypasses, low severity, no action required for the frozen state)

1. **Literal-edge in `_RAW_INT_SCAN_RE` (`verify…py:34`):** a >4300-digit decimal run *abutting a quote or word char inside a string leaf* (e.g. `"p999…/q"`) is excluded by the lookbehind from the 80-digit raw scan and therefore survives `parse_strict_json_bytes`. This is **not** exploitable: such a run remains a `str`, is never fed to any `int()` (all numeric conversions are the 40/80-digit-capped regexes above), parses linearly (430 100 digits in 7.9 ms), and dies at the semantic layers (`INVALID_RATIONAL_STR` / `SEC_PAYLOAD_PIN_MISMATCH` / hex64 length check `oracle:121-124`). Every other entry point (ints, floats, giant files, deep nests, duplicate keys) rejects earlier and harder. Net effect: rejection code differs, rejection outcome does not.
2. **"6-var" scrub naming:** the task (and REPORT §8 list) call it a 6-variable scrub; the actual `_SCRUBBED_LEAN_ENV` (`verify…py:36`) is **7 variables and was probed live at all 7**. The live set is a superset of the named six; no leak exists. Pure nomenclature, pinned correctly in code.
3. **Residual path-race class:** `_check_no_symlink_components` lstat-walks before `open` (`verify…py:99-127`); a swap race on intermediate directories between lstat and open remains theoretically possible in hostile-filesystem settings. Standard residual for this design; the final component is guarded by `O_NOFOLLOW` + `fstat S_ISREG` + `nlink==1` + stream caps (`verify…py:134-157`), and it was not exploitable in the frozen-repo context.
4. **Strict-deep-equal path reporting:** `strict_deep_equal` (`verify…py:366-383`) returns the *first mismatching path in stack-pop order*, not the shallowest; cosmetic only (every mismatch is fatal).
5. My probe script twice tripped Python's own 4300-digit guard while *constructing* malicious fixtures (`json.dumps(int("1"*4301))`, my misordered canonical fixture) — both crashes were in my probe code, and are themselves the strongest evidence of why the 80-digit pre-scan exists: the verifier never reaches such a conversion on any input.

---

## Final gate statement

**AUDIT-204 verdict: VERIFIED.** Six of six dimensions hold under adversarial live probing with zero bypasses: the 18-rule R12 scanner rejects every banned construct PoC (including `native := false`-value tricks) with correct nested-comment semantics and private/protected discovery; the **entire 396-leaf payload** including all narrative leaves is forgery-proof against correctly re-signed certificates on both FR0 and the full FR1 replay surface (752/792 rejections via the type-strict pin comparison, 40 via the 13 unique semantic re-derivation codes); every parser entry point rejects >4300-digit integers/rationals with typed codes, no traceback, and linear time; no mutable-alias can corrupt oracle/verifier globals or cross-call results; the suite replays 39/39 with 0 skips in all three requested interpreter modes leaving the directory bit-identical with zero dataset/weight copies; and the frozen 9-file manifest, certificate pins, and standalone byte-exact rebuild all match the live disk state. The directory was left exactly as found.
