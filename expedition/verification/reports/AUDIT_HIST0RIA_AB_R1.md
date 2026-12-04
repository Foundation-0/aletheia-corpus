# Blinded External R1 Audit Report — `EXP-HIST0RIA-AB-FUSION` (`studies/hist0ria_ab_fusion/`)

- **Audit ID:** `EXP-HIST0RIA-AB-FUSION-R1-AUDIT`
- **Date (UTC):** `2026-12-04 05:57Z`
- **Target Study:** `$HOME/Projects/expedition/studies/hist0ria_ab_fusion/` (`17` files, `16` entries in `SHA256SUMS` `sha256:f637239c54c1cd230b831628d078c107f0c998c9d9eb4207df9f42906a740807`, `6,317` total lines across `17` files; `STAGE1_VERDICT.json` `sha256:f604a75d911814a9967f3f6b4793dca442179a75a697c0e70092bfa5d4827fb4`, `payload_sha256:8afcc24991e9ffa6e9bd65b36456d2637e6d5732aff974d27879b7efa0849c32`; `STAGE1_REPORT.md` `sha256:20677767200aa05722154c0ce139c1c9d8efa7025f064aa6dfe7f70bfd01e969`; `verify_hist0ria_ab.py` `sha256:63047a8bbb54c780f9c7b1affc7e2070e5229743816a9408912dfa9a09eaf2aa`; `test_hist0ria_ab.py` `sha256:123d2c7d53f84500a23ba5411731f35f23856a614778e84d5133eb36f5d66466`)
- **Law-4 Novelty Tier:** **`N1`** (Phase-A `N0` historical reconstructions fused with Phase-B Pure-`Init` Lean `4.36.0` lifts and `SOP-22` exact-operator spectral duality)
- **Execution Envelope:** CPU / Pure-`Init` Lean `4.36.0` only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `0` GPU execution, `$0` cloud spend)
- **External Reviewer Provenance (`SOP-11` / `H4` ZERO Claude, `$0` Marginal Credits):**
  - **CLI / Model:** `hermes` (`v0.23.4`) / `tencent/hy4` (Nous Portal `Hermes Plus`, `$0` marginal credits, `0` Claude per `H4`)
  - **Command Receipt:**
    `HERMES_IGNORE_RULES=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r1/study --prompt $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r1/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r1/EXT_R1.log --timeout 1200`
  - **External Outcome:** `rc=0`, `elapsed=784.2s`, `homing=ORBITING p_fail=0.75 score=-0.50 (0.2ms)`, `session_id=local-1a805faf6fce83cbfc4fb657cf730979cf3d5274cbe9fef91665b3c5f89092ad`; `prompt_sha256: 583f594a1025d11010f23aace14b85763f4d43a817b53fc410e1557e0c5c7f74` (`CLEAN_PROMPT=1`, zero model/vendor/tier/CLI/host-path/internal-coord hints); `log_sha256: 5c918a66ab20c1337908431e8814142a8fa278ebf028f2dab2c790104b966eb3` (`94` lines, `16,526` B)
  - **Snapshot Hygiene (`SOP-11` / `K-06`):** Isolated `chmod -R a-w` RO snapshot at `$HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r1/study/`, `POST_RO_SNAP_PARITY_RC=0` (`diff -rq` vs source study), `SHA256SUMS` `16/16 OK`, snapshot deleted and parent directory removed post-verdict.

---

## 1. Verdict

**`FAIL`** (`NEEDS-FIX` before R2 / PR undrafting) — **`P0: 0 | P1: 3 | P2: 4`**

All **`131 / 131` public Pure-`Init` Lean `4.36.0` theorems** are genuinely sound, non-vacuous, and proved with **literal `[]` zero axioms** (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`), and all four Python mathematical cores (`NineChaptersQ2`, `PolygonAcceleration`, `BamanaWalshDuality`, `HipparchusLaw2b`), `12/12` R5 negative controls, `148/148` `--guards require` mutants, `3x -I -B` parity, and `STAGE1_VERDICT.json` parity pass deterministically on host replay (`P0 = 0`).

However, the automated verifier `verify_hist0ria_ab.py` contains **`3` `P1` enforcement/coverage/parsing gaps** identified by the blinded external reviewer and independently confirmed against the source: (1) static Lean scanning omits the compiled root module `lean/Hist0riaAB.lean` and omits key forbidden tokens (`opaque`, `Classical.choice`, `Quot.sound`, `propext`, `ofReduceBool`, `reduceBool`, `#eval`) plus whitespace-flexible checks and `lakefile.toml` table-header/executable enforcement; (2) `FullEnvAudit` whitelists `Quot.sound` in `bad` and `validate_live_lean_outputs` never enforces `fe_quot == 0`, `fe_zero`, or `fe_propext` / `fe_pub` bounds against the report's claims; and (3) `validate_live_lean_outputs` applies `PRINT_AXIOMS_NONE_RE` after `PRINT_AXIOMS_LIST_RE` without duplicate-key rejection or exact key-set equality, allowing a forged/duplicate `does not depend on any axioms` line (e.g., via unblocked `#eval`) to overwrite a nonzero-axiom line, while ignoring subprocess `stderr`.

- **External Reviewer (`hermes` / `tencent/hy4`) Verdict:** **`FAIL`** (**`P0: 0 | P1: 3 | P2: 3`**)
- **Host Deterministic & Cross-Check Delta:**
  - Confirmed `P1-1` (`ext P1-01`), `P1-2` (`ext P1-02`), and `P1-3` (`ext P1-03`) directly in `verify_hist0ria_ab.py`, noting additionally that `#eval` is absent from `FORBIDDEN_LEAN_TOKENS` (`P1-1`/`P1-3`) and `lakefile.toml` scanning (`L1066-1073`) skips `[[...]]` lines while allowing `name` inside `[[lean_exe]]`.
  - Confirmed live `FullEnvAudit` numbers on the shipped Lean library (`675` total = `505` public + `170` private; `659` literal `[]`, `16` `[propext]`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `bad_other`), verifying the math/proofs themselves have zero `Quot.sound` or `Choice` leaks even though the verifier gate fails to enforce `fe_quot == 0`.
  - Confirmed `P2-1..3` (`ext P2-04..06`) against `verify_hist0ria_ab.py` and `test_hist0ria_ab.py`.
  - Added host finding **`P2-4`**: `STAGE1_REPORT.md:22` calls all `16` `[propext]`-only constants `"16 internal [propext] splitter equations"`, whereas live Lean `FullEnvAudit` inspection shows they are `11` constructor `.injEq` theorems (`ZExpr.*.injEq`, `Bit2.mk.injEq`, `Bit4.mk.injEq`, `QFrac.mk.injEq`, `QS2.mk.injEq`, `Law2bRecord.mk.injEq`) and `5` `instReprZExpr*` constants (`deriving Repr` for `ZExpr`).

---

## 2. Deterministic Host Parity Checks (Executed Directly on Clean Temp Copy / Study)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Cold Lean `4.36.0` Replay** | Clean temp copy: `lake build -R`, `lake env lean -DwarningAsError=true VerifyAxioms.lean`, `lake env leanchecker --fresh Hist0riaAB`, `lake env leanchecker --fresh VerifyAxioms` | **`PASS`** (`COLD_LEAN_RC=0`, `packages = []`, `0` warnings, **`131/131`** public theorems literal `[]`) |
| **`FullEnvAudit` (`Hist0riaAB.*` + private)** | Live `Lean.collectAxioms` over all `Hist0riaAB.*` & `_private.Hist0riaAB.*` constants (`STAGE1_VERDICT.json` + standalone inspection of all nonzero-axiom constants) | **`PASS`** (**`675/675`** constants: `505` pub + `170` priv; `659` literal `[]`, `16` `[propext]` [`11` `.injEq` + `5` `instReprZExpr*`], **`0` `Quot.sound`**, **`0` `Classical.choice`**, **`0` `bad_other`**) |
| **Lean Public Theorem Count** | Source declaration scan across all `7` `.lean` files | **`PASS`** (`45 + 43 + 18 + 16 + 9 = 131` public theorems, `0` `axiom`/`opaque`, `VerifyAxioms.lean` matches `131/131`) |
| **AST Purity Scan** | Python AST walk over `verify_hist0ria_ab.py` & `test_hist0ria_ab.py` | **`PASS`** (`ast.Div=[]`, `float_consts=[]`, `float_names=[]`, `bare_asserts=[]` on both files) |
| **`3x -I -B` Bit-Identical Parity (R4)** | `PYTHONDONTWRITEBYTECODE=1 python3` with `-I -B`, `-I -O -B`, `-I -B -W error` on `test_hist0ria_ab.py`, `verify_hist0ria_ab.py --test`, and `verify_hist0ria_ab.py --static-lean` | **`PASS`** (`test_hist0ria_ab.py` `RC=0` `OK` x3; `--test` `sha256:155c432653c0d2c4c28adfd94f43a10c4e070df1cdc34438d75d3f96d2d7a5de` x3; `--static-lean` `sha256:bfda7362aadb8284e79d2bbd86caf4781b53e7dde5c74b31db60464b128ed797` x3) |
| **Live-Lean Disk Parity** | Clean temp copy: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hist0ria_ab.py --check` | **`PASS`** (`LIVE_CHECK_RC=0`, `VERDICT_EXACT_MATCH=1`, bit-identical `f604a75d...` to `STAGE1_VERDICT.json`) |
| **Mutation Testing (`aletheia mutate`)** | Clean temp copy: `mutate verify_hist0ria_ab.py --guards require --max-mutants 0 --workers 4 --test-cmd "python3 -I -B test_hist0ria_ab.py"` | **`PASS`** (**`148 / 148` (`100.0%`)**, `survived=0`, `null_mutant=passed`, `truncated=False`, `MUTATE_RC=0`) |
| **Aletheia `audit-check`** | `audit-check studies/hist0ria_ab_fusion --scripts verify_hist0ria_ab.py test_hist0ria_ab.py --lean-audit --allow-project-import Hist0riaAB --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`RC=0`, `status=PASS`, `files=17`, `py=2`, `json=2`, `r4=2/2`, `lean=7/7`, `lean_findings=0`, `safety_findings=0`, `leak_count=0`, `pycache=0`, `crlf=0`, `bare_assert=0`, `ancestors=0`) |
| **Artifact SHAs & RO Parity** | `sha256sum -c SHA256SUMS`; `diff -rq` vs `$HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r1/study` | **`PASS`** (`16/16 OK`, `POST_RO_SNAP_PARITY_RC=0`) |

---

## 3. Verified Findings Table

| ID | Severity | Location | Technical Mechanism | Minimal Fix |
|---|---|---|---|---|
| **P1-1** | **`P1`** | `verify_hist0ria_ab.py:33-39, 41-55, 1059-1097` | `validate_lean_dir_static` scans `LEAN_MODULES` (the `5` files in `Hist0riaAB/`) and `VerifyAxioms.lean`, omitting the compiled root module `lean/Hist0riaAB.lean`. `FORBIDDEN_LEAN_TOKENS` omits `opaque`, `Classical.choice`, `Quot.sound`, `propext`, `ofReduceBool`, `reduceBool`, `#eval`, and uses single-space literals (`"axiom "`, `"partial def"`, `"import Lean"`, `"import Mathlib"`) bypassed by tabs/newlines/multiple spaces. Also `lakefile.toml` parsing (`L1069`) skips `[[...]]` lines while `ALLOWED_LAKEFILE_KEYS` (`{"name", "defaultTargets"}`) permits `[[lean_exe]]` + `name = "..."`. | Scan `lean/Hist0riaAB.lean` (rejecting any `theorem` or forbidden token there too), use word/whitespace-aware regexes covering `opaque`, `Classical.choice`, `Quot.sound`, `propext`, `ofReduceBool`, `reduceBool`, `#eval`, `axiom`, `partial\s+def`, `import\s+(Lean|Mathlib)`, and parse `lakefile.toml` via `tomllib` enforcing exact allowed `[[lean_lib]]` tables and keys. |
| **P1-2** | **`P1`** | `verify_hist0ria_ab.py:75-109, 1136-1149, 1374-1375` | `FULL_ENV_AUDIT_SCRIPT` (`L101`) computes `bad := axs.filter (fun a => a != ``propext && a != ``Quot.sound)`, whitelisting `Quot.sound` into `quotOnly`. Meanwhile `validate_live_lean_outputs` (`L1146-1148`) and `build_verdict` (`L1374-1375`) enforce only `fe_choice == 0` and `fe_bad == 0`, never requiring `fe_quot == 0`, `fe_zero >= len(public_thms)`, or exact/bounded `fe_propext`. Thus a `Quot.sound` leak or a forged `FullEnvAudit` summary with `quot=7, zero=0` passes `KG5` even though `STAGE1_REPORT.md:22` claims `0 Quot.sound` and `659 literal []`. | Stop whitelisting `Quot.sound` in `bad` (or explicitly enforce `require(fe_quot == 0, ...)`), bind `fe_zero >= len(public_thms)` / expected `propext` upper bound (`fe_propext <= ...`), and include `fe_quot == 0` in `kg_lean_live`. |
| **P1-3** | **`P1`** | `verify_hist0ria_ab.py:67-68, 1095-1096, 1100-1135` | `validate_live_lean_outputs` runs `PRINT_AXIOMS_LIST_RE.finditer(va_stdout)` before `PRINT_AXIOMS_NONE_RE.finditer(va_stdout)`, does not reject duplicate symbol entries or extra symbols (`set(ax_map) == set(public_thms)` / `len(ax_map) == len(public_thms)`), and never checks `stderr` on any Lean subprocess (`lake build`, `leanchecker`, `VerifyAxioms`, `FullEnvAudit`). Paired with `set(printed) == set(public_thms)` (`L1096`, allowing duplicates) and unblocked `#eval` (`P1-1`), a second `'sym' does not depend on any axioms` line overwrites a `[Classical.choice]` entry with `[]`. | Parse `va_stdout` in a single line-by-line pass rejecting duplicate lines for any symbol, require `len(ax_map) == len(public_thms)` and `set(ax_map) == set(public_thms)` plus `len(printed) == len(public_thms)` in `VerifyAxioms.lean`, and capture/require clean `stderr` (or `-DwarningAsError=true` across `lake build`). |
| **P2-1** | `P2` | `verify_hist0ria_ab.py:1012-1056`; `test_hist0ria_ab.py:312-319` | `strip_lean_comments` handles nested `/- ... -/`, `--`, and `"..."`, but omits Lean char literals (`'...'`), raw strings (`r#"..."#`), and interpolated strings (`s!"..."` / `m!"..."`). Zero occurrences exist in current `.lean` files. | Add lexer states for char literals, raw strings, and interpolated strings with unit tests in `test_hist0ria_ab.py`. |
| **P2-2** | `P2` | `verify_hist0ria_ab.py:1377-1384` | `kill_gates` `KG1..KG4` are hardcoded `True`, relying solely on `GuardError` exceptions inside `verify_coreN_*` rather than deriving booleans from `c1..c4` fields. | Derive `KG1..KG4` booleans directly from `c1..c4` invariance checks. |
| **P2-3** | `P2` | `test_hist0ria_ab.py:81-100`; `verify_hist0ria_ab.py:204, 1189-1226` | `test_strict_json_and_eq_and_lf` covers `NaN` and `1.25` but omits explicit negative unit tests for `-Infinity`, `1e999`, `1e-999`, and `-0.0` (verified safe by code inspection of `_reject_float` / `_reject_constant`). `subprocess.run` and `read_lf_text` `.decode("utf-8")` do not wrap `TimeoutExpired` / `OSError` / `UnicodeDecodeError` into `GuardError` (still fail-closed, uncaught). | Add negative tests for `-Infinity`, `1e999`, `1e-999`, `-0.0` and wrap subprocess/IO/decode errors in `GuardError`. |
| **P2-4** | `P2` | `STAGE1_REPORT.md:22` | *(Host `FullEnvAudit` finding)* Describes all `16` `[propext]`-only constants as `"16 internal [propext] splitter equations"`, whereas live `Lean.collectAxioms` inspection shows `11` constructor `.injEq` theorems (`ZExpr.*.injEq`, `Bit2.mk.injEq`, `Bit4.mk.injEq`, `QFrac.mk.injEq`, `QS2.mk.injEq`, `Law2bRecord.mk.injEq`) and `5` `instReprZExpr*` constants (`deriving Repr` for `ZExpr`). | Reword `STAGE1_REPORT.md:22` to `"16 auto-generated [propext] constants (11 .injEq + 5 instReprZExpr*)"`. |

---

## 4. Verbatim External Reviewer Output (`hermes` / `tencent/hy4`, `EXT_R1.log`)

`sha256: 5c918a66ab20c1337908431e8814142a8fa278ebf028f2dab2c790104b966eb3` (`94` lines, `16,526` B):

````text
I have now read 100% of the study (all 17 manifest files, in ≤500-line slices) and verified the verdict JSON's structure/values via targeted substring searches. Here is the audit.

VERDICT: FAIL
COUNTS: P0=0 P1=3 P2=3

======================================================================
FINDINGS
======================================================================

P0 — none. All 131 public Lean theorems were inspected; none is vacuous (no contradictory/impossible hypotheses, no `x = x` tautologies, no weakened hypotheses), the polynomial normalizer's evaluation-soundness (`zEvalPoly_zNorm`) and reflection bridge (`zpoly_eq_of_znorm_eq`) are proven by induction over `ZExpr`, and the four Python cores are exact, fail-closed computations. No forbidden token appears in real Lean code (only in doc-comment headers, lines 4–6 of each module). No mathematical falsity was found in any theorem statement.

----------------------------------------------------------------------
P1-01  Static Lean scan has coverage gaps: root module omitted + token list incomplete
  File: verify_hist0ria_ab.py:33-39, 41-55, 1059-1097
  Mechanism:
   - `validate_lean_dir_static` reads `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, then iterates `LEAN_MODULES` = the 5 files under `lean/Hist0riaAB/`, then `VerifyAxioms.lean`. It NEVER reads `lean/Hist0riaAB.lean` (the 11-line root module and a `defaultTargets` `[[lean_lib]]`). That file is compiled by `lake build` (the whole `lean/` dir is `copytree`'d), yet a `set_option`, `unsafe`, `axiom`, `opaque`, or `import Mathlib` placed there is invisible to the static gate. The audit spec explicitly names `Hist0riaAB.lean` as a required static-scan target.
   - `FORBIDDEN_LEAN_TOKENS` = `sorry, admit, "axiom ", native_decide, grind, bv_decide, "import Lean", "import Mathlib", set_option, unsafe, "partial def", run_cmd, addDecl`. Against the spec's required set (`set_option, sorryAx, ofReduceBool, reduceBool, bv_decide, grind, native_decide, axiom, opaque, Classical.choice, propext, Quot.sound`), it omits `opaque`, `Classical.choice`, `Quot.sound`, `propext`, `ofReduceBool`, `reduceBool` (and only catches `sorryAx` as a substring of `sorry`). Those usages are only caught secondarily by the live `#print axioms` `len(axs)==0` check for the 131 public theorems, not by the static gate; `--static-lean` mode performs no kernel check at all.
  Minimal fix: add `"Hist0riaAB.lean"` to the scanned file set (root module), and extend `FORBIDDEN_LEAN_TOKENS` with `opaque`, `Classical.choice`, `Quot.sound`, `propext`, `ofReduceBool`, `reduceBool`.

P1-02  FullEnvAudit does not enforce Quot.sound / propext / zero counts; report numbers are ungated
  File: verify_hist0ria_ab.py:75-109 (embedded Lean script), 1136-1148
  Mechanism:
   - The embedded `FULL_ENV_AUDIT_SCRIPT` filters `bad := axs.filter (fun a => a != ``propext && a != ``Quot.sound)`, i.e. it explicitly WHITELISTS `Quot.sound` and `propext`, classifying them as `quotOnly` / `propextOnly`. So `collectAxioms` catching `Classical.choice` (via `choiceLeaks` and `badOther`) and `sorryAx`/`ofReduceBool` (via `badOther`) works, but a `Quot.sound` dependency in ANY compiled public or `_private.Hist0riaAB.*` constant is silently counted as "quotOnly" and never flagged. This directly answers the audit question: FullEnvAudit does NOT genuinely catch `Quot.sound`.
   - `validate_live_lean_outputs` parses all 8 FullEnvAudit fields (`fe_total..fe_bad`) but enforces only `total>0`, `pub+priv==total`, `fe_choice==0`, `fe_bad==0`. It never requires `fe_quot==0`, never bounds `fe_propext`, never checks `fe_zero` vs the claimed `659`, and never cross-checks `fe_pub`/`fe_zero` against `len(public_thms)`/`literal_zero_axiom_count`. A forged summary such as `total=675 pub=505 priv=170 zero=0 propext=0 quot=7 choice_leaks=0 bad_other=0` passes identically. Therefore the report's headline claims (`0 Quot.sound`, `659 literal []`, `16 [propext]`, `675/505/170`) are NOT enforced by the verifier.
  Minimal fix: `require(fe_quot == 0, ...)`, require `fe_zero == <expected literal-zero constant count>`, bound `fe_propext`, and cross-check `fe_pub`/`fe_zero` against the theorem set; stop whitelisting `Quot.sound` in `bad`.

P1-03  Live Lean stdout parsing is not strict; forged/duplicate/extra lines can pass
  File: verify_hist0ria_ab.py:67-68, 1100-1134
  Mechanism:
   - `ax_map` is built from `va_stdout` with `finditer` on `PRINT_AXIOMS_LIST_RE` then `PRINT_AXIOMS_NONE_RE`, and the loop iterates only over `sorted(public_thms)`. There is NO `require(len(ax_map) == len(public_thms))`, no rejection of duplicate symbol lines, and no check that `ax_map` keys ⊆ `public_thms` — extra/forged `#print axioms` lines are silently ignored, so "extra public theorems not in VerifyAxioms.lean" are not rejected at the live-output layer.
   - Because `PRINT_AXIOMS_NONE_RE` (`'X' does not depend on any axioms`) is applied AFTER `PRINT_AXIOMS_LIST_RE` (`'X' depends on axioms: [...]`), a forged duplicate "no axioms" line for the same symbol OVERWRITES the LIST entry with `[]`, masking e.g. `[Classical.choice]` and evading `LEAN_FORBIDDEN_AXIOM` / `LEAN_NONZERO_AXIOM`. The R5 controls only test each form in isolation, never the duplicate.
   - No `stderr` is passed to or inspected by `validate_live_lean_outputs` (only `ver_stdout`, `va_stdout`, `fullenv_stdout`); a Lean run with rc=0 but warnings on stderr passes. Truncated output IS caught (`sym in ax_map` per theorem), but the above forgeries are not.
  Minimal fix: require `len(ax_map)==len(public_thms)` and `set(ax_map)==set(public_thms)`, reject duplicate symbol lines via a single ordered parse, pass/validate stderr emptiness, and cross-check `ax_map` against FullEnvAudit counts.

----------------------------------------------------------------------
P2-04  `strip_lean_comments` does not handle char literals / raw / interpolated strings
  File: verify_hist0ria_ab.py:1012-1056 (test: test_hist0ria_ab.py:312-319)
  Mechanism: handles nested `/- -/`, `--`, and ordinary `"..."` with backslash escapes; but Lean char literals `'...'` (e.g. `'"'`), raw strings `r#"..."#`, and interpolated `s!"..."`/`m!"..."` are not recognized — a `'` char literal containing `"` opens `in_str` and the `"#`/`s!` delimiters are ignored. No module currently uses these constructs, so there is no live bypass, but a forbidden token behind such a construct could be mis-parsed. Minimal fix: add states for `'...'`, `r#`/`"#`, and `s!`/`m!`.

P2-05  `kill_gates` KG1–KG4 are hardcoded `True`
  File: verify_hist0ria_ab.py:1377-1384
  Mechanism: KG1..KG4 are literal `True`, not derived from `c1..c4`. `overall_pass` in live mode therefore depends only on KG5 (Lean) and KG6 (R5 controls); core correctness is enforced solely by `GuardError` exceptions thrown inside `validate_coreN_results`. A core that silently returned bad data with a removed guard would still report `KG1..KG4: true`. Minimal fix: bind each KG to an explicit boolean from its `compute_*`/`validate_*` result.

P2-06  Test-suite edge-case gaps + fail-closed-but-unhandled subprocess errors
  File: test_hist0ria_ab.py:81-100; verify_hist0ria_ab.py:1189-1226
  Mechanism: `parse_strict_json` correctly rejects `NaN`, `Infinity`, `-Infinity`, `1e999`, `1e-999`, `-0.0`, duplicate keys, `\r`, and bool≠int, but the tests only exercise `NaN`, `1.25`, dup-key, CRLF, and bool≠int — no `-Infinity`/overflow/underflow/`-0.0` negative cases. The `subprocess.run` calls have `timeout=` but no `except subprocess.TimeoutExpired`/`OSError`/`UnicodeDecodeError`; a timeout/file error propagates as an uncaught crash (fail-closed, so no false PASS, but no controlled error code). Minimal fix: add the missing JSON negative tests and wrap subprocess calls with explicit `GuardError` codes.

======================================================================
LEAN AUDIT MATRIX
======================================================================
Counts verified by `^theorem ` per file and by the 131 `#print axioms` lines in `VerifyAxioms.lean` (lines 9–147). VerifyAxioms section headers claim 45/43/18/16/9 = 131; all match exactly. `set(printed)==set(public_thms)` is enforced statically (line 1096) and every live `#print axioms` line is required present with `len(axs)==0` (1128-1133). No omitted public theorem; the 97 `private theorem`/`private def` declarations are legitimately private and are covered by FullEnvAudit's `_private.Hist0riaAB.*` name filter (line 92).

  Module                    public thms  VerifyAxioms  Axiom/tactic check                     Soundness notes
  IntRingNorm.lean          45           45 (L9-53)     no sorry/axiom/opaque/set_option/   Grothendieck-pair `Int` ring/order core; `zEvalPoly_zNorm` proved by structural
                                                       native_decide/bv_decide/grind/      induction over ZExpr with zEvalPoly_insertTerm/addPoly/negPoly/mulPoly lemmas;
                                                       Classical.choice in code         `zpoly_eq_of_znorm_eq` rewrites via that soundness lemma — faithful direction
                                                                                       (equal normal forms => equal evaluations). Signs/monomials/coefficients exact.
  NineChaptersQ2.lean       43           43 (L56-98)   clean                             2-adic sqrt(2) irrationality (Nat/Int/QFrac); quotient-free QFrac/QS2 with inverse
                                                                                       via norm; constructive trichotomy; 9.16 (8,15,17->d=6) & universal (a+b-c)(a+b+c)=2ab;
                                                                                       t*=2-sqrt2, r=sqrt2-1, 0<r<t*<1; Descartes-Soddy (n+1)(r+1)^2=2n over Int and QS2;
                                                                                       strict ceiling, n=8 r=1/3, chemistry brackets — all non-vacuous, hypotheses correct.
  PolygonAcceleration.lean  18           18 (L101-118) clean                              Liu Hui doubling/rationalized identities, 1/3 elimination (Int/QFrac), 35/625 vs
                                                                                       36/625; Seki/Aitken Delta^2 cancellation (r!=1) and 1/4 factorization; 16^k=(4^k)^2,
                                                                                       k=27 jump, sharp k=13 vs k=12; al-Tusi cubic invariant/max/discriminant/nonneg-root
                                                                                       impossibility — all genuine universal identities.
  BamanaWalshDuality.lean   16           16 (L121-136) clean                              RM(1,4) injectivity, cardinality 32, weights 1+30x^8+x^16; Post A_1 closure + AND
                                                                                       obstruction; FWHT_16 butterfly=matvec, Parseval 16||v||^2, involution 16v, Boolean
                                                                                       Parseval 256; spectral duality `isAffine <-> exists u, |W|=16` proven both directions;
                                                                                       bent_4 flat |W|=4, non-affinity, d_H in {6,10}; U_64 Kronecker Parseval 64||v||^2.
  HipparchusLaw2b.lean      9            9 (L139-147)  clean                              Schroder s(0..10) w/ s(9)=103049,s(10)=518859; 6-count equivalence; paired Law 2b
                                                                                       Liu Hui isqrt rescue vs Shen Kuo 3^361/52 refusal vs Plutarch OPEN_NON_UNIQUE.
  TOTAL                     131          131           Hist0riaAB.lean + VerifyAxioms.lean + config files contain no forbidden tokens outside doc comments.

Axiom hygiene: `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` `packages: []`; `lakefile.toml` has only `name`/`defaultTargets` + two `[[lean_lib]]` (no `leanOptions`/`moreLeanArgs`/`moreServerArgs`/`lean_exe`). VerifyAxioms.lean has exactly 131 `#print axioms` lines and no other commands. FullEnvAudit script uses `collectAxioms` over ALL `Hist0riaAB.*` + `_private.Hist0riaAB.*` constants (see P1-02 for its enforcement weakness).

======================================================================
PYTHON VERIFIER & DOC AUDIT SUMMARY
======================================================================
PASSED (verified by reading):
 - Pure-exactness: zero floats, zero `float()`, zero true-division `/` (only `//` and `Fraction(a,b)`), zero `math.sqrt`/`round`; `math.isqrt` only. Zero bare `assert` in verifier (uses fail-closed `require(cond,code,detail)`); test suite uses unittest methods.
 - JSON strictness: `parse_strict_json` uses `parse_float=_reject_float`, `parse_constant=_reject_constant`, `object_pairs_hook=_no_dup_pairs`, rejects `\r`; handles NaN/Infinity/-Infinity, 1e999/1e-999, -0.0, duplicate keys, CRLF/lone-CR. `strict_json_eq` uses `type(a) is not type(b)` so bool≠int; `require_strict_int` uses `type(val) is int`. R5 control R5_TAMPER_BOOL_AS_INT pins this.
 - Fail-closed defaults: `.get()` uses (`manifest.get("packages")==[]`, `on_disk.get("payload_sha256")`) are guarded by subsequent `require`; `except` blocks re-raise as GuardError; boolean result fields use `is True`; disk parity (`verify_verdict_file`) re-derives the SHA and requires `strict_json_eq(on_disk, expected)`.
 - `--static-lean` mode does NOT falsely report PASS: `build_verdict(live_lean=False)` short-circuits `kg_lean_live` on `live_lean_executed is True`, forces `overall_pass=*** `status="STATIC_ONLY_LIVE_LEAN_REQUIRED"`, `axiom_verification_mode="static_only"` (confirmed by test_hist0ria_ab.py:449-451). No static-vs-live conflation.
 - R5 negative controls: 12/12 real, exercise the real pipeline functions with pinned error codes (not stubs); test suite covers core tamper branches and `validate_live_lean_outputs` guards.
 - Verdict JSON: all keys present (`schema`, `study_id`, `novelty_tier`, `lean_verification`, `r5_controls`, `payload_sha256`, `overall_pass:true`, `status:"PASS"`, `live_lean_executed:true`, KG5/KG6 true, `gate_verification_scope:"in_script_live_lean_verified"`, `total_constants:675`, `public_constants:505`, `private_constants:170`, `literal_zero_constants:659`, `propext_only_constants:16`, `quot_constants:0`, `choice_leaks:0`, `bad_other_axioms:0`, `literal_zero_axiom_count:131`, `public_theorem_count:131`, `controls_caught:12`) and the report's `8afcc249...` payload SHA is present. Structure is fully consistent with `build_verdict(live_lean=True)`.
 - Docs: STAGE1_REPORT.md theorem counts (45/43/18/16/9=131), kill gates (6/6), core numbers (404 triples, 40 Seki cases, 48 al-Tusi cases, k=13/49152, 512 perturbations, [6,10] distances, s9=103049, s10=518859, residual 2) all match the code/verdict. PR patches' internal Lean references (43/18/16 theorems, named theorems) are accurate. No absolute host paths, usernames, or secrets found (searched `/home/`, `/Users/`, `/root/`, `C:\`, `shahid`, `password`, `api_key`, `PRIVATE KEY`, `secret_token` → 0 matches). SHA256SUMS covers all 16 files except itself.

VERIFIED GAPS (drive the FAIL): P1-01/02/03 above (static-scan coverage, FullEnvAudit enforcement, live stdout parsing). P2-04/05/06 (comment stripper construct handling, hardcoded kill gates, test/subprocess edge cases).

AUDIT LIMITATIONS (honest, per the read-only constraint): I used only `read_file`/`search_files` and could NOT execute Lean/Python or recompute SHA-256. Consequently the runtime claims `lake build RC=0`, `leanchecker --fresh RC=0`, `VerifyAxioms RC=0`, "FullEnvAudit 675/675", "mutation gate 148/148", "3x -I parity", and the literal correctness of the SHA256SUMS digests and the `payload_sha256` value are verified only for INTERNAL CONSISTENCY (verdict↔report↔code structure), not by independent recomputation. External PR line citations, commit OIDs, and `verify_transformed_fits.py` SHA are likewise unverifiable from this study's files. These are not counted as defects.

Bottom line: the Lean formalization itself is sound and complete (131/131 public theorems, non-vacuous, zero forbidden tokens), but the verifier's static-scan coverage, FullEnvAudit enforcement, and live-output parsing contain real enforcement/coverage/parsing gaps (P1) that must be closed before a clean R1 pass; hence FAIL.

session_id: local-1a805faf6fce83cbfc4fb657cf730979cf3d5274cbe9fef91665b3c5f89092ad
````

---

## 5. Next Steps (Before Blinded R2 Re-Audit & Any PR Undrafting)

1. Close `P1-1`, `P1-2`, and `P1-3` (plus `P2-1..4`) in `$HOME/Projects/expedition/studies/hist0ria_ab_fusion/`, adding R5 negative controls / unit tests for: `Hist0riaAB.lean` forbidden-token scan, `#eval` rejection, `[[lean_exe]]` / `tomllib` `lakefile.toml` rejection, `fe_quot > 0` / `fe_zero` mismatch rejection, and duplicate/overwriting `#print axioms` line rejection.
2. Re-run `verify_hist0ria_ab.py --out STAGE1_VERDICT.json --check`, `3x -I -B`, `aletheia mutate --guards require`, `aletheia audit-check`, and `SHA256SUMS` regeneration, then submit for cross-architecture blinded R2 re-audit until **`PASS`** (`P0 = 0`, `P1 = 0`).
