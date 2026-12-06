# Blinded 2-Arch H4 Final Sign-Off Audit Critiques — `EXP-PC-WSC-V1.1` (R4) & `EXP-PC-WSC-SEQ` (R5)

- **Audit ID:** `AUDIT-PCWSC-R4-FINAL-DEC06`
- **Date (UTC):** `2026-12-06T09:46Z`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_r4_audit/snap/` (`27` V1 + `19` SEQ = `46` files incl. `SHA256SUMS`, `chmod -R a-w`, `diff -rq` = `0`, deleted post-verdict)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT_R4_AUDIT.md`: `9,610 B`, `sha256: 1c4596a4f58c73fa70455e895fac5631ad46129be253a54ecc14c486a2ab4522`, `BANNED_HITS: []`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `67.1s`, `6` assistant turns, `52` `file_system.read_file` mentions (`1` denied `file_system.bash`), raw log `236,750 B` (`sha256: 2539cbf800c7c46b1b7d6304b182b4391884b27e539fd7158f03d9f493c630b3`), extracted markdown `6,760 B` (`59` lines, `sha256: 350a2a361b4f2d3a7667a4cfc34c0cb899b2f0645f2e5899fef6de1421f14d0f`), `homing=ORBITING p_fail=0.18 score=+0.65 (1.6ms)`
- **Raw Verdicts:** Study 1 (`pc-wsc-v1/` R4) **`PASS`** (`P0: 0 | P1: 0 | P2: 2`) | Study 2 (`pc-wsc-seq/` R5) **`PASS`** (`P0: 0 | P1: 0 | P2: 3`)

```markdown
## STUDY 1 VERDICT (pc-wsc-v1/): **PASS** — `P0: 0 | P1: 0 | P2: 2`

Closure check table:

| Check | Result | Evidence |
|---|---|---|
| Real-model emits `executed_dense_mode`/`actual_quant_path` on `rho_star_layers` (A8 & A8_dual), `by_bitwidth` arms, `operator_scope` | Confirmed | `pcwsc_real_model.py:766-779` (`format_rho_star_diagnostic_record(..., executed_dense_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH)`), `:844-847` (`arm_entry["executed_mode"]/["actual_quant_path"]`), `:961-962` (`a8_executed_dense_mode`/`a8_actual_quant_path`) |
| Verifier rejects missing/tampered keys fail-closed, zero silent defaults | Confirmed | `pcwsc_verify.py:590-726` (T1), `:728-837` (T2). All `.get()` results compared with `==`/`is` against expected constants — missing key yields `None`, which fails every check (e.g. `:592-596`, `:650-656` `is (diag == exec_m)` identity). Direct indexing `rec["rho_layer_tail50"]` raises on missing key (crash = fail-closed) |
| Ambiguous `selected_branch` rejected on non-actuated diagnostics | Confirmed | `pcwsc_verify.py:630-634`, `:786-790` |
| `diag` recomputed from `rho_layer_tail50 < rho_star`; honest `tier2a_diagnostic_matches_executed_count` | Confirmed | `:639-648`, `:805-814`, returned at `:836` |
| R5 mutants M25/M26/M27 + `EXPECTED_R5_MUTANTS = 27` + divergence test | Confirmed | `test_pcwsc.py:75`, `:749-827` (M25/M26/M27), `:1015-1046` (omit/tamper fail-closed; honest divergence recorded, `matches_executed_count=1`), `:1048-1052` |
| Exact-Q AST lock (floats, `ast.Div`, unsafe `Pow`/`AugAssign`, `%`, float f-string specs, dunders, imports/aliases, attr-call allowlist) | Confirmed | `pcwsc_verify.py:82-104` (allow/ban lists), `:372-460` |
| JSON strictness (dup keys, non-finite, -0.0, underflow, CRLF), `_strict_json_eq` bool/int + signed-zero | Confirmed | `:113-168` |
| Lean static audit (nested-comment/string stripper incl. `s!"..."` interpolation, forbidden tokens, Init-only imports, dup theorems) | Confirmed | `:169-302` |
| Honesty disclosures (STAGE1_PARTIAL_FRAGILE, KG-4=False, A8 cannibalization vs A8_dual, sub_wishart_regularized, R1 vs R2 provenance) | Confirmed | `STAGE1_REPORT.md:5,16,31-34,53`; `PREREG_AMENDMENT_V1_1.md:28-29` |

Findings:
- **P2** `pcwsc_verify.py:640-643` / `:805-808`: verifier recomputes `diag` from `rho_layer_tail50 < rho_star` but does not re-derive `rho_star` from `alpha_lo_cal`/`alpha_hi_cal`; a consistently tampered `rho_star` pair would pass. Compiler-side formula is correct (`pcwsc_compiler.py:230-231`).
- **P2** `pcwsc_verify.py:407-411`: `%` ban only fires when the left operand is a literal `str`/`bytes` Constant (`s = "%f"; s % 1` passes); harmless since `%`-formatting cannot do attribute traversal and all traversal attrs are banned.

## STUDY 2 VERDICT (pc-wsc-seq/): **PASS** — `P0: 0 | P1: 0 | P2: 3`

Closure check table:

| Check | Result | Evidence |
|---|---|---|
| Pass 3 attr-call allowlists (`Q_ORACLE_ALLOWED_ATTR_CALLS` / `Q_EMITTER_ALLOWED_ATTR_CALLS`) | Confirmed | `pcwsc_seq_verify.py:230-247`, enforced `:1530-1536` |
| `format`/`format_map`/`vformat`/`get_field`/`get_value`/`Formatter`/`Template` bans; string `%` and float f-string spec bans | Confirmed | `:154-172` (`Q_BANNED_BUILTINS`/`Q_BANNED_ATTRS`), `:1303-1317` |
| Test coverage `bad_cases=57` + `good_cases=4`, both profiles | Confirmed | `test_pcwsc_seq.py:777-861` |
| Strict JSON (`load_strict_json`, `_parse_float_strict` underflow/-0.0/non-finite, `_strict_json_eq` type-exact, payload sha) | Confirmed | `pcwsc_seq_verify.py:440-512` |
| Lean cleaner + `BANNED_LEAN_DIRECTIVES` (incl. `sorry`, `native_decide`, `set_option`, `simp`, `omega`...) | Confirmed | `:73-122`, `:513+` (`clean_lean_source` rejects Unicode Cf/bidi) |
| Honest verdict (`PARTIAL/FRAGILE`, `KG-SEQ-REAL-ID=False`, `KG-SEQ-REAL-OOD-NO-OVERFIT=False`, `KG-CERT-REAL=False`, `OVERFIT_OBSTRUCTION` disclosed) | Confirmed | `STAGE1_REPORT.md:8-21,55-60` |

Adversarial AST probe matrix (all tested against `audit_pure_q_ast` L1168-1597):

| Escape vector | Result | Line evidence |
|---|---|---|
| `"{0.__globals__}".format(fn)`, `format_map`, `str.format`, bare `.format` attr | BLOCKED | attr `format` in `Q_BANNED_ATTRS` (`:170`) + Pass 3 call allowlist `:1530` |
| f-string `f"{fn.__globals__}"` / dynamic `format_spec` `f"{1:{spec}}"` | attr BLOCKED (`:1389-1394` dunder ban); dynamic spec passes spec-text check — P2, display-only, no float values can exist (float consts banned `:1322`) |
| non-Constant `%` (`s="%f"; s%1`, `b"%s"%b"x"`) | BYPASSES the Mod check (`:1310-1313` requires Constant left) — P2; `%` cannot traverse attributes, all dunder/traversal attrs banned |
| `ast.Pow` / `AugAssign` (`2**-1`, `Fraction**k`, `**=`, `%=`) | BLOCKED | `:1287-1302` (non-neg int const exponent, Fraction-call base ban, AugAssign Div/Pow ban) |
| `ast.Lambda`, `ast.Raise`, `del`, `global`/`nonlocal`, `NamedExpr` | No capability gain (all names/attrs still banned); NamedExpr target shadow-checked `:1560-1562` |
| nested `ast.Attribute` / non-Name receivers (`x.a.b`, `f().attr`) | BLOCKED | `AST_NESTED_ATTR` `:1449-1457`, `:1495-1505` |
| Path in tuple/dict (`p=(Path('.'),); p[0].stat()`) | stat BLOCKED by Pass 3 call allowlist (`:1530`); `read_text` allowed by design (`Q_PATH_ALLOWED_INSTANCE_ATTRS` `:225-229`); `Path.home().parent` handled by `_is_path_expr` recursive parent (`:1115-1117`) |
| `subprocess.run` (`**{'shell':True}`, `*args`, `executable=`, 9 positional args) | BLOCKED `AST_SHELL_EXEC` `:1545-1557`; argv[0] contents not validated — P2, inherent to emitter needing `lake`/`lean` |
| `json.loads` hook tampering (`parse_float=int`, `parse_int=`, `**kw`) | BLOCKED `AST_FLOAT_JSON_LOADS`/`AST_CALL_UNPACK` `:1152-1166`, `:1538-1543`, `:1573-1581` |
| `os.environ.get` non-get use, module rebinding, alias shadowing, dup defs across control flow | BLOCKED | `:1416-1428`, Store-context rebinding `:1352-1354`, `_check_dup_defs_in_block` `:966-1025` |

## COVERAGE

- `pc-wsc-v1/STAGE1_REPORT.md` (full), `PREREG_AMENDMENT_V1_1.md` (full), `ISSUE_PCWSC_V1.md` (full)
- `pc-wsc-v1/pcwsc_verify.py`: L1-180, L169-308, L340-374, L372-491, L580-589, L588-727, L720-729, L728-857, L858-947
- `pc-wsc-v1/pcwsc_real_model.py`: L755-874, L940-979
- `pc-wsc-v1/test_pcwsc.py`: L70-89, L735-829, L1010-1055
- `pc-wsc-v1/pcwsc_compiler.py`: L212-273
- `pc-wsc-seq/STAGE1_REPORT.md` (full)
- `pc-wsc-seq/pcwsc_seq_verify.py`: L73-127, L124-288, L440-519, L948-1167, L1168-1387, L1388-1607
- `pc-wsc-seq/test_pcwsc_seq.py`: L777-864
- Large data JSONs (`tier1_results.json`, `pcwsc_seq_synthetic_results.json`, `smollm2_360m_manifest.json`, `tier2a_smollm2_results.json`, `STAGE1_VERDICT.json`) intentionally not bulk-read per instructions.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `170.6s`, raw output `14,418 B` (`154` lines, `sha256: 37cabc97e8972bb26bcf61d53e4fcb83ab6e06918e171c3e0d533c9098744e0e`), `homing=ORBITING p_fail=0.21 score=+0.58 (1.3ms)`
- **Raw Verdicts:** Study 1 (`pc-wsc-v1/` R4) **`FIX_REQUIRED`** (`P0: 0 | P1: 1 | P2: 5`) | Study 2 (`pc-wsc-seq/` R5) **`PASS`** (`P0: 0 | P1: 0 | P2: 6`)

```markdown
## STUDY 1 VERDICT (pc-wsc-v1/)

**FIX_REQUIRED — P0: 0 | P1: 1 | P2: 5**

Gates audited statically (no execution: read-only constraint). Live-Lean and test claims are assessed from the verifier's own fail-closed logic and the pinned artifacts, not re-run.

```
Check                                                        Result   Evidence
1  rho* emission keys (A8/A8_dual, per-arm, operator_scope)   PASS     real_model.py:767-779, 844-846, 953-961
2  T2 rho* schema fail-closed (6 required keys, no silent    PASS     verify.py:760-831
   fallback; selected_branch banned; diag recomputed)
3  T1 rho* decisions + actuated sweep (exec==selected,       PASS     verify.py:598-726
   beats rejected on X_test, KG-1 sweep bits)
4  honest tier2a_diagnostic_matches_executed_count           PASS     verify.py:773, 836-837, 853
5  rho* schema edge cases (alpha/re-derivation/type/.get)    PARTIAL  P2-1..P2-3
6  R5-M25/M26/M27 + EXPECTED_R5_MUTANTS==27                  PASS     test_pcwsc.py:75, 750-826, 1015-1051
7  Exact-Q AST lock (format/Mod/Pow/dunder/import/aliases)   PARTIAL  P1-1
8  JSON strictness (dup keys, CRLF, inf/underflow/-0.0)      PASS     verify.py:107-166
9  Lean static + hygiene (nested comments, interp strings)   PASS*    verify.py:169-300, 315-347 (*P2-5)
10 Scientific honesty / verdict derivation                   PASS*    report 1-60; verify.py:1043-1170 (*P2-4)
```

### P1-1 — `audit_pure_q_oracle_ast` does not enforce "zero floats": `json.loads` is an unguarded float source

Trace (verify.py:380-450):
- `import json` is allowed (`_ORACLE_ALLOWED_IMPORTS`, L82; L415-419).
- `json.loads` is an allowed attribute (not in `_ORACLE_BANNED_ATTRS`, L96-99; L431-441) **and** `"loads"` is explicitly in `_ORACLE_ALLOWED_ATTR_CALLS` (L100-104; enforced L444-450).
- No `parse_float` hook requirement exists anywhere in this audit (contrast Study 2's `_is_allowed_json_loads_call`).

PoC (append to `pcwsc_oracle.py`, passes every check, returns a Python `float` at import time):
```python
import json
X = json.loads("1.5")     # -> 1.5 (float), no float literal, no ast.Div, no banned name
```
This contradicts the claim "AST-verified zero floats" (verify.py:373; STAGE1_REPORT.md:46,1541) and makes `oracle_zero_floats_ast_ok=True` (verify.py:498) conditional rather than proven. The shipped oracle is clean and SHA-pinned, so no current numeric result is falsified — hence P1, not P0. Fix: require `parse_float=` an exact-rational callable (as Study 2 does) or ban `json.loads` in the oracle profile.

### P2-1 — `rho_star` is never re-derived; `alpha_lo_cal`/`alpha_hi_cal` are not schema-required
`compute_rho_star_decision` defines `rho_star=(alpha_lo-alpha_hi)/(1-alpha_lo)` (compiler.py:229-231), but the verifier only recomputes the branch from the two stored floats (`verify.py:631-643`, `812-816`) and `_req_t2_keys` (verify.py:774-781) omits both alphas; T1 records never read them (L623-662).

PoC: delete `alpha_lo_cal` and `alpha_hi_cal` from any T2 `rho_star_layers[*].A8|A8_dual` record → still passes (they are never referenced). Likewise any self-consistent `{rho_star, rho_layer_tail50, diagnostic_rho_star_recommendation}` tuple is accepted, so the report's "16/16 full_quant_feistel" diagnostic is artifact-asserted, not recomputable. Headline verdict is unaffected because `executed_dense_mode`/`actual_quant_path` are independently pinned (L822-826).

### P2-2 — numeric fields accept `bool`/strings, including `"nan"`
All comparisons coerce with `float(...)` (`verify.py:641`, `683`, `814`). JSON *strings* bypass `_parse_float_strict` (which only sees JSON number tokens, L128-137).
PoC record: `{"rho_star":"0.5","rho_layer_tail50":"nan","diagnostic_rho_star_recommendation":"full_quant_feistel","executed_dense_mode":"full_quant_feistel","actual_quant_path":"had163_actgram_ef_feistel_dense","diagnostic_matches_executed":true}` → `float("nan") < 0.5` is False → `exp_diag` is dense → passes with a non-numeric metric. `True` likewise coerces to `1.0` (bool/int confusion). Fix: `require_exact_float`-style type gate before coercion.

### P2-3 — residual `.get()` in the synthetic section (claim was "ZERO")
`verify.py:590` (`t1.get("operator_scope", {})`), `599` (`per_seed` default `[]`), `607` (`arms`/arm default `{}`), `615` (`rho_star_decisions` default `[]`). Each fails closed in practice (`None`/`[]` → `require_ok` fails, or `KeyError` aborts), so this is a lint/consistency defect, not a bypass. The real-model half is fully explicit (`in` checks, L734-802).

### P2-4 — report attribution error in an honesty-critical sentence
STAGE1_REPORT.md:17 (rendered at verify.py:1512) says: "T2a 2-bit collapsed `A4` artifact (`+0.0816` tracking `A3=+0.0651` vs `A4=+0.2784`)". The `+0.0816` is **A8_dual's** gain (table L54), not A4's; as written it implies A4's gain is 0.0816 while A4 is 0.2784. Also `h1_v1_1_strict_all` (verify.py:1101-1115) omits the cosine/sqnr/`A4_feistel` axes the H1_V1_1 prose (L1512) headlines (they are only used in the PARTIAL branch, L1118-1127). Verdict is `PARTIAL_FRAGILE`, so no overclaim — but the sentence should be corrected.

### P2-5 — `sorryAx` escapes the static Lean token scan
`_FORBIDDEN_LEAN_TOKENS` uses `\bsorry\b` (verify.py:280-285); `sorryAx` does not match. Live `#print axioms` + `stderr == ""` (L338-347) does catch it, and static mode is separately labelled `STATIC_UNCHECKED` (L1617-1624), so this is defense-in-depth only.

### Honesty check (Study 1) — PASS
`STAGE1_PARTIAL_FRAGILE` (report L4 / verdict logic L1161-1170), `KG-4=False` at 2b and 3b (L28, L995-1005, L1210-1212), A8 target-cannibalization vs A8_dual (L16-17, amendment §2-3), `sub_wishart_regularized` Tier-2a regime (L40, real_model L959), R1 pre-fix vs R2 re-run provenance (L42; verify.py:1231-1255), RSS<2.5 GiB (L10, L899-903) are all disclosed and consistent with the derivation. Cert counts (24/24, 16/16, 42 theorems) are re-verified exact-Q (`_reverify_cert_list`, L505-514) and manifest↔Lean byte parity is enforced (L1567-1577).

---

## STUDY 2 VERDICT (pc-wsc-seq/)

**PASS — P0: 0 | P1: 0 | P2: 6**

```
Check                                                        Result   Evidence
1  Oracle/emitter AST allowlists + Pass-3 attr-call gate      PASS     seq_verify.py:229-261, 1530-1539
2  format/format_map/vformat/get_field/Formatter/Template     PASS     seq_verify.py:150-179, 1390-1396
3  String % / float f-string spec bans                        PARTIAL  P2-1, P2-2
4  json.loads exact parse_float/reject hooks, no **kw        PASS     1141-1167, 1541-1551
5  Path stat/metadata ban; sys.path/os.environ mutation ban  PASS     167-179, 1410-1443, 1518-1523
6  Duplicate-def / shadow / alias-rebind recursion            PASS     961-1012, 1321-1331
7  test bad_cases(57)/good_cases(4) + oracle/emitter clean    PASS     test_pcwsc_seq.py:781-860, 296-300
8  Strict JSON, payload digests, exact JSON↔Lean parity      PASS     453-506, 1849-1969
9  Lean cleaner + static token/import/signature manifests     PASS*    513-709, 741-824 (*P2-6)
10 Verdict/report parity; static mode never claims PASS       PASS     2188-2217, 2459-2496
11 Scientific honesty (PARTIAL/FRAGILE, KG-* False)          PASS*    report 1-63; verdict 2202-2260 (*P2-5)
```

### Adversarial AST probe matrix (profile noted; "BYPASSED" = every pass traced, no check fires)

```
Vector                                                     Result    Line evidence
str.format / .format_map on string receiver               BLOCKED   1391-1396 (Q_BANNED_ATTRS 166)
str.format("...", fn) / F = str.format                     BLOCKED   1391-1396, tests 829-833
string.Formatter / Template / `format(...)` builtin        BLOCKED   150-156, 1226, 1328-1329
`%` with Constant str/bytes left                           BLOCKED   1303-1305
`%` with Name-held format string  ("%f" % x)               BYPASSED  1303-1305  -> P2-2 (string out only)
f-string static float spec f"{x:.2f}"                      BLOCKED   1307-1316
f-string DYNAMIC spec f"{x:{spec}}"  (spec=".2f")          BYPASSED  1307-1316  -> P2-1 (string out only)
f"{x!r}" / JoinedStr expression calls                      ALLOWED   child nodes still walked (1145-1167 N/A)
ast.Div, `/=` , `**=`                                      BLOCKED   1284, 1286-1287
Pow negative/float/bool exponent, Fraction base            BLOCKED   1289-1301
float/complex literals; float()/pow()/getattr/eval         BLOCKED   1318-1319, 1328-1329
json.loads w/o exact hooks; alias `ld`; **kw; parse_int    BLOCKED   1541-1551, 1141-1167, tests 765-766,807-809
subprocess.run shell=True / executable= / *args / 9 args   BLOCKED   1552-1567, tests 767,803-806
subprocess.run(["/bin/sh","-c","id"])                      BYPASSED  1552-1567  -> P2-3 (argv[0] unchecked)
nested non-module attr x.a.b / x.a.b.c                     BLOCKED   1506-1517
module alias `j = json`; `import json as j` bare use       BLOCKED   1332-1339, tests 754-755
dunder __globals__/__class__/__mro__/__dict__              BLOCKED   1391-1396
sys.modules.* ; sys.path mutation; os.environ mutation     BLOCKED   1410-1443, tests 756,761-764
Path.stat/lstat/exists/getmtime, os.stat                   BLOCKED   167-179, 1518-1523, tests 813-822
Path reached via function return/tuple/subscript           BYPASSES _is_path_expr, but read_/write_ already
                                                           allowed for any receiver -> no capability gain (1092-1106, 1518-1523) -> P2-4
rebinding imports (Name Store / arg / def / NamedExpr)     BLOCKED   1321-1331, 1525-1527
duplicate defs across If/For/Try/Match                     BLOCKED   961-1012
TypeAlias / Raise / Lambda / global / nonlocal / del       ALLOWED   no capability; import Store/Del rebinds still hit 1330-1339
global/module W^X: sys.modules, importlib, shutil, pickle   BLOCKED   125-132, 266-275
```

I found **no path that creates a float or true division in the oracle profile**; the two formatting bypasses produce strings only, and `json.loads` in the oracle profile is rejected outright (1541-1546).

### Findings

**P2-1 — dynamic `format_spec` defeats the float-format ban** (seq_verify.py:1307-1316). `spec_text` is built only from `ast.Constant` leaves; a `JoinedStr` spec whose value is a `FormattedValue` yields `""`. PoC (oracle profile, passes):
```python
def f(x, spec):
    return f"{x:{spec}}"      # f(1, ".2f") -> "1.00"
```
No `ast.Call`, so Pass 3 never sees an implicit `format()`. Output is a string, so exact-Q arithmetic is intact — P2.

**P2-2 — `%` ban only covers `Constant` left operands** (1303-1305). PoC: `S = "%f"` then `def f(x): return S % x` → passes; emits float-formatted text without a float object.

**P2-3 — `subprocess.run` has no `argv[0]`/executable allowlist** (1552-1567). The gate enforces one positional arg, no `*`/`**`, and no `shell`/`executable`/positional-overflow, but `subprocess.run(["/bin/sh","-c","id"])` passes — i.e. `AST_SHELL_EXEC` is syntactic, not semantic. Since the emitter legitimately executes `lake`/`leanchecker`, arbitrary argv is inherent; P2.

**P2-4 — Path-receiver tracking is not enforcement** (1092-1106). `p = mk()` where `mk` returns `Path(".")` leaves `p` untracked, so `p.read_text()` skips the Path allowlist — but `read_text`/`write_text` are in `Q_EMITTER_ALLOWED_ATTR_CALLS` for any receiver (240-249), so no privilege is gained; the Path branch is only defense-in-depth.

**P2-5 — report asserts two bit-level facts the verifier does not check.** STAGE1_REPORT.md:29 and renderer L2411 assert "`S2 == S3 == S4`, `effective_bpw = 39/16` (2.4375), `0` uncounted bits"; KG-BPW only checks real-model `s2_total_bits == s3_total_bits` + effective-bpw equality + `s1 <= s2` (2141-2146, 2169-2171) and synthetic `total_bits_per_arm > 0`. `"0 uncounted metadata bits"` (L2396) and the synthetic `39/16` are hardcoded renderer literals, not derived values; several seed-count strings (L2401-2402) are also literals (those are gate-constrained, so a violation would force `HARD_FAIL_INTEGRITY` rather than a false PASS). Fix: derive these from `by_depth[*].total_bits_per_arm`/per-arm budgets and assert synthetic arm-bit equality.

**P2-6 — `sorryAx` escapes `BANNED_LEAN_DIRECTIVES`** ("sorry" with identifier boundaries, L757-759). Live `#print axioms` + `disallowed_axioms == 0` (2177-2186) catches it; `--static-lean` cannot claim PASS (2207-2217, 2467-2468), so static-only remains honestly labelled.

### Honesty check (Study 2) — PASS
Report states `PARTIAL/FRAGILE` (L4), `KG-SEQ-REAL-ID=False` (S3 PPL/KL worse; drift slightly better — all three required by 2188-2193), `KG-SEQ-REAL-OOD-NO-OVERFIT=False` (S2 25.26 vs S3 39.69), `KG-CERT-REAL=False` (8/24), `KG-CERT=False`, and `OVERFIT_OBSTRUCTION` + `N_cal=738<K=2560` rationale (L51-56). All match the derivation in 2147-2260. Negative controls (`S1`, `S3_overfit`) are machine-rejected by the a-priori gate (2157-2165, 2345), and no eval back-fitting is asserted (`cert_derivation_mode` enforced at 1682-1683).

---

## COVERAGE

Study 1 (pc-wsc-v1/):
- STAGE1_REPORT.md 1-60 (full); PREREG_AMENDMENT_V1_1.md 1-63 (full); SHA256SUMS 1-26 (full)
- pcwsc_verify.py 40-179, 160-309, 305-364, 360-499, 500-619, 580-729, 728-862, 858-1017, 1018-1207, 1208-1357, 1469-1563, 1558-1687
- pcwsc_real_model.py 755-844, 800-869, 945-984
- pcwsc_compiler.py 205-279
- pcwsc_oracle.py 1-200, 200-399, 400-575 (full)
- test_pcwsc.py 60-139, 140-209, 500-559, 730-849, 1000-1055
- lean/VerifyAxioms.lean 1-234 (full); c11/pcwsc_kernel.c 1-120

Study 2 (pc-wsc-seq/):
- STAGE1_REPORT.md 1-63 (full)
- pcwsc_seq_verify.py 73-287, 440-619, 513-712, 713-862, 948-1167, 1168-1387, 1388-1602, 1603-1782, 1827-1971, 1972-2181, 2182-2356, 2357-2502
- test_pcwsc_seq.py 241-355, 748-862

Not read (deliberately, per size/scope): `tier1_results.json`, `tier2a_smollm2_results.json`, `smollm2_360m_manifest.json`, `pcwsc_seq_synthetic_results.json`, `pcwsc_seq_real_results.json`, `STAGE1_VERDICT.json` (both), `PCWSCCompositionCert.lean`, `PCWSCSeqDepthCert.lean`, both emitted certs, `pcwsc_lab.py`, `pcwsc_seq_lab.py`, `pcwsc_seq_real.py`, `pcwsc_seq_oracle.py`, `pcwsc_cert_emitter.py`, `pcwsc_seq_cert_emitter.py`, `c11/pcwsc_kernel.c` 121-310. Nothing was executed; no hashes were recomputed.

session_id: local-9b66ffe0b970184eb4191b505e46798996095bcc51a1e49cd6fba3a4d98910c0
```
