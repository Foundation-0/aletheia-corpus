# Blinded 2-Arch H4 R5 Sign-Off Audit Critiques — `EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`)

- **Audit ID:** `AUDIT-PCWSC-V1-R5-DEC06`
- **Date (UTC):** `2026-12-06T10:31Z`
- **Target:** `$HOME/Projects/expedition/studies/pc-wsc-v1/` (`27` files, `26/26` `SHA256SUMS` `OK` `sha256: 13c52439daf63d6f0055e455cb2091e23079b239732806da42c7cceeb8fc1728`, `diff -rq` = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v1_r5_audit/snap/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT_PCWSC_V1_R5_AUDIT.md`: `6315 B`, `sha256: 6b814d244e9634802e07c67fb9b4093ee56e9c3300542022c54de1859689f035`, `BANNED_HITS: []`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `70.9s`, `7` assistant turns, `74` `read_file` mentions (`0` `file_system.bash`), raw log `464,739 B` (`sha256: 6c8ce7d814df060fc70e716129f15cd7e627520ae05ab9f1647f02010985b569`), extracted markdown `6,070 B` (`53` lines, `sha256: 5c4bb703c576d58f6fe3a7bbf6198b26064d653507289adb855f4b53f05f6fa6`), `homing=CONVERGING p_fail=0.13 score=+0.75 (0.4ms)`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 0`)

```markdown
All source files inspected. Compiling the final audit.

## VERDICT: **PASS** — `P0: 0 | P1: 0 | P2: 0`

## CLOSURE & INVARIANT CHECK TABLE

| Check | Result | Evidence |
|---|---|---|
| Oracle zero-float / zero-`ast.Div` AST audit passes on unmodified `pcwsc_oracle.py` | Holds | `pcwsc_verify.py:616-962`; oracle imports only `hashlib/json/math/fractions/typing` (`pcwsc_oracle.py:18-23`); guarded `json.loads` with `_parse_exact_q_decimal` + rejecting `parse_constant` (L108-123); `json.dumps(allow_nan=False)` (L126-133); no float literals, no `/` operator |
| Strict JSON fail-closed (dup keys, `-0.0`, underflow/overflow, NaN/Inf, CR) | Holds | `pcwsc_verify.py:128-193`; mutant proofs R5-M09/M10/M11 (`test_pcwsc.py:576-590`) |
| `_strict_json_eq` bool-vs-int and `-0.0` vs `+0.0` | Holds | `pcwsc_verify.py:127-143` (`type(a) is not type(b)`, `copysign` check) |
| KG-1 recomputed from raw bit fields, zero trusted booleans | Holds | `pcwsc_verify.py:975-1078`; A5 64-bit seed counted, A8==A8_dual<A5 enforced |
| `executed_dense_mode`/`rho_star_layers` consistency (diagnostic vs actuated) | Holds | `pcwsc_verify.py:1080-1315`; T1 24/24 diagnostic prune, T2a 16/16 full_quant matching executed mode; sweep requires both branches actuated |
| KG-4=False honestly reported; H1 falsified; H1_V1_1=PARTIAL_FRAGILE; H3 A7 boundary; T2a 2-bit A4 collapse | Holds | `pcwsc_verify.py:1478-1610`; `STAGE1_REPORT.md:16-31` matches `render_stage1_report` (`pcwsc_verify.py:1753-1976`) line-for-line in structure and values (A8_dual=+0.0816 vs A4=+0.2784; A4 PPL=179.754) |
| `--static-lean` never marks KG-5 PASS; refuses emit | Holds | `pcwsc_verify.py:1549-1552` (`STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN`), L2130 (`STATIC_EMIT_FORBIDDEN`) |
| R5-M28 regression (32 JSON/AST escape vectors) + 28/28 mutants | Holds | `test_pcwsc.py:829-895`, `test_r5_m28` L1135-1191, count check L897-902 (`EXPECTED_R5_MUTANTS=28` L66) |
| Lean static audit: comment/string stripper, forbidden tokens, Init-only imports, VerifyAxioms set == library set, packages=[], pinned toolchain | Holds | `pcwsc_verify.py:195-320`; `lean/VerifyAxioms.lean` (233 `#print axioms` = 233 library theorems); `lean/lake-manifest.json`; `lean/lean-toolchain` |
| Emitter strict manifest parse + exact-Q float cross-check + byte parity | Holds | `pcwsc_cert_emitter.py:48-72, 355-395`; `verify_emitted_cert_matches_manifest` `pcwsc_verify.py:1978-1988` |
| C11 kernel safety/exactness | Holds | `c11/pcwsc_kernel.c:1-310`: bounds-checked dims, exhaustive 2^16 Feistel roundtrip, SWAR-vs-scalar 256-byte check, BF16 128-exact/129-break, fail-closed exit codes |
| Lean theorem semantic soundness (cannibalization, dual-gram, rho*, cert checker) | Holds | `lean/PCWSCCompositionCert.lean:2100-2300` (dual_gram_blocks_target_cannibalization, joint_nullspace_zero_loss, witness = 0 vs 144), L2300-2500 (rho* iff/tie/witnesses), L2500-2700 (layerCertCheck_sound + R5 fault-rejection theorems) |

## ADVERSARIAL AST PROBE MATRIX (`audit_pure_q_oracle_ast`, `pcwsc_verify.py:616-962`)

| Escape vector | Status | Citation |
|---|---|---|
| `json.loads/load/JSONDecoder` unguarded | BLOCKED | L560-613, L887-893; R5-M28 cases `test_pcwsc.py:830-856` |
| `from json import loads` / alias / `import json.decoder` / star import | BLOCKED | L654-668 |
| bare ref `f = json.loads`, `j = json; j.loads` | BLOCKED | L738-750 (`ORACLE_MODULE_ALIAS`) |
| `parse_int`/`cls`/`object_hook`/`*args`/`**kwargs` in loads/dumps | BLOCKED | L566-577, L910-914 |
| hook shadowing via Assign/AnnAssign/NamedExpr/args/ExceptHandler/MatchAs/MatchStar/MatchMapping/nested def/decorator | BLOCKED | L670-750; R5-M28 L869-888 |
| `str.format`/`format_map`/`format()`/`Formatter`/`Template`/`%` (literal & non-literal)/dynamic f-string `format_spec`/float specifiers | BLOCKED | L775-795, L840-843; R5-M27 `test_pcwsc.py:814-827` |
| `ast.Div`, `/=`, `**=`, `%` aug-assign | BLOCKED | L755-761 |
| `Fraction ** k`, negative/bool/non-int exponent, `pow(...)` | BLOCKED (banned name `pow`; Pow restricted to non-neg int const on non-Fraction base) | L109, L752-754, L762-774; R5-M28 L878 |
| `Fraction.from_float/from_decimal`, `Fraction("1.5")` attr path | BLOCKED | L115-120 banned attrs; `fractions` module attrs limited to `Fraction` L100-103 |
| nested `x.a.b`, dunder attrs, `type()` 3-arg, `super()` misuse, `.throw()` off GeneratorExp, local imports, `AST_DUP_DEF` across control flow | BLOCKED | L796-838, L904-909, L407-466 |
| float/complex literal constants | BLOCKED | L627-631 |

## FINDINGS

- **P0:** none.
- **P1:** none.
- **P2:** none. (Defense-in-depth notes with zero exploit impact: static-lean mode correctly degrades KG-5/H4 to `STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN` rather than failing open; verifier-side `float()` use is confined to non-oracle code and guarded by `_parse_float_strict`.)

## COVERAGE

- `STAGE1_REPORT.md` (1-60), `PREREG_AMENDMENT_V1_1.md` (1-63), `PREREG_PCWSC_V1.md` (1-144), `ISSUE_PCWSC_V1.md` (1-49), `SHA256SUMS` (1-26), `prereg_amendment_v1_1.json` (1-75), `prereg_pcwsc_v1.json` (1-289) — full
- `pcwsc_verify.py` (1-2145) — full, all slices
- `pcwsc_oracle.py` (1-575) — full
- `test_pcwsc.py` L1-100, L499-619, L780-929, L1130-1191
- `pcwsc_cert_emitter.py` (1-524), `pcwsc_cli.py` (1-67), `pcwsc_real_model.py` L740-1050, `pcwsc_lab.py` L1-120, `pcwsc_compiler.py` L400-520
- `c11/pcwsc_kernel.c` (1-310) — full; `lean/VerifyAxioms.lean` (1-234), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — full
- `lean/PCWSCCompositionCert.lean` L1-120, L1290-1490, L2100-2300, L2500-2700 (spot-checks incl. all V1.1 dual-gram/cannibalization/cert theorems); `artifacts/smollm2_360m_cert.lean` L1-220, L900-1082 — full tail incl. 32-cert list + `smollm2_360m_all_layers_certified`
- Giant serialized JSONs (`tier1_results.json`, `tier2a_smollm2_results.json`, `smollm2_360m_manifest.json`, `STAGE1_VERDICT.json`) intentionally not bulk-read per scope; their integrity is instead enforced by the verifier's own payload-SHA re-derivation and byte-parity checks audited above.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `255.4s`, raw log `15,517 B` (`sha256: 0b5545669564f8e8268779d5336e1843043e39ac4dcb6e5a8b8c21dbe62d5973`), extracted markdown `15,433 B` (`131` lines, `sha256: f28b0e8857db2af72d8c6d25ac855414b6d8f7655b1df6803794dbe578569a99`), `homing=ORBITING p_fail=0.20 score=+0.61 (0.3ms)`
- **Raw Verdict:** **`FIX_REQUIRED`** (`P0: 0 | P1: 1 | P2: 8`)

```markdown
## VERDICT

**`FIX_REQUIRED` — `P0: 0 | P1: 1 | P2: 8`**

All substantive science survives adversarial inspection: the exact‑Q oracle is genuinely float‑free, the Pure‑Init Lean library and the 32‑certificate emitted proof are real (kernel‑checked `rfl` reductions over an executable checker with a proven soundness theorem), the C11 kernel is exact and UB‑clean, and every falsification (`H1`, `KG-4=False`, `H1_V1_1=PARTIAL_FRAGILE`, `H3` A7 boundary, T2a 2‑bit `A4` collapse, `A8_dual=+0.0816 < A4=+0.2784`) is reported honestly and is *consistent with the code that produced it*. The single P1 is a **fail‑open in the KG‑6 oracle‑AST gate** (not a result defect). Eight P2s are defense‑in‑depth / reporting‑derivation nits.

---

## CLOSURE & INVARIANT CHECK TABLE

| # | Invariant / Claim | Independent finding | Evidence |
|---|---|---|---|
| 1 | Oracle zero‑float / zero‑`/` / strict JSON | Holds — all arithmetic is `int`/`Fraction`; no `ast.Div`, no float/complex literal, no float‑producing call reachable | `pcwsc_oracle.py:140-198,272-290`; `pcwsc_verify.py:676-908` |
| 2 | `_parse_exact_q_decimal` rejects `1e999`, `1e-999`, `-0.0` | Holds (exp bound ±308 + zero/underflow/neg‑zero guards) | `pcwsc_oracle.py:79-98` |
| 3 | Verifier JSON strictness (dup keys, non‑finite, `-0.0`, underflow) | Holds; bool≠int and `-0.0≠+0.0` enforced | `pcwsc_verify.py:128-187`; test `test_pcwsc.py:1067-1074` |
| 4 | `KG-1` zero uncounted bits / `A5=64b` seed / `A8==A8_dual<=nom<A5` | Re‑derived from raw fields, not from precomputed booleans; `eff<=nom` is *exact equality* when `ex=0` (correct, tautological by construction) | `pcwsc_verify.py:975-1043`; `pcwsc_compiler.py:144-176` |
| 5 | `KG-2` vs A4 (and strict vs A4+A7) | Derived correctly; strict variant `False` and disclosed | `pcwsc_verify.py:1420-1433,1601-1609`; report:26 |
| 6 | `KG-3` vs A4_rtn; `A8` vs A4_feistel=`False` | Correctly separated; `False` branch printed | `pcwsc_verify.py:1435-1451,1589-1599`; report:27 |
| 7 | `KG-4` at 2b **and** 3b | Evaluated at both bitwidths → `False`,`False` → `False`; disclosed | `pcwsc_verify.py:1453-1463,1668-1670`; report:28 |
| 8 | `KG-5` (Lean `[]` + 100% coverage + median slack ≤3) | Gated on live‑Lean info **and** on re‑verified exact‑Q slacks; `--static-lean` cannot pass it | `pcwsc_verify.py:1465-1487` |
| 9 | `KG-6` (hygiene + RSS + 28/28 R5) | Mutants genuinely executed in‑process; RSS gated; **oracle audit path fail‑open → P1** | `pcwsc_verify.py:1489-1499,2019-2022,911-960` |
| 10 | `A8` executes `full_quant_feistel` on 12/12 seeds & 8/8 T2a layers | Enforced per‑seed and per‑layer, incl. `operator_scope` and `per_seed[*].arms` | `pcwsc_verify.py:1046-1313` |
| 11 | `rho*` diagnostic ≠ actuation, honestly separated; sweep actuates both branches | Enforced (`selected_branch` forbidden on non‑actuated rows; `act_prune>0 and act_full>0`) | `pcwsc_verify.py:1084-1116,1180-1184` |
| 12 | 48/48 T1 + 32/32 T2a certs exact‑Q re‑verified | Every cert re‑run through `verify_layer_cert_exact`; empty list fails closed | `pcwsc_verify.py:963-972,1363-1389` |
| 13 | Manifest `emp_drift_f` ↔ `per_layer_benign_mse` | Cross‑checked 1e‑9 rel, per arm per bitwidth, with layer‑order check | `pcwsc_verify.py:1391-1407`; `pcwsc_real_model.py:601-606` |
| 14 | A‑priori cert has **no** `x_eval` parameter | Structural (signature) + reuse of `cal_eig_cache` from fit only | `pcwsc_compiler.py:893-922`; test `1076-1080` |
| 15 | Band bounds are true ceilings and sum exactly to `cert_bound_num` | Verified by hand on certified data (L11 k_proj 3b: Σbb = 20,345,571,669 = certBoundNum; Young/ceil slack = 15 units) | `artifacts/smollm2_360m_cert.lean:915-937`; `pcwsc_compiler.py:982-1022` |
| 16 | Lean library: 233 theorems, literal `[]`, no `sorry`/axiom/`Classical`/`decide` | 233 `#print axioms` lines; exact set equality to regex theorem set; no duplicate theorems | `lean/VerifyAxioms.lean:2-234`; `pcwsc_verify.py:308-343` |
| 17 | Lean semantics are substantive, not vacuous | Nullspace invariance, DI‑2 decomposition/Schur, spectral+Young band bound, cannibalization/dual‑gram, `layerCertCheck_sound` all real | `lean/PCWSCCompositionCert.lean:1278-1325,1793-1918,2013-2167,2466-2628` |
| 18 | Emitted cert = deterministic re‑emission (byte parity) | Re‑emitted in tempdir and byte‑compared; emitter re‑validates every cert exact‑Q + `bound_holds` | `pcwsc_verify.py:2025-2035`; `pcwsc_cert_emitter.py:326-414` |
| 19 | C11 exactness / safety | `memcpy` type‑punning, unsigned-only shifts, `(sw>>8k)&0xFF == scalar` for all 256 bytes, `max_bw==109`, `128→128`, `129→130`, `H·Hᵀ=16I` both sides | `c11/pcwsc_kernel.c:42-108,174-242` |
| 20 | Report ↔ verdict ↔ prereg parity | Numbers cross‑check (9/4 vs 73/32; 29/16 vs 9/4; 0.5928/0.6327=93.7%; RSS 2403<2560); five hardcoded literals are **not** data‑derived → P2‑5 | `pcwsc_verify.py:1927-2016,1969-1970,1994` |
| 21 | Prereg lock immutable | Loaded via strict loader and compared to the pinned SHA before any use; `--static-lean` refuses to overwrite verdict | `pcwsc_verify.py:2038-2045,2116-2119` |

---

## ADVERSARIAL AST PROBE MATRIX

`BLOCKED` = `audit_pure_q_oracle_ast` rejects the vector. `PASSED` = audit accepts it (escape surface).

| Vector | Status | `pcwsc_verify.py` cite |
|---|---|---|
| `json.loads(s)` unguarded / `"NaN"`/`"Infinity"`/`"-Infinity"` | BLOCKED | 885-890, 565-597, 509-562 |
| `json.load`, `json.JSONDecoder(...)`, `.raw_decode`, `.scan_once` | BLOCKED | 119, 840-845, 861-872 |
| `import json.decoder`, `json.decoder`, `from json.decoder import …` | BLOCKED | 641, 818-823, 119 |
| `from json import loads` / `... as l` / `import json as j` | BLOCKED | 640, 651, 655-656, 742-748 |
| `parse_int=`, `cls=`, `object_hook=`, any extra kw | BLOCKED | 578, 609 |
| `object_pairs_hook` wrong name / not 1‑arg plain | BLOCKED | 591-596, 487-495 |
| `parse_float` not exactly `_parse_exact_q_decimal` | BLOCKED | 585-588 |
| `parse_constant` not an unconditional raise of `ValueError`/`PCWSCOracleError` | BLOCKED | 509-562 |
| `*args` / `**kwargs` unpacking on any call | BLOCKED | 903-908, 571-574, 602-605 |
| Bare `f = json.loads`; `j = json` (module alias) | BLOCKED | 831-837, 742-748 |
| Hook shadow: `Assign`,`AugAssign`,`AnnAssign`,`:=` (Store/Del) | BLOCKED | 739-741 |
| Hook shadow: function/`lambda` args | BLOCKED | 710-713 |
| Hook shadow: `except … as h` | BLOCKED | 714-717 |
| Hook shadow: `MatchAs` / `MatchStar` / `MatchMapping` | BLOCKED | 718-729 |
| Hook shadow: `TypeAlias` | BLOCKED | 730-734 |
| Hook shadow: nested `def`/`class`/`async def` | BLOCKED | 697-698 |
| Hook decorator (`@deco def _parse_exact_q_decimal`) | BLOCKED | 487-495 → 585-588 |
| `def ValueError(...)`; nested `PCWSCOracleError` | BLOCKED | 684, 685-690 |
| `str.format`, `.format_map`, `format()`, `Formatter`, `Template` | BLOCKED | 107, 117-118, 121-125, 838-845 |
| `"%s" % x` / `f"…" % x` (literal/JoinedStr left) | BLOCKED | 777-782 |
| `fmt % x` (**non‑literal** left operand, e.g. `FMT="%f"`) | **PASSED** → P2‑1 | 777-782 |
| f‑string static spec with `f/F/e/E/g/G/%` | BLOCKED | 790-795 |
| f‑string dynamic spec `{x:{s}}`, `{x:{w}.2f}` | BLOCKED | 783-789 |
| `ast.Div` (`/`), `/=`, `**=` | BLOCKED | 758-761 |
| `%`‑augassign, `2 ** -1`, `2 ** True`, `2 ** .5` | BLOCKED | 762-763, 764-776 |
| `pow(2,-1)`, 3‑arg `pow`, `round`, `divmod` | BLOCKED | 102-108, 735-738 |
| `Fraction(1.5)` (float literal), `complex(…)` | BLOCKED | 678-681, 735-738 |
| `Fraction.from_float`, `Fraction.from_decimal`, `.__float__` | BLOCKED | 113-120, 796-806 |
| Nested attribute `x.a.b`, `f().attr.attr` | BLOCKED | 807-811 |
| Dunder access `__globals__/__class__/__mro__/__dict__/__code__…` | BLOCKED | 109-120, 796-806 |
| `type("T",(),{})` (3‑arg) / `super(x,self)` / `obj.__init__()` | BLOCKED | 897-902, 846-854 |
| `GeneratorExp.throw(...)` returning a value | BLOCKED (raise‑only; arg must be an exc class) | 855-860, 538-542 |
| Local / relative / star / aliased imports | BLOCKED | 640-664 |
| `float`/`complex` as Load **or** Store name | BLOCKED | 735-738 |
| `Fraction(1,2) ** 2` | BLOCKED (over‑strict; exact op refused) | 771-776 |
| `x ** 2` where `x` is a bound `Fraction` | PASSED (exact; harmless) | 764-776 |
| `Fraction("1.5")` | PASSED by design (exact rational) | n/a |
| `AST_DUP_DEF` across `if/for/while/with/try/try*/match` | BLOCKED | 406-455 |
| module‑level `AugAssign` / `:=` dup‑binding | not dup‑checked (no impact) | 422-432 |
| Unmodified oracle satisfies the audit | PASSED (verified by trace + test) | `test_pcwsc.py:1135-1139` |

---

## FINDINGS

### P1‑1 — `oracle_zero_floats_ast_ok` is returned `True` without the oracle ever being audited (fail‑open in KG‑6)

`pcwsc_verify.py:913-916` builds the file list as
`[p for p in study_dir.rglob("*.py") if p.is_file() and not p.is_symlink()]`,
dispatches the pure‑Q audit only inside `if pf.name == "pcwsc_oracle.py":` (`:927-928`), and then returns `"oracle_zero_floats_ast_ok": True` unconditionally (`:953-960`, literal at `:956`).

**Reproduction:** make `pcwsc_oracle.py` a symlink to an otherwise valid module containing `X = 1.5`
(`ln -sf /tmp/evil.py pcwsc_oracle.py`). `rglob` yields it, `is_symlink()` is `True`, so it is filtered out; the loop never reaches `audit_pure_q_oracle_ast`; the function returns `oracle_zero_floats_ast_ok=True`; `kg6_in_script_ok` (`:1490-1499`) passes; `STAGE1_REPORT.md:60` prints `oracle_zero_floats=True`. The same holds if the oracle is absent from the study dir but importable from `sys.path` — the `from pcwsc_oracle import …` at `:42-51` still succeeds.

**Impact:** a hard gate advertised as fail‑closed (“AST‑verified zero floats… strict import & dunder bans”, report:46) can be satisfied while a float‑bearing oracle is executed. No exploitation exists in the shipped tree (the file is a regular file), so the reported numbers are unaffected — this is a gate‑integrity defect, not a result defect. **Fix (one line):** `require_ok(any(pf.name == "pcwsc_oracle.py" for pf in py_files), "ORACLE_MISSING", …)` before the loop, and set the return value from an `audited` flag. Compare `:171` and `:294`, which *do* require regular‑file non‑symlink inputs.

### P2‑1 — non‑literal `%` formatting reaches CPython’s float formatter
`pcwsc_verify.py:777-782` rejects `%` only when the left operand is a `str`/`bytes` constant or a `JoinedStr`. `FMT = "%f"; X = Fraction(FMT % Fraction(1,3))` passes the audit; CPython converts via `float` and rounds to `0.333333` → `333333/1000000`. No float object is created and no such code exists in the shipped oracle, so impact is a rounding‑channel only.

### P2‑2 — `KG-4` tests `A6` on a single axis
`pcwsc_verify.py:1455-1462` uses `A5` on `benign_drift`+`quant_snr` and `A6` on `target_gain` only, whereas prereg `prereg_pcwsc_v1.json:203` says “beats matched nulls `A5` **and** `A6`”. `A6` has *lower* benign MSE by construction (report:39 discloses this), so a full‑matrix reading would fail KG‑4 for a second reason. KG‑4 is `False` at both bitwidths anyway → no verdict impact, but the gate as implemented is narrower than as registered.

### P2‑3 — prereg `H1.min_seeds = 12` is not enforced
`evaluate_verdict_from_artifacts` takes `n_seeds = int(t1["n_seeds"])` (`:1055`, `:1366`) and never compares it to `prereg["hypotheses"]["H1"]["min_seeds"]` (=12, `prereg_pcwsc_v1.json:153`). A 7‑seed artifact could reach exact `p = 1/128 < 0.01` and be accepted. Actual artifact is 12 (24 certs = 12×2, `:1366-1368`).

### P2‑4 — hardcoded “summary booleans” contradict the P1‑11 closure claim
`cert_a8_all_hold: True` (`:1740`,`:1821`,`:1825`), `tier1_actuated_all_beat_rejected_on_test: True` (`:1306`), `mode_consistency_verified: True` (`:1312`) are literals, as is Tier‑2a `effective_bpw_mean` ordering (`:1038-1042`, not recomputed from `total_bits/total_params`). Each is *true by reachability* (the preceding `require_ok`s would have raised), so impact is zero — but `PREREG_AMENDMENT_V1_1.md:62` claims “zero trusted summary booleans”.

### P2‑5 — several numeric claims in the rendered report are literals, not derived
`render_stage1_report` hardcodes `` `0/12` seeds `` (`:1969`), `` `12/12` `` / “all 3 axes” (`:1970`), and `` `100%` beating rejected branch `` (`:1994`). `--check` enforces only byte‑parity between disk report and renderer output (`:2113-2115`), so a stale literal would still pass report parity. Present values are consistent with the falsified `H1` axis (`p ≈ 1`) but are not machine‑verified.

### P2‑6 — H3 ratios are medians of per‑seed ratios displayed beside means
`di2_a8_drift_cut_vs_a4_median` (`pcwsc_lab.py:576`, gated at `pcwsc_verify.py:1424`) is the **median of per‑seed MSE ratios**, so `35.42x` sits next to the *mean* MSEs `6.2428 / 0.1840` in `STAGE1_REPORT.md:20,52`, whose ratio is `33.93x`. Both numbers are correct for their own metric; the juxtaposition invites a false “report is wrong” read.

### P2‑7 — missing/derived‑by‑assertion disclosure bits
(a) The Tier‑2a 3‑bit table (`STAGE1_REPORT.md:55`) prints `A8_dual MSE=128.26` but **not** `A4` mean MSE, although the `H1_V1_1` 3‑bit benign‑drift axis (`pcwsc_verify.py:1555`) is exactly `A8_dual < A4` on that field. (b) `disjoint_prompts.overlap_count: 0` is a literal (`pcwsc_real_model.py:951`), not computed — though the 16 cal + 12 eval passages are literally distinct.

### P2‑8 — `SHA256SUMS` is never consumed by the verifier
Nothing in `pcwsc_verify.py` reads `SHA256SUMS`; only `prereg_pcwsc_v1.json` (`:2040-2044`), the amendment hash, and the three embedded `payload_sha256` values are checked (`:1335-1347`). Those payload hashes are self‑describing (recomputed from the same file), so artifact provenance rests on an external check that is not wired in.

---

## COVERAGE

Read in full: `STAGE1_REPORT.md` (1-60), `PREREG_AMENDMENT_V1_1.md` (1-63), `PREREG_PCWSC_V1.md` (1-144), `ISSUE_PCWSC_V1.md` (1-49), `SHA256SUMS` (1-26), `prereg_amendment_v1_1.json` (1-75), `prereg_pcwsc_v1.json` (1-289), `pcwsc_oracle.py` (1-575), `pcwsc_cert_emitter.py` (1-524), `pcwsc_cli.py` (1-67), `c11/pcwsc_kernel.c` (1-310), `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `lean/VerifyAxioms.lean` (1-234), `artifacts/smollm2_360m_cert.lean` (1-120, 901-1082).

Read in targeted slices: `pcwsc_verify.py` 1-130, 128-392, 393-615, 616-962, 963-1315, 1316-1750, 1751-2145 (full file). `test_pcwsc.py` 1-120, 495-779, 780-929, 930-1191. `pcwsc_compiler.py` 1-450, 451-850, 851-1224 (full file). `pcwsc_lab.py` 1-400, 401-720 (full file). `pcwsc_real_model.py` 1-150, 560-749, 740-1050. `lean/PCWSCCompositionCert.lean` 1-300, 1255-1484, 1500-1899, 1900-2299, 2300-2699.

**Not performed (mandated read‑only audit):** no `bash`/`shell`, no execution. Consequently the following are verified as *code‑consistent and statically clean*, not re‑executed: all SHA‑256 values, `lake build` / `leanchecker --fresh` RC=0, the 28/28 R5 kill run, `--check` byte/canonical parity, the 3× `-I` determinism runs, and the RSS measurement. Every one of those is wired to fail closed in code except the P1‑1 and P2‑8 paths above.
```
