# Surgical R4 P1-1 Closure Receipt — `EXP-PC-WSC-V1.1`

- **Date (UTC):** `2026-12-06 10:12Z`
- **Owner:** `pcwsc-v1-final-p1` (`#7076`, `$0.00` CPU-only, zero GPU runs needed)
- **Target Study:** `$HOME/Projects/expedition/studies/pc-wsc-v1/`
- **Closed Finding:** `AUDIT-PCWSC-R4-FINAL-DEC06` (`sha256:059b6a352db36161c5d8bf8404e2e0605ac0fa6e5fac932114c12cffefb0ee68`) — **`P1-1`** (`json.loads` / `json.load` / `json.JSONDecoder` float & constant escape in `audit_pure_q_oracle_ast`), plus optional `P2-10` report wording clarification (`A8_dual=+0.0816`) and `P2-11` static defense-in-depth (`sorryAx`, dynamic f-string spec, recursive `AST_DUP_DEF`).
- **Immutability Confirmed:**
  - `$HOME/Projects/expedition/studies/pc-wsc-seq/` (`BLINDED_PASS 0|0`): **UNTOUCHED** (`SHA256SUMS` `94056ba70aeebb3bbf0bb3700189758ce66cc4fce52a06cf4525b2cebb0c73fc`, `18/18 OK`).
  - `pcwsc_oracle.py` (`0e09590a2427be8206d4013eab0113523698d49c0109b0eba85435305443d78d`), `pcwsc_real_model.py` (`ec86bf34c1f86d8c997386f33befa20bf50815695641c65ebf735c0f1f6b3fdf`), `artifacts/tier2a_smollm2_results.json` (`28b23b2c1ab1313f5c7c02f69e4f5d51b5aae02692d5b77dd99344c088177602`), `artifacts/tier1_results.json` (`38d3fbab98c02e9257a88585c612f11b7e24233bebf0a48b861a48727d1924e7`), `artifacts/smollm2_360m_cert.lean` (`adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23`), `lean/PCWSCCompositionCert.lean` (`d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581`), `lean/VerifyAxioms.lean` (`5ead37b398a94eb9c6790d862ce9bb67076168438cc668515321538cb489827f`), `c11/pcwsc_kernel.c` (`6c6c6e47c1bc310f80264c2fb9bdf8fba45e7d7fc27fde815e57db602356d135`), and all locked prereg files: **100% UNTOUCHED (`22/26` byte-identical)**.

## 1. Surgical Changes

1. **`$HOME/Projects/expedition/studies/pc-wsc-v1/pcwsc_verify.py`** (`sha256:04b8665767eec0f8013035707ab02d4f313cc511b28dba7d5724247d42683431`):
   - Hardened `audit_pure_q_oracle_ast` (`L82-125`, `L565-908`) to mirror `pcwsc_seq_verify.py` (`BLINDED_PASS 0|0`):
     - Strict `_ORACLE_ALLOWED_FROM` (disallowing `from json import loads`, `from json import load`, `from json import JSONDecoder`, dotted `json.decoder`, and `ast`) and `_ORACLE_ALLOWED_MODULE_ATTRS` (`json` restricted strictly to `{"dumps", "loads"}`, banning `load`/`JSONDecoder`/`JSONEncoder`/`decoder`/`encoder`/`raw_decode`/`scan_once`), plus top-level-only imports (`ORACLE_LOCAL_IMPORT`) and no aliased/starred/dotted imports.
     - Direct-call-only enforcement on `json.loads`, `json.dumps`, and bare module references (`ORACLE_MODULE_ALIAS`), global `*args`/`**kwargs` unpacking ban (`ORACLE_CALL_UNPACK`), nested `ast.Attribute` chain ban (`ORACLE_NESTED_ATTR`), `type()` 1-arg lock, `super().__init__()` and `GeneratorExp.throw()` scoping, recursive block `AST_DUP_DEF`, dynamic f-string `format_spec` & `Fraction ** k` bans, and full shadowing/rebind protection (`Store`/`Del`/`arg`/`ExceptHandler`/`MatchAs`/`MatchStar`/`MatchMapping`/`TypeAlias`/nested defs/top-level `ValueError`) on `_parse_exact_q_decimal`, `_no_dup_pairs_hook`, `PCWSCOracleError`, and `ValueError`.
     - `_is_allowed_oracle_json_loads_call` (`L565-597`): requires 1 non-starred positional arg, zero `**kwargs`, keyword subset `{"object_pairs_hook", "parse_float", "parse_constant"}` (rejecting `parse_int`, `cls`, `object_hook`), undecorated top-level 1-arg `_parse_exact_q_decimal` for `parse_float`, and unconditionally raising `parse_constant` (`(_ for _ in ()).throw(PCWSCOracleError/ValueError(...))` or undecorated raising top-level function).
     - `_is_allowed_oracle_json_dumps_call` (`L600-613`): requires 1 positional arg, zero unpacking, and literal `allow_nan=False`.
   - Added `"sorryAx"` to `_FORBIDDEN_LEAN_TOKENS` (`P2-11`) and clarified `STAGE1_REPORT.md:17` wording (`A8_dual=+0.0816 tracking A3=+0.0651 vs A4=+0.2784`, `P2-10`).
2. **`$HOME/Projects/expedition/studies/pc-wsc-v1/test_pcwsc.py`** (`sha256:930c9f96cdc9ad079cd1bc073453e08f2e8bc6781824abe4b1292559da3c72cf`):
   - Added **`R5-M28`** (`EXPECTED_R5_MUTANTS = 28`, `37` adversarial AST probes covering `json.loads("1.5")`, `"NaN"`, `"Infinity"`, `"-Infinity"`, `parse_float=None`, missing/non-raising `parse_constant`, `parse_int`, `*args`/`**kwargs`, bare `json.loads`/`json` aliases, `from json import loads`, `from json import loads as l`, `json.load(...)`, `json.JSONDecoder().decode("1.5")`, `D = json.JSONDecoder; D().decode("1.5")`, `json.decoder`, `json.dumps` without `allow_nan=False`, `ast.literal_eval("1.5")`, `float(...)`, `complex(...)`, `str.format`/`format_map`, hook shadowing via local assign/decorator/`MatchAs`/`def ValueError`, dynamic f-spec, `Fraction**2`, nested attr `x.a.b`, `math.nan`, 3-arg `type()`, local import).
   - Added `test_r5_m28_pure_q_oracle_ast_json_locks_and_genuine_oracle_pass` (`L1135-1181`) verifying every escape fails closed while genuine unmodified `pcwsc_oracle.py` (`0e09590a`) and guarded `json.loads`/`json.dumps(allow_nan=False)` PASS.
3. **Regenerated Artifacts:**
   - `STAGE1_VERDICT.json`: `sha256:3570c25bfa948982a45b1fd372ae7bdff674fafe47a8436a6b3d268dfa223538` (`payload_sha256:4d753a034153e773735830760a66b597b7a69ae8c034dc20a37ddac746512dc5`, `r5_mutants_killed=28/28`, `overall_verdict=STAGE1_PARTIAL_FRAGILE`, `KG-1=true`, `KG-5=true`, `KG-6_in_script=true`, `H4=VERIFIED`).
   - `STAGE1_REPORT.md`: `sha256:b85a3207f94a24d7d08470cf5a99c1f3e04d06f8ecc34e77f6a6ed9822643c5b` (exact byte parity with `render_stage1_report`).
   - `SHA256SUMS`: `sha256:13c52439daf63d6f0055e455cb2091e23079b239732806da42c7cceeb8fc1728` (`26/26 OK`).

## 2. Verification Gates (All `PASS`, `$0.00` CPU-Only)

| Gate | Result |
|---|---|
| **`3x -I` `pcwsc_oracle.py`** (`-I -B`, `-I -O -B`, `-I -B -W error`) | `3/3 RC=0`, `0 B` stderr, bit-exact `037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb` |
| **`3x -I` `pcwsc_verify.py --check`** (live Lean each run) | `3/3 RC=0`, `0 B` stderr, bit-exact `2b4b08e36b5eb673470d7441a950a3df0473fd5edb5170a5fe98d5f0b7824125`; `--static-lean --emit` refused (`RC=1 [STATIC_EMIT_FORBIDDEN]`), `--static-lean --check` refused (`RC=1 [VERDICT_PARITY_FAIL]`) |
| **`3x -I` `test_pcwsc.py`** | `3/3 RC=0`, `Ran 11 tests OK` x 3 (`28/28` R5 mutants killed, `100%`) |
| **Lean `4.36.0` Live (`275/275 []`)** | `233/233 []` (`PCWSCCompositionCert.lean` `d3f27688`) + `42/42 []` (`smollm2_360m_cert.lean` `adc1d28a`, `manifest_to_lean_exact_byte_parity=true`), `lake_build_rc=0`, **`4/4` `leanchecker --fresh RC=0`** |
| **C11 `-O2` & ASan/UBSan** | `2/2 RC=0`, `0 B` stderr (`-O2` `overhead_ratio=1.021702`, ASan/UBSan `0.993868`, `checksum=4.463620`, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`) |
| **Hygiene & `SHA256SUMS`** | `sha256sum -c SHA256SUMS` `26/26 OK`; `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path literals; `pc-wsc-seq` `18/18 OK` (`94056ba7`) |
| **`aletheia audit-check`** | `PASS` on `$HOME/Projects/expedition/studies/pc-wsc-v1` (`27` files, `8` py, `8` json, `3` lean, `1/1` R4, `0` findings/notices), receipt, and `AUDIT_LOG.md` tail |

- **GPU Re-Check Needed:** None (`0` changes to `pcwsc_real_model.py`, `artifacts/tier2a_smollm2_results.json`, or Lean files; ready for blinded R5 re-audit of `studies/pc-wsc-v1/`).
