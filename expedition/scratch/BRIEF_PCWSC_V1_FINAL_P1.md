# 1-Item Surgical Closure: `EXP-PC-WSC-V1.1` R4 `P1-1` (`json.loads` Float/Constant Escape in `audit_pure_q_oracle_ast`)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_R4_FINAL_DEC06.md` (`sha256:059b6a352db36161c5d8bf8404e2e0605ac0fa6e5fac932114c12cffefb0ee68`) and compare directly against our `BLINDED_PASS (0|0)` AST auditor in `$HOME/Projects/expedition/studies/pc-wsc-seq/pcwsc_seq_verify.py` (`d61c7861`).
- **DO NOT touch `studies/pc-wsc-seq/`** (`BLINDED_PASS 0|0`, immutable!) and **DO NOT touch `pcwsc_real_model.py` / `tier2a_smollm2_results.json` / Lean `275 []` files** (zero need to re-run `SmolLM2-360M`!).

## Surgical Fix Required (`$HOME/Projects/expedition/studies/pc-wsc-v1/`)
1. **Close `P1-1` (`pcwsc_verify.py:82,102,430,444-450`):**
   - Harden `audit_pure_q_oracle_ast` in `pcwsc_verify.py` to match the `BLINDED_PASS (0|0)` discipline of `pcwsc_seq_verify.py`:
     - Enforce a strict `q_allowed_attr_calls` allowlist (ONLY exact-$\mathbb{Q}$ safe calls actually required by `pcwsc_oracle.py`, strictly rejecting unguarded `json.loads` / `json.load` / `json.JSONDecoder` or requiring rejected `parse_float`/`parse_constant` — even better, check what `pcwsc_oracle.py` actually calls in `json` and ONLY permit `json.dumps` with `allow_nan=False` if `pcwsc_oracle.py` never needs `json.loads`, OR if `json.loads` is needed, require literal/verified `parse_float=<reject>` + `parse_constant=<reject>`!).
     - Ensure `json.loads("1.5")`, `json.loads("NaN")`, `json.loads("Infinity")`, `json.load(...)`, `json.JSONDecoder().decode("1.5")`, `ast.literal_eval("1.5")`, `float(...)`, `complex(...)`, `str.format(...)`, `str.format_map(...)`, and aliased imports (`from json import loads as l`) are ALL deterministically rejected!
2. **Add R5 Negative-Control Mutants in `test_pcwsc.py`:**
   - Add explicit R5 mutants testing `json.loads("1.5")`, `json.loads("NaN")`, `json.loads("Infinity")`, `from json import loads; loads("1.5")`, `json.JSONDecoder().decode("1.5")`, `json.load(fp)`, `ast.literal_eval("1.5")`, and `str.format`/`format_map`, proving every single one FAILS CLOSED in `audit_pure_q_oracle_ast`, while genuine `pcwsc_oracle.py` (`0e09590a`) PASSES!
3. **Full Verification Gates:**
   - Re-run `pcwsc_verify.py` -> regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c` `26/26 OK`).
   - Run `3x` `python3 -I -B` bit-exactness parity on `pcwsc_oracle.py`, `pcwsc_verify.py`, and `test_pcwsc.py`.
   - Confirm Lean `275/275 []` (`4/4` `leanchecker --fresh RC=0`), C11 `-O2` + ASan/UBSan (`2/2 RC=0`, `0 B` stderr), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS`.
   - Write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V1_FINAL_P1_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipt path + SHA-256 + parity/test counts) AND `swarm_wait` in the same response.
