# Cross-Architecture External Audit Report — `AUDIT-OPTIFAB-S153-EXT` (`aska-physical/optifab @ e08f36c0`)

- **Audit ID / Queue Item:** `AUDIT-OPTIFAB-S153-EXT` (`#3839`, `#3840`)
- **Repository / Commit:** `aska-physical/optifab` (`isPrivate == false`), branch `feat/biomimetic-historical-exact-mechanics` @ `e08f36c0cf4af988c04083a2da0a05e1882634e2` (`+1` DCO commit off `origin/main @ 951bb169314c50830c68b0c93e953d3fd7e759d9`, `5` files, `+2,322`)
- **Timestamp (UTC):** `2026-11-26T14:41:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p1a` (`biomimetic_historical_mechanics_audit.py:1-811`) & `p1b` (`:812-1623`) -> identified real energy-key bypasses & hardcoded AST booleans (`S1`, `S2`) plus `U4` diag witness / `U5` tautological check; router refuted false-positive `S10` cyclic hang (depth cap `:269` stops cycles), `C1` forged-cert acceptance (recomputation mismatch `:1544-1548` blocks it), `H1` U5 floppy infeasibility (live U5 produces `7, 1, 0, 0`), and `H3` Kirchhoff missing guards (live helper `laplacian_pseudoinverse_q` blocks `< 0`, `<= 0` conductance, self-loops, and disconnected graphs).
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) on `p2` (`test_biomimetic_historical_mechanics_r5.py`) -> verified R5 missing coverage (`test_01`/`test_02`/`test_03`/`test_04`); router refuted false positives on `1e2`, `1E-3`, `.5`, `pow(2,-1)`, `45.2\u00a0W`, `5 watts`, `5 J`, `45 Wh`, `RAPL` (all blocked live on disk).
  3. `hermes v0.23.4` (`chat --oneshot`) on `p3` (`README.md`, `REPORT.md`) -> verified hand arithmetic (`4^3=64`, `36^3=46656`, Belanger `1/40`/`27/80`/`-1/80`, LODF `22.507x`, Volkersen `55/49`, Housner `120/169`, `9248/2197`) and flagged dynamic-exec AST holes & witness/scope hygiene.
  4. **Direct Router Verification (`/dev/shm/cr_optifab_s153`):**
     - Verified `5/5` SHA-256s, `git merge-tree --write-tree origin/main HEAD` `RC=0`, `3× -I` `--standalone` bit-identical (`2fa13789a74fe7c0fc403f38ffbfe57922130eb79220469b65d26e5fdb62896d`), `--check` (`21be0b2feb840998d8822afb36e7872e6fb8202bc2821a5c91c0c9b4a0ccc75c`), `test_biomimetic_historical_mechanics_r5.py` `4/4 OK` (`5.690s`), `tests/test_optifab_v04_p0_q_core.py` `11/11 OK` (`1.275s` under `-I -B -W error`), scoped `audit-check` `PASS` (`5` files, `0` leaks, `0` bare asserts, `2/2` R4), and `aletheia mutate --guards require_ok --max-mutants 0`: `119/119 KILLED (100.0%)`.
     - Measured whole-file `ast.BoolOp` flip kill rate directly: **`21/22` (`1` survivor at `:929` `n_pos == n and n_neg == 0 and n_zero == 0` where symmetric inertia conservation makes `n_pos == n` redundant on `n_neg == 0 and n_zero == 0`)**, contradicting `REPORT.md:124`'s `"22/22"` claim under first-`and` flip.
     - **Reproduced Live:** Confirmed energy bypasses (`{'power_w': 45}`, `{'energy_j': 45}`, `{'total_wh': 12}`, `{'gpu_mj': 900}`, `{'energy': 45}`, `{'val': 'energy per token'}` all accepted by `validate_json_value`), AST bypasses (`(1).__truediv__(2)`, `ast.literal_eval('1.5')`, `getattr(__builtins__, 'float')(1)` accepted by `audit_source_zero_float_ast` while returning hardcoded `True` booleans), and `shifted_laplacian_pd_q(3, [(0, 1), (1, 2)], Fraction(5, 1)) -> False` despite `(for mu < n)` docstring.

---

## 1. Overall Verdict: **NEEDS-FIX** — Core exact-Q mechanics & live-rebuild cert integrity hold, but energy key-token holes, AST bypasses / hardcoded booleans, R5 test coverage gaps, and `21/22` `BoolOp` discrepancy require remediation

### Confirmed Actionable Findings

1. **HIGH (Live Reproduced — Energy Telemetry Key & Phrase Holes, `:112-146, 247-289`):**
   - `FORBIDDEN_KEY_TOKENS` (`:133-146`) omits `"energy"`, `"power"`, `"w"`, `"j"`, `"wh"`, `"mj"`, `"uj"`, and `validate_json_value` (`:279-280`) never checks `int`/`fmt_q` values under unit-keyed entries, while `ENERGY_VALUE_RE` (`:112-123`) omits `"energy per token"`.
   - **Live Reproduced:** `validate_json_value` accepts `{'power_w': 45}`, `{'energy_j': 45}`, `{'total_wh': 12}`, `{'gpu_mj': 900}`, `{'energy': 45}`, and `{'val': 'energy per token'}`. Also `:280` vs `:302` (`10**400` 401-digit check vs 400-char token check) and `int(tok)` Unicode decimal folding (`1٢3`) + `LEAK_VALUE_RE` (`/Users/`, `/root/`, `$HOME`) need tightening.

2. **HIGH (Live Reproduced — AST Guard Bypasses, Hardcoded Booleans & Missing Source Pin, `:345-428, 1468-1479`):**
   - `audit_source_zero_float_ast` returns hardcoded `True` flags (`:421-428`) instead of deriving flags from executed checks/counters, has no `ast.Assert` enforcement despite claiming zero bare `assert`s, and lacks a pinned `__file__` SHA-256 digest (`certify_u6_ast_self_audit:1469`).
   - **Live Reproduced:** `audit_source_zero_float_ast` returns all-`True` on `x = (1).__truediv__(2)`, `import ast; x = ast.literal_eval('1.5')`, and `x = getattr(__builtins__, 'float')(1)`.

3. **MED (`BoolOp` `21/22` Discrepancy, `U4`/`U5` Witness & Assertion Hygiene, `:929, 1252-1284, 1385-1431, 1549-1556`):**
   - `BoolOp` flip sweep killed **`21/22`** (`:929` `n_pos == n and n_neg == 0 and n_zero == 0` survived first-`and` flip due to `n_pos + n_neg + n_zero == n`), whereas `REPORT.md:124` claims `22/22`.
   - `U4` (`:1252-1279`) compares `7×7` `orb_tension_in` against hardcoded diagonal `8×8` `h8_witness` (`diag(2,2,2,2,-2,-2,-2,-2)`) rather than computing an equal-order fold-sheaf Hessian, and `U5` (`:1385, 1400-1404`) includes algebraic tautology `maxwell_calladine_exact` in `passed`; `verify_certificate_dict` (`:1549-1556`) hardcodes `"status": "PASS"` / `"all_gates_passed": True` instead of reading `live_cert["payload"]["all_gates_passed"]`.

4. **MED (R5 Coverage Gaps in `test_biomimetic_historical_mechanics_r5.py:64-347`):**
   - Missing BOM/CRLF/trailing-newline tests via `check_certificate_file` (currently compact-JSON rewrite only `:135-137`), missing nested & `\u0061` escaped duplicate-key file tests, missing `Inertia` cross-check on zero-eigenvalue PSD kernels (`casarabe_laplacian_inertia` `(12,0,1)` / `gier_haynsworth_inertia` `(10,0,1)`), `dougong_hysteresis_q` (`:328-329`) never asserts a `True` `in_15_to_30_pct` case, and `REPORT.md` lists `PI_LO/PI_HI` & `--guards require_ok` without a direct CLI test invocation in `test_01`/`test_02`.

---

## 2. Deterministic Gates

| Gate | Result |
|---|---|
| `biomimetic_historical_mechanics_audit.py --standalone` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`2fa13789...`) |
| `biomimetic_historical_mechanics_audit.py --check biomimetic_historical_mechanics_certificate.json` (`-I -B`) | **`PASS`** (`21be0b2f...`) |
| `test_biomimetic_historical_mechanics_r5.py` (`-I -B`) | **`4 / 4 OK`** (`5.690s`) |
| `tests/test_optifab_v04_p0_q_core.py` (`-I -B -W error`) | **`11 / 11 OK`** (`1.275s`) |
| `aletheia mutate --guards require_ok --max-mutants 0` | **`119 / 119 KILLED (100.0%)`** (`0` survived) |
| Whole-file `ast.BoolOp` flip sweep | **`21 / 22`** (`1` survivor at `:929`) |
| Scoped `aletheia audit-check` & `git merge-tree origin/main` | **`PASS`** (`5` files, `0` findings) & **`RC=0`** |
