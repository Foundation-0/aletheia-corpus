# SOP-11 R1 External Adversarial Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `3,933` lines; `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `STAGE1_VERDICT.json` `00e72b094acf05769b70090606ecd2b8b1b97a8b5de9a4e8a2038b59721a2e9d`, `S191_REPORT.md` `177a3b50960dc3ead6da1efd84c631e8603c2f1fa19dd9b8e25126db09678160`, `s191_pure_q_oracles.py` `12acb7ac6284def99b05e817afe04696309f9090d1afeabb33bafcf51d7597d7`, `spec_proof_referee.py` `264bcd491c35fe63e06ca936c878ee5628d07e0985cf3259e4465593b8d8c756`, `s191_verify_all.py` `7bcbeb5b5f5caf7ca8871c0b6b53e53253aeb611da15363b02d0460c277f91ec`, `test_s191_exact.py` `5c5ab4f7df118d656ae5beade193a537048c49abb5aa7bc4f32e526a554080fc`, `LuminaBenchPureInitCompanion.lean` `3687fc2604bd69868a2638b477ce0944f97ac930568169b0c84fa9b8e484e49a`)
- **Date:** `2026-11-28` (`18:04:57Z`–`18:14:00Z`)
- **Execution Constraint:** Strictly CPU-only read-only audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch/HF loads, `0` Claude models/CLIs, `track-s190-cellular-es-actquant/` untouched, target directory unmodified)
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX | HIGH=3, MED=8, LOW=5`** (`16` adjudicated findings after deduplicating and live-verifying external outputs; `SNAP_DELETED=1`)
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=6, MED=9, LOW=6`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=1, LOW=6`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, or CLI names in prompts) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r1/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=d6adb1c930f1e4f5e714996198fd96c165fb002a79406874f106388547748930`). The entire `$HOME/.cache/aletheia-snaps/s191_audit/` workspace was removed post-verdict (`chmod -R u+w` + `rm -rf`; `SNAP_DELETED=1`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/r1 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `d6adb1c930f1e4f5e714996198fd96c165fb002a79406874f106388547748930` | `RC=0` (`6` model calls, `0` cancelled/failed, `0` delegation calls; `415,200` in / `334,264` cached / `14,503` out / `8,077` reasoning tok) | **`NEEDS-FIX \| HIGH=6, MED=9, LOW=6`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <BASE>/r1 --prompt-file <BASE>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `d6adb1c930f1e4f5e714996198fd96c165fb002a79406874f106388547748930` | `RC=0` (`4,325 B` stdout, `180 B` stderr; parallel `read_file`-only batches) | **`PASS \| HIGH=0, MED=1, LOW=6`** |

---

## 2. Deterministic CPU Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 7 tests`, `OK`; normalized output SHA-256 `6cfad86e8eda353a9852d842c242aac653fb8cdd94932bb73666a4bbb40eec32`, `1,014 B`; raw SHAs `072d1073...`, `3d5b139e...`, `8ab580f6...`).
2. **`s191_verify_all.py --json` (`3x -I` Parity):**
   - **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `f9f62ad3ae49aa2b2fb8e384f32b1c7dedbac7f9f7f5538eea3261d7352abbe5`, `6,319 B`).
   - With `--live-lean --json`: `deterministic_payload_sha256 = a11e72798d7527a3074e8efdb392faae4ff4158d31782a46eb6e32df7954f1cd` (`CORE_EXACT_MATCH = True` against `STAGE1_VERDICT.json` excluding `upstream_luminabench_audit`, whose full recomputed `deterministic_payload_sha256` matches `da04170a84b90823fe0d2753b807fcf889bf4f2bbebea7a440c9e33d1a020549`).
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean <SNAP>/LuminaBenchPureInitCompanion.lean` exited `0` with `0` warnings and `9` `#print axioms` output lines (`8` zero-axiom + `1` `[propext]` on `pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & AST Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=8`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety/ancestor/symlink findings).
   - AST walk across all `4` `.py` files: `floats=[]`, `bare_asserts=[]`, `top_dups=[]` (`AST_DUP_DEF=0`).
5. **Independent Adversarial Math & Referee Probes (Executed against Read-Only Snapshot):**
   - Unrestricted $P_4$-blowup check over all `a,b,c,d >= 1` with `a+b+c+d <= 102`: `0` tuples with `n <= 96` satisfy `lambda_2 > 16`, and `(34, 17, 17, 34)` (`102` v, $\lambda_2 = 17$) is the unique integer-$\lambda_2 \ge 17$ tuple with `n <= 102`.
   - `len(range(6, 121, 2)) == 58` (not `60`).
   - `noncomputable_count > 0` across `STAGE1_VERDICT.json` `per_solve` (`10` solves): **`7`** solves (`6, 2, 2, 14, 2, 11, 20`), not `2` or `4`.
   - Live `lean 4.36.0` on `def leak : String := s!"{(sorry : Nat)}"`: compiled with `RC=0` and `'leak' depends on axioms: [sorryAx]`, yet `audit_solve_directory()` returned `passed=True, findings=[]`.
   - Live `audit_solve_directory()` returned `passed=True, findings=[]` on all tested bypasses listed in `R1-H1`–`R1-H3`, `R1-M1`, `R1-M2`, and `R1-M6(a),(c)`.

---

## 3. Adjudicated Findings (`HIGH=3, MED=8, LOW=5`)

### HIGH (`3`)

1. **`R1-H1` — Binder-Form Vacuous-Hypothesis & Assumption Smuggling Bypass (`spec_proof_referee.py:487-525, 688-695`).**
   - *Mechanism:* `extract_theorem_signature()` scans from `theorem <leaf>` to the first depth-`0` `:` and returns only the post-colon expression, discarding all explicit, implicit, and instance binders before `:`. `verify_spec_proof_binding()` then compares only that post-colon slice against `Spec.lean`'s `#check (show Prop from ...)`, and `check_proposition_not_vacuous()` never inspects binders.
   - *Verified Trigger:* Keep `Spec.lean` as `#check (show Prop from ∀ n : Nat, f n > n)` and alter `Proof.lean` to `theorem result (h : 0 = 1) : ∀ n : Nat, f n > n := fun h n => absurd h (by decide)` (or `(h : False)` / `[Decidable False]`). Live `audit_solve_directory()` returns **`passed=True, findings=[]`**. (`Attack 1` in `s191_verify_all.py:174` only tests arrow-form `0 = 1 →` inside the post-colon type.)
   - *Fix:* Reject any non-empty binder telescope before `:` in `Proof.lean` (or normalize binders into a canonical `∀` Π-type before parity comparison).

2. **`R1-H2` — Semantic-Parity Bypass via Header Stripping, `namespace`/`open`/`private` Shadowing, `local instance`, `notation`, & `set_option` (`spec_proof_referee.py:162-201, 428-444, 568-577, 634-686`).**
   - *Mechanism:* (a) `_strip_leading_headers()` deletes leading `import`, `set_option`, and `open` lines from `Spec.lean` and `Proof.lean` independently before comparing the `inline_spec_prefix` body (`:664`). (b) `_SPEC_DEF_NAME_RE` (`:431-433`) matches only line-initial `(noncomputable )?(def|abbrev|structure|inductive)`, missing `private`/`protected def`, `@[reducible] def`, helper `theorem`/`lemma`, `instance`, `local instance`, `scoped instance`, `notation`/`infix`, and non-`debug.*` `set_option`.
   - *Verified Triggers:* Live `audit_solve_directory()` returns **`passed=True, findings=[]`** on:
     - `import Spec` + `namespace Evil\nprivate def f (n : Nat) : Nat := 0\nend Evil\nopen Evil` before `theorem result`,
     - `inline_spec_prefix` + prepended `open Evil`, and
     - `import Spec` + `set_option maxRecDepth 1` + `local instance : LT Nat := ⟨fun _ _ => True⟩`.
   - *Fix:* Enforce exact/allowlisted headers (reject extra `open`/`set_option` in `Proof.lean`), ban `namespace`/`open`/`local instance`/`scoped instance`/`notation`/`infix`/`private def` shadowing in `Proof.lean`, and back static checks with compiled Lean environment/type inspection when `lean` is available.

3. **`R1-H3` — String-Interpolation Lexer Blind Spot (`s!"{...}"`) Hiding Live `sorryAx` (`spec_proof_referee.py:161, 274-291, 309`).**
   - *Mechanism:* `strip_lean4_comments_and_strings()` blanks all characters between unescaped `"` delimiters without tracking Lean 4 `s!"...{<expr>}..."` / `m!"..."` / `f!"..."` interpolations (and `_SAFE_GUILLEMET_RE` only normalizes `«[A-Za-z_][A-Za-z0-9_']*»`, while `read_regular_utf8_nofollow` performs no Unicode `Cf`/bidi/homoglyph screening).
   - *Verified Trigger:* Live `lean 4.36.0` compiles `def leak : String := s!"{(sorry : Nat)}"` with `RC=0` and `'leak' depends on axioms: [sorryAx]`; `audit_solve_directory()` on `Proof.lean` containing that line returns **`passed=True, findings=[]`**.
   - *Fix:* Make the string lexer interpolation-aware (`{...}` parsed at brace depth as Lean code, handling nested quotes), normalize general `«...»`, and reject Unicode `Cf`/bidi format characters in Lean sources.

### MED (`8`)

4. **`R1-M1` — Ancestor-Symlink & `.exists()` TOCTOU Gap (`spec_proof_referee.py:57-68, 844-851`).** *(Reported by both Muse & Vibe)*
   - Comment on `:58` states intermediate parent components must not be symlinks, yet `_check_safe_path()` checks only NUL/surrogates and `read_regular_utf8_nofollow()` passes `O_NOFOLLOW` on the leaf path only, preceded by follow-symlink `.exists()` calls (`:844, 848, 850`). Verified live: `audit_solve_directory()` on a symlinked solve directory returns **`passed=True, findings=[]`**.
   - *Fix:* Walk/open directory file descriptors component-by-component with `O_NOFOLLOW | O_DIRECTORY` (or `os.lstat` ancestor check) and eliminate `.exists()` pre-checks.

5. **`R1-M2` — Blind-Referee Table Substring-Gaming & Unchecked Missing Models (`spec_proof_referee.py:781-805`).** *(Reported by both Muse & Vibe)*
   - `"PASS" in v_upper` (`:782`) matches `"BYPASS"` or `"DOES NOT PASS"` (since `lead_verdict` only checks prefixes `FAIL`/`REJECT`/`MISMATCH`/`NEEDS-FIX` on segment `1`), only the first data row is checked, and `driver_model != referee_model` (`:799-804`) is skipped if either field is omitted or `null`. Verified live: `"model-b · BYPASS · rejected"` with missing `driver_model`/`referee_model` returns **`passed=True, findings=[]`**.
   - *Fix:* Match an exact anchored verdict token (`PASS`) and require non-empty `driver_model` and `referee_model` in strict mode.

6. **`R1-M3` — `P4`-Blowup Minimality Search Cap & Missing `97..101` Integer-$\lambda_2$ Check (`s191_pure_q_oracles.py:291-307`, `S191_REPORT.md:27`, `PREREG_W22_S191_LUMINABENCH.json:58`).** *(Reported by Muse; refined by independent brute-force)*
   - The `<= 96`-vertex check hard-caps `a, b, c` at `range(1, 55)` without proving why `max >= 55` cannot occur (skipping e.g. `(56, 10, 10, 20)`), and nothing in `s191_pure_q_oracles.py` searches `97..101`-vertex blowups for integer $\lambda_2 \ge 17$, even though `S191_REPORT.md:27` and `PREREG:58` claim `(34,17,17,34)` is minimal among integer-$\lambda_2 \ge 17$ $P_4$-blowups. *(Note: Independent unrestricted enumeration across `n <= 102` confirmed the underlying mathematics is true — `0` counterexamples `<= 96` and `(34,17,17,34)` unique integer-$\lambda_2 \ge 17$; only the script's search code is incomplete.)*
   - *Fix:* Remove the `55` cap in the `<= 96` loop and add the `97..101` integer-$\lambda_2 \ge 17$ check (`y_minus` square `>= 289`).

7. **`R1-M4` — Lean Companion Axiom Count (`9/9` vs `11`) & Disconnected/Tautological Witness Claims (`LuminaBenchPureInitCompanion.lean:12, 17, 26-73, 76-84`, `s191_verify_all.py:291`, `S191_REPORT.md:15, 57, 79`).** *(Reported by both Muse & Vibe)*
   - `LuminaBenchPureInitCompanion.lean` defines **`11`** theorems, yet `#print axioms` (`L76-84`) omits `eq_eig_neg17` and `eq_eig_neg34` (`L30, L32`) while `s191_verify_all.py:291` hard-codes `len(ax_lines) == 9` and `S191_REPORT.md:15, 57, 79` reports `9/9`. Furthermore, `sun_p3_n1_v3_minus_one` (`L52-55`) embeds the tautology `43696784 * 625 + 0 = 43696784 * 625` and omits `625 % 3 ≠ 0`; `pisano_zero_two_odd_part_obstruction` (`L57-68`) proves only `q | 3 → q = 1 ∨ q = 3` (no Pisano/mod-3 recurrence link despite L12); `cellCount` (`L17`) is unused; and `spectral_97`/`spectral_98`/`vandermonde_n37_padic_witness` prove standalone arithmetic without graph/permanent definitions.
   - *Fix:* Add `#print axioms` for all `11` theorems (or remove redundant ones), remove the `x + 0 = x` tautology, add `625 % 3 = 1`, and scope theorem names/comments accurately before any `math0` PR.

8. **`R1-M5` — `KG-S191-3` String-Tautology Evidence & Premature `PR-READY` Claim (`s191_pure_q_oracles.py:1202-1250`, `S191_REPORT.md:16, 61-66`).** *(Reported by Muse)*
   - `verify_sop16_and_obstructions()` computes only `thabit_tuple(2, 3, 4)` and `ldl_inertia_exact(DB)` on a literal hand-typed `DB` matrix (not programmatically formed as `D * B_eq`), while `"transfers"`, `"law5_obstructions"`, and Qin Jiushao non-coprime CRT parallels (`S191_REPORT.md:65` `"verified"`) are hard-coded literal strings returned unconditionally with `"status": "PASS"`. Additionally, `spec_proof_referee.py` is not `PR-READY` for `aletheia` / `formal-claims-audit` until `R1-H1..H3` and `R1-M1..M2` are closed.
   - *Fix:* Compute `DB = D * B_eq` directly, add an explicit Qin Jiushao / non-coprime CRT check (or label architectural transfers/obstructions as qualitative scope notes rather than oracle-verified), and hold `PR-READY` claims until R1 blockers close.

9. **`R1-M6` — Additional `spec_proof_referee.py` Parser, Legacy-Mode, & Binding Gaps (`spec_proof_referee.py:434-454, 629-654, 698-703, 873-878`).** *(Reported by Muse)*
   - (a) Trailing declarations in `Spec.lean` after `#check` are ignored (`:629-632, 653`, verified live `passed=True` when appending `def extraAfterCheck : Nat := 0` to `Spec.lean`);
   - (b) `require_spec_split=False` (`"10/10 legacy PASS"` in `S191_REPORT.md:15`) skips theorem signature extraction, vacuity checks, and `#print axioms` checks (`:873-878`);
   - (c) `#print axioms` accepts a bare leaf name for a qualified `main_theorem_name` (`:698-703`, verified live `passed=True` when `meta.json` names `MyNs.result` and root defines `def result := 1` + `#print axioms result`);
   - (d) ASCII-only regex in `_normalize_lean_tokens()` (`:450-454`) splits non-ASCII letters char-by-char (`"αβ"` and `"α β"` both normalize to `'α β'`);
   - (e) `_VACUOUS_ANTECEDENT_RE` (`:434-440`) is a 5-pattern denylist missing `1 = 2 →`, `¬True →`, etc.
   - *Fix:* Reject trailing Spec declarations after `#check`, require fully-qualified `#print axioms` names, tokenize Unicode Lean identifiers properly, and label legacy mode explicitly as trust-scan-only.

10. **`R1-M7` — `kernel_decide_count` Misnomer Counting Flagless `decide` (`spec_proof_referee.py:364`, `STAGE1_VERDICT.json:403`, `S191_REPORT.md:53`).** *(Reported by both Muse & Vibe)*
    - `kernel_count += 1 if is_kernel else 1` (`:364`) increments for every non-native `decide`, conflating plain `decide` with `decide +kernel`. (Plain `decide` in Lean 4 uses kernel reduction, so this is not a soundness failure, but reporting `6` for the companion and `703` for `vandermonde-permanent` as `kernel_decide_count` overstates explicit `+kernel` usage.)
    - *Fix:* Rename to `decide_count` (or track `decide_plus_kernel_count` and `plain_decide_count` separately).

11. **`R1-M8` — Cross-Doc `noncomputable`/PREREG Discrepancies & Finite-Sample Overclaiming (`PREREG_W22_S191_LUMINABENCH.json:58, 75`, `S191_REPORT.md:14, 66`, `STAGE1_VERDICT.json:495-742`, `s191_pure_q_oracles.py:616-622, 781-784, 880, 929-960, 1155-1169`).** *(Reported by Muse)*
    - (a) `PREREG:75` claims `2/10` upstream solves use `noncomputable`, `S191_REPORT.md:66` lists `4`, whereas `STAGE1_VERDICT.json` reports `7/10` solves with `noncomputable_count > 0` (`6, 2, 2, 14, 2, 11, 20`);
    - (b) `PREREG:58` labels symmetric `(33,16,16,33)` as `"smallest asymmetric"` and lists `10` $\mu$-values vs `15` implemented;
    - (c) `S191_REPORT.md:14` `"10/10 solves re-verified"` overstates bounded checks in `apery_spectrum_kb` (verifies only `len` and `spec[0]` of DP-built `two_floor_spec` across 114 triples), `missing-pisano-orders` (`m <= 400`), `rank-two-prime-power` (`625` `q=3` DP differential checks + `6` extensions on `q in {5,7,25}`), and `chromatic` odd cycles (quarter-grid up to `n+2`), whereas constructive disproofs (`102v`, `n=37` Teichmüller split + `M35=5` [2+2 Ryser cross-checks at `:616-622`], `p=3` Sun, `C6`, `trinomial` Newton certs, `neighboring` `13..150`) are genuine exact witnesses.
    - *Fix:* Align `noncomputable` count (`7/10`), document PREREG errata transparently, and distinguish bounded-parameter checks from complete constructive witnesses in `S191_REPORT.md`.

### LOW (`5`)

12. **`R1-L1` — Even-Cycle Count Misstated (`60/60` vs `58`) (`s191_pure_q_oracles.py:774, 789`, `STAGE1_VERDICT.json:31`, `S191_REPORT.md:37`).** *(Reported by Vibe)*
    - `range(6, 121, 2)` executes `58` even cycles, not `60`. Compute `count` from the loop.
13. **`R1-L2` — Hard-Coded Summary Fields & Stale Docstring (`s191_verify_all.py:104, 254, 364`, `s191_pure_q_oracles.py:274`).** *(Reported by Muse)*
    - `run_referee_adversarial_suite()` docstring says `"8 attacks"` while returning `"attacks_killed": 10`; `oracles_passed: 9` (for 10 solves) and `lambda2 = 17` literal (separately bracketed by `LDL^T` at `:239-261`) are hard-coded.
14. **`R1-L3` — Minor Input-Validation Edge Cases in Pure-$\mathbb{Q}$ Helpers (`s191_pure_q_oracles.py:38-42, 68, 869`).** *(Reported by Muse)*
    - `ldl_inertia_exact([])` returns `(0,0,0)` and `Fraction(...)` silently accepts `float` if passed directly via Python API; `rref_rank_fraction` raises raw `IndexError` on ragged rows; `pisano_b_minus1_zeros` assumes `zeros in {1,2}`.
15. **`R1-L4` — Test & Fixture Polish (`test_s191_exact.py:65, 222-223`, `s191_verify_all.py:59-61`, `spec_proof_referee.py:355-357, 555-562`).** *(Reported by Muse)*
    - `test_spectral_negative_controls` comment mentions 1-edge perturbation (actually tested inside `run_all_pure_q_oracles`); determinism test checks `len == 64` rather than matching `STAGE1_VERDICT.json`; `_canonical_fixture` proof (`intro n; decide +kernel`) is static non-compiling Lean text; `_scan_decide_flags` and `extract_theorem_signature` (`have` without `:=`) conservatively fail-closed.
16. **`R1-L5` — Report Manifest & Attribute Regex Polish (`S191_REPORT.md:3, 70, 86`, `STAGE1_VERDICT.json:2-9`, `spec_proof_referee.py:198-201`).** *(Reported by both Muse & Vibe)*
    - `S191_REPORT.md` embeds `$HOME/Projects/...` template paths under a `"0 Leaks"` heading (no username leak; `aletheia audit-check` `0` leaks) and is omitted from `STAGE1_VERDICT.json` `artifact_sha256s` (`6` of `8` files hashed); `_ATTR_ESCAPE_RE` misses whitespace in `@ [extern ...]` and standalone `extern`.

---

## 4. Checklist Verification Summary

1. **Pure-$\mathbb{Q}$ Exact Oracles (`s191_pure_q_oracles.py`):** Zero floats, zero NumPy/SciPy, zero bare `assert`s, zero `AST_DUP_DEF`, zero shared upstream code. `LDL^T` (`1x1`/`2x2` Bunch–Kaufman Schur), RREF, Faddeev–LeVerrier, Ryser, Teichmüller `36x36` split, Sun `43696784/1875`, `C6` `-3869325/524288`, Pisano `4,021` triples, trinomial Newton certificates (`10/10`), and neighboring-product paths (`138` orders) are mathematically sound; issues are `R1-M3` (loop cap `55` + `97..101` integer check), `R1-M5` (`KG-S191-3`), `R1-M8` (bounded scope), `R1-L1` (`58` vs `60`), `R1-L2`, and `R1-L3`.
2. **Spec/Proof Referee (`spec_proof_referee.py` & `s191_verify_all.py`):** Strict JSON parser (`allow_float=False`, duplicate keys, `NaN`/`Inf`, surrogates), leaf `O_NOFOLLOW`+`fstat`, comment/raw-string lexer, `decide +kernel` vs `native_decide`/`bv_decide`, and all `10` synthetic suite controls pass deterministically, but `R1-H1` (binders), `R1-H2` (headers/shadowing/instances/options), `R1-H3` (`s!"{...}"` interpolation), `R1-M1` (ancestor symlinks), `R1-M2` (verdict substring/null models), `R1-M6` (trailing Spec / legacy / leaf `#print axioms` / Unicode tokens), and `R1-M7` (`kernel_decide_count`) require closure before `aletheia` / `formal-claims-audit` PR transfer.
3. **Lean Companion & Honest Scope Accounting:** `LuminaBenchPureInitCompanion.lean` compiles cleanly under `Lean 4.36.0` (`0` warnings, `8` zero-axiom + `1` `[propext]`, zero Mathlib/`sorry`/`native_decide`), and `S191_REPORT.md` + `STAGE1_VERDICT.json` honestly disclose `uncompiled_source` wrt external Mathlib `4.33.1`; `R1-M4` flags the `9/9` vs `11` `#print axioms` count and disconnected/tautological witness lines.
4. **Hygiene & Cross-Doc Parity:** Target directory passes `aletheia audit-check` (`0` leaks, `0` bare `assert`s, `2/2` R4, `SNAP_DELETED=1`), with cross-doc discrepancies captured in `R1-M4`, `R1-M7`, `R1-M8`, `R1-L1`, and `R1-L5`.
